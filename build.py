"""Build the public research index with Python 3.9+. Run from the repository root."""
from datetime import date
from html import escape as esc
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import hashlib
import json
import re
import shutil

URL = "https://crykkkk.com/math/"
REPO = "https://github.com/Crykkkk/math"
ORCID = "https://orcid.org/0009-0005-2936-1832"
SCHOLAR = "https://scholar.google.com/citations?user=n-vWvDIAAAAJ"
SITE = Path("_site")
papers = json.loads(Path("papers.json").read_text())
papers.sort(key=lambda p: date.fromisoformat(p["date"]), reverse=True)
SITE.mkdir(exist_ok=True)
css = Path("style.css").read_bytes()
stylesheet = "style-" + hashlib.sha256(css).hexdigest()[:10] + ".css"
(SITE / stylesheet).write_bytes(css)


def document(title, description, content, slug="", metadata=""):
    prefix = "../" if slug else "./"
    canonical = URL + (slug + "/" if slug else "")
    return f'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{esc(title)} · Ruiyang Chen</title>
<meta name="description" content="{esc(description)}">
<meta name="author" content="Ruiyang Chen">
<link rel="canonical" href="{canonical}">
<meta property="og:title" content="{esc(title)}">
<meta property="og:description" content="{esc(description)}">
<meta property="og:url" content="{canonical}">
<meta property="og:type" content="article">
{metadata}
<link rel="stylesheet" href="{prefix}{stylesheet}">
</head>
<body>
<main>{content}</main>
</body></html>'''


def lean_path(p):
    if p.get('supplement'):
        return Path('supplements') / p['supplement']
    local = Path('preprints') / p['slug'] / 'lean'
    return local if local.is_dir() else Path('lean')


def linkset(p, prefix):
    links = [(prefix+'paper.pdf','PDF'), (prefix+'cite.bib','BibTeX')]
    if (Path('preprints')/p['slug']/'source').is_dir():
        links.append((REPO+'/tree/main/preprints/'+p['slug']+'/source','TeX'))
    if p.get('lean'):
        links.append((f'{REPO}/tree/main/{lean_path(p)}','Lean (partial)'))
    if (Path('preprints')/p['slug']/'scripts').is_dir():
        links.append((REPO+'/tree/main/preprints/'+p['slug']+'/scripts','Checks'))
    if p.get('hexagon'):
        links.append(('https://hexagonmath.org/'+p['hexagon'],'Hexagon'))
    return '<div class="links">' + ''.join(f'<a href="{href}">[{name}]</a> ' for href,name in links) + '</div>'


def bundle(target, base, files):
    with ZipFile(target, "w", ZIP_DEFLATED) as archive:
        for f in files:
            entry = ZipInfo(f.relative_to(base).as_posix())
            entry.external_attr = (0o100755 if f.name in {'run', 'check.sh', 'reproduce.sh'} else 0o100644) << 16
            archive.writestr(entry, f.read_bytes(), compress_type=ZIP_DEFLATED)


names = ['lean-toolchain','lakefile.toml','lake-manifest.json','check.sh','audit.txt','README.md']
bundle(SITE / 'lean.zip', Path('.'),
       sorted(Path('lean').glob('*.lean')) + [Path('lean')/n for n in names])

# Each shared supplement is packaged once. Only include audited files.
for name in sorted({p['supplement'] for p in papers if p.get('supplement')}):
    assert re.fullmatch(r'[a-z0-9-]+', name)
    base = Path('supplements') / name
    manifest = base / 'SHA256SUMS'
    files = []
    for line in manifest.read_text().splitlines():
        digest, path = line.split('  ', 1)
        f = base / path
        assert f.resolve().is_relative_to(base.resolve())
        assert hashlib.sha256(f.read_bytes()).hexdigest() == digest, path
        files.append(f)
    bundle(SITE / (name + '-lean.zip'), base, files + [manifest])

def heading(title):
    return esc(title).replace("Angel–Spinka", '<span class="pair">Angel–Spinka</span>')


readme_rows = []
rows = {}
urls = [URL]
for p in papers:
    s, t, d = p['slug'], p['title'], date.fromisoformat(p['date'])
    assert re.fullmatch(r'[a-z0-9-]+', s) and URL+s+'/' not in urls
    urls.append(URL+s+'/')
    directory = SITE / s
    directory.mkdir(exist_ok=True)
    pdf = Path('preprints')/s/'paper.pdf'
    assert pdf.read_bytes().startswith(b'%PDF-')
    shutil.copyfile(pdf,directory/'paper.pdf')
    stamp = f'<time datetime="{d}">{d:%d %b %Y}</time>'
    version = p.get('version')
    if version:
        assert re.fullmatch(r'v[0-9]+\.[0-9]+', version)
        snapshot = f'{REPO}/releases/tag/{s}-{version}'
        stamp += f' · <a href="{snapshot}">{version}</a>'
    rows.setdefault(d.year, []).append(f'''<li><h3><a href="{s}/">{heading(t)}</a></h3>
<p class="meta">{esc(p['area'])} · {stamp}</p>
{linkset(p,s+'/')}</li>''')
    materials = [f"[PDF]({pdf})"]
    if version:
        materials.append(f"[{version}]({snapshot})")
    if (pdf.parent / 'source').is_dir():
        materials.append(f"[TeX]({pdf.parent}/source)")
    if p.get("lean"):
        project = lean_path(p)
        materials.append(f"[Partial Lean proofs]({project})")
        download, label = '../lean.zip', 'Download Lean project'
        if p.get('supplement'):
            download = f"../{p['supplement']}-lean.zip"
            label = 'Download shared Lean project'
        elif project.parent == pdf.parent:
            download, label = 'materials.zip', 'Download paper, Lean and checks'
            patterns = ['README.md', 'REPRODUCIBILITY.md', 'paper.pdf', 'source/*.tex', 'lean/*.lean',
                        'lean/*/*.lean', 'lean/lean-toolchain', 'lean/lakefile.toml',
                        'lean/lake-manifest.json', 'lean/check.sh', 'lean/README.md',
                        'lean/verified.txt', 'scripts/*.py', 'scripts/*-output.txt']
            files = [f for pattern in patterns for f in sorted(pdf.parent.glob(pattern))]
            bundle(directory / download, pdf.parent, files)
    if (pdf.parent / 'scripts').is_dir():
        materials.append(f"[Checks]({pdf.parent}/scripts)")
    hx = p.get('hexagon')
    if hx:
        assert re.fullmatch(r'[0-9]{4}\.[0-9]+v[0-9]+', hx)
        materials.append(f"[Hexagon {hx}](https://hexagonmath.org/{hx})")
    readme_rows.append(f"| {d} | [{t}]({URL}{s}/) | {' · '.join(materials)} |")
    source = 'https://hexagonmath.org/'+hx if hx else URL+s+'/'
    note = 'Hexagon preprint '+hx if hx else 'Preprint'
    if version:
        note += ', ' + version
    bib = f"""@misc{{Chen{d.year}{s.replace('-','')},
  author = {{Chen, Ruiyang}},
  title = {{{{{t}}}}},
  year = {{{d.year}}},
  month = {d.strftime("%b").lower()},
  note = {{{note}}},
  url = {{{source}}}
}}
"""
    (directory/'cite.bib').write_text(bib)
    # Highwire Press tags belong to the individual abstract page.
    metadata = {
        'citation_title':t, 'citation_author':'Ruiyang Chen',
        'citation_publication_date':d.strftime('%Y/%m/%d'), 'citation_language':'en',
        'citation_pdf_url':URL+s+'/paper.pdf', 'citation_abstract_html_url':URL+s+'/',
        'citation_abstract':p['abstract']}
    tags = '\n'.join(f'<meta name="{key}" content="{esc(value)}">' for key,value in metadata.items())
    if hx:
        info = f'''<h2>Record and provenance</h2><p>This PDF is an unchanged copy of
<a href="{source}">Hexagon {hx}</a> by Ruiyang Chen, licensed under
<a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>.
The Hexagon record describes the use of AI and the extent of human verification.</p>'''
    elif p.get('lean'):
        provenance = p.get('provenance', 'Under the contributor’s direction, OpenAI models developed the arguments, drafted the manuscript and carried out separate checks. The full asymptotic theorem has not been formalized. See the disclosure in the paper for details.')
        info = f'''<h2>What Lean checks</h2><p>{esc(p['lean'])}</p>
<div class="links"><a href="{download}">{label}</a>
<a href="{REPO}/tree/main/{project}">Coverage by module</a></div>
<h2>Provenance</h2><p>{esc(provenance)}</p>'''
    else:
        info = '<h2>Provenance</h2><p>' + esc(p['provenance']) + '</p>' if p.get('provenance') else ''
    if p.get('companion'):
        other = next(q for q in papers if q['slug'] == p['companion'])
        info += f'''<h2>Companion paper</h2><p><a href="../{other['slug']}/">{heading(other['title'])}</a></p>'''
    paragraphs = ''.join('<p>' + esc(part) + '</p>' for part in p['abstract'].split('\n\n'))
    paragraphs = re.sub(r'\^\((O\([^()]+\))\)', r'<sup>\1</sup>', paragraphs)
    content = f'''<section class="detail"><a class="back" href="../#papers">All preprints</a>
<h1>{heading(t)}</h1>
<p class="byline"><a href="{ORCID}">Ruiyang Chen</a> · {stamp} · Preprint</p>{linkset(p,'')}
<h2>Abstract</h2>{paragraphs}{info}
<details><summary>Cite this paper</summary><pre>{esc(bib)}</pre></details></section>'''
    (directory/'index.html').write_text(document(t,p['summary'],content,s,tags))

groups = ''.join(f'<section><h2>{year}</h2><ul>{"".join(items)}</ul></section>'
                 for year, items in rows.items())
intro = f'''<p class="profile">Ruiyang Chen · Shanghai Jiao Tong University</p>
<p class="profile"><a href="https://crykkkk.com/">Blog</a> · <a href="{REPO}">GitHub</a> · <a href="{ORCID}">ORCID</a> · <a href="{SCHOLAR}">Google Scholar</a></p>
<h1 id="papers">Preprints</h1>
{groups}'''
(SITE/'index.html').write_text(document('Preprints', 'Research preprints and Lean formalizations in database theory, information theory, coding theory, combinatorial optimization and probability by Ruiyang Chen.',intro))
(SITE/'sitemap.xml').write_text('<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'+
    ''.join(f'<url><loc>{u}</loc></url>\n' for u in urls)+'</urlset>\n')

# Keep the GitHub index and individual pages on the same publication list.
readme = Path("README.md")
begin, end = "<!-- papers -->", "<!-- /papers -->"
before, after = readme.read_text().split(begin)
after = after.split(end)[1]
table = ["| Date | Preprint | Materials |", "| --- | --- | --- |", *readme_rows]
readme.write_text(before + begin + "\n" + "\n".join(table) + "\n" + end + after)
