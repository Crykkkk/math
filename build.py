"""Build the public research index with Python 3.9+. Run from the repository root."""
from datetime import date
from html import escape as esc
from pathlib import Path
from math import pi, sin, cos
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import json
import re
import shutil

URL = "https://crykkkk.com/math/"
REPO = "https://github.com/Crykkkk/math"
ORCID = "https://orcid.org/0009-0005-2936-1832"
SITE = Path("_site")
papers = json.loads(Path("papers.json").read_text())
papers.sort(key=lambda p: date.fromisoformat(p["date"]), reverse=True)
SITE.mkdir(exist_ok=True)
shutil.copyfile("style.css", SITE / "style.css")


def weave():
    """Chords joining angles t and 4t + π/6."""
    def pt(t):
        return f"{160+145*cos(t):.2f},{160+145*sin(t):.2f}"
    lines = []
    for i in range(168):
        t = 2*pi*i/168
        lines.append(f'<path d="M{pt(t)} L{pt(4*t+pi/6)}"/>')
    return ('<svg class="weave" viewBox="0 0 320 320" aria-hidden="true" '
            'fill="none" stroke="currentColor" stroke-width=".85">'
            '<circle cx="160" cy="160" r="145"/>' + ''.join(lines) + '</svg>')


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
<link rel="stylesheet" href="{prefix}style.css">
</head>
<body>
<header><a class="wordmark" href="{prefix}"><span aria-hidden="true">∑</span> Ruiyang Chen</a>
<nav><a href="{prefix}#papers">Papers</a><a href="{REPO}/tree/main/lean">Lean ↗</a><a href="https://crykkkk.com/">Blog ↗</a></nav></header>
<main>{content}</main>
<footer><a href="{ORCID}">ORCID ↗</a><a href="{REPO}">GitHub ↗</a><a href="https://crykkkk.com/">Personal blog ↗</a></footer>
</body></html>'''


def linkset(p, prefix):
    links = [(prefix+'paper.pdf','PDF'), (prefix+'cite.bib','BibTeX')]
    if (Path('preprints')/p['slug']/'source').is_dir():
        links.append((REPO+'/tree/main/preprints/'+p['slug']+'/source','TeX ↗'))
    if p.get('lean'):
        links.append((REPO+'/tree/main/lean','Partial Lean proofs ↗'))
    if p.get('hexagon'):
        links.append(('https://hexagonmath.org/'+p['hexagon'],'Hexagon ↗'))
    return '<div class="links">' + ''.join(f'<a href="{href}">{name}</a>' for href,name in links) + '</div>'


with ZipFile(SITE / "lean.zip", "w", ZIP_DEFLATED) as archive:
    names = ['lean-toolchain','lakefile.toml','lake-manifest.json','check.sh','audit.txt','README.md']
    for f in sorted(Path("lean").glob("*.lean")) + [Path("lean")/n for n in names]:
        entry = ZipInfo(f.as_posix())
        entry.external_attr = (0o100755 if f.name == "check.sh" else 0o100644) << 16
        archive.writestr(entry, f.read_bytes(), compress_type=ZIP_DEFLATED)

def heading(title):
    return esc(title).replace("Angel–Spinka", '<span class="pair">Angel–Spinka</span>')


readme_rows = []
rows = []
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
    rows.append(f'''<article><div class="meta">{stamp}<span>{esc(p['area'])}</span></div>
<div><h2><a href="{s}/">{heading(t)}</a></h2><p>{esc(p["summary"])}</p>
{linkset(p,s+'/')}</div></article>''')
    materials = [f"[PDF]({pdf})"]
    if (pdf.parent / 'source').is_dir():
        materials.append(f"[TeX]({pdf.parent}/source)")
    if p.get("lean"):
        materials.append("[Partial Lean proofs](lean)")
    hx = p.get('hexagon')
    if hx:
        assert re.fullmatch(r'[0-9]{4}\.[0-9]+v[0-9]+', hx)
        materials.append(f"[Hexagon {hx}](https://hexagonmath.org/{hx})")
    readme_rows.append(f"| {d} | [{t}]({URL}{s}/) | {' · '.join(materials)} |")
    source = 'https://hexagonmath.org/'+hx if hx else URL+s+'/'
    note = 'Hexagon preprint '+hx if hx else 'Research draft'
    bib = f"""@misc{{Chen{d.year}{s.replace('-','')},
  author = {{Chen, Ruiyang}},
  title = {{{{{t}}}}},
  year = {{{d.year}}},
  note = {{{note}}},
  url = {{{source}}}
}}
"""
    (directory/'cite.bib').write_text(bib)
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
        info = f'''<h2>What Lean checks</h2><p>{esc(p['lean'])}</p>
<div class="links"><a href="../lean.zip">Download Lean project</a>
<a href="{REPO}/tree/main/lean">Coverage by module ↗</a></div>
<h2>Provenance</h2><p>Under the contributor’s direction, OpenAI models developed the arguments, drafted the manuscript and carried out separate checks. The full asymptotic theorem has not been formalized. See the disclosure in the paper for details.</p>'''
    else:
        info = '<h2>Provenance</h2><p>' + esc(p['provenance']) + '</p>' if p.get('provenance') else ''
    content = f'''<section class="detail"><a class="back" href="../#papers">← All preprints</a>
<div class="meta">{stamp}<span>{esc(p['area'])}</span></div><h1>{heading(t)}</h1>
<p class="byline"><a href="{ORCID}">Ruiyang Chen</a> · Research draft</p>{linkset(p,'')}
<h2>Abstract</h2><p>{esc(p['abstract'])}</p>{info}
<details><summary>Cite this paper</summary><pre>{esc(bib)}</pre></details></section>'''
    (directory/'index.html').write_text(document(t,p['summary'],content,s,tags))

intro = f'''<section class="intro"><div><div class="label">Research archive</div>
<h1>Mathematics</h1>
<p>Preprints and selected Lean proofs by <a href="{ORCID}">Ruiyang Chen</a>.<br>Shanghai Jiao Tong University</p></div>{weave()}</section>
<section id="papers"><div class="section-title"><h2>Preprints</h2>
<a href="{REPO}">View repository ↗</a></div>{''.join(rows)}</section>'''
(SITE/'index.html').write_text(document('Mathematics', 'Research preprints and Lean formalizations in coding theory, combinatorial optimization and probability by Ruiyang Chen.',intro))
(SITE/'sitemap.xml').write_text('<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'+
    ''.join(f'<url><loc>{u}</loc></url>\n' for u in urls)+'</urlset>\n')

# Keep the GitHub index and individual pages on the same publication list.
readme = Path("README.md")
begin, end = "<!-- papers -->", "<!-- /papers -->"
before, after = readme.read_text().split(begin)
after = after.split(end)[1]
table = ["| Date | Preprint | Materials |", "| --- | --- | --- |", *readme_rows]
readme.write_text(before + begin + "\n" + "\n".join(table) + "\n" + end + after)
