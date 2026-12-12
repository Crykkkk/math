import Amplify.UTRealize

/-! The certificate uses equations only. The coefficients therefore can
be transported along any ring homomorphism of their algebra. -/
noncomputable section
namespace Amplify.U.Restrict.Cert
open Classical Finset
variable {K k R : Type} {d : Finset K → ℕ} {n : ℕ}

def map (c : Cert K d n k) (f : k → R) : Cert K d n R where
  u s j z := f (c.u s j z)
  w s z l := f (c.w s z l)
  a s i j l := f (c.a s i j l)
  b s i j l := f (c.b s i j l)

section
variable [CommRing k] [CommRing R] {c : Cert K d n k}

theorem Valid.map (h : c.Valid) (f : k →+* R) : (c.map f).Valid := by
  refine ⟨?_,?_,?_⟩
  · intro s j l
    simpa only [Cert.map,map_sum,map_mul,apply_ite f,map_one,map_zero] using congrArg f (h.1 s j l)
  · intro s i hi j z
    simpa only [Cert.map,map_sum,map_mul] using congrArg f (h.2.1 s i hi j z)
  · intro s j z
    simpa only [Cert.map,map_sum,map_mul] using congrArg f (h.2.2 s j z)

theorem of_map (f : k →+* R) (inj : Function.Injective f) (h : (c.map f).Valid) : c.Valid := by
  refine ⟨?_,?_,?_⟩
  · intro s j l
    apply inj
    simpa only [Cert.map,map_sum,map_mul,apply_ite f,map_one,map_zero] using h.1 s j l
  · intro s i hi j z
    apply inj
    simpa only [Cert.map,map_sum,map_mul] using h.2.1 s i hi j z
  · intro s j z
    apply inj
    simpa only [Cert.map,map_sum,map_mul] using h.2.2 s j z
end

variable [Fintype K] [Field k] {c : Cert K d n k}

theorem Valid.finite_type (h : c.Valid) (F : Type) [Field F] [Algebra F k] :
    ∃ R : Subalgebra F k, Algebra.FiniteType F R ∧
      ∃ b : Cert K d n R, b.Valid := by
  let U := fun p : (Σ s, Fin (d s) × Fin n) => c.u p.1 p.2.1 p.2.2
  let W := fun p : (Σ s, Fin n × Fin (d s)) => c.w p.1 p.2.1 p.2.2
  let A := fun p : (Σ s, Σ i : K, Fin (d {i}) × Fin (d s)) => c.a p.1 p.2.1 p.2.2.1 p.2.2.2
  let B := fun p : (Σ s, Σ i : K, Fin (d s) × Fin (d {i})) => c.b p.1 p.2.1 p.2.2.1 p.2.2.2
  let D := (Set.range U ∪ Set.range W) ∪ (Set.range A ∪ Set.range B)
  have fin : D.Finite := ((Set.finite_range U).union (Set.finite_range W)).union
    ((Set.finite_range A).union (Set.finite_range B))
  let S := Algebra.adjoin F D
  let lift : Cert K d n S := {
    u := fun s j z => ⟨c.u s j z,Algebra.subset_adjoin (.inl (.inl ⟨⟨s,j,z⟩,rfl⟩))⟩
    w := fun s z l => ⟨c.w s z l,Algebra.subset_adjoin (.inl (.inr ⟨⟨s,z,l⟩,rfl⟩))⟩
    a := fun s i j l => ⟨c.a s i j l,Algebra.subset_adjoin (.inr (.inl ⟨⟨s,i,j,l⟩,rfl⟩))⟩
    b := fun s i j l => ⟨c.b s i j l,Algebra.subset_adjoin (.inr (.inr ⟨⟨s,i,j,l⟩,rfl⟩))⟩ }
  refine ⟨S,Algebra.FiniteType.adjoin_of_finite fin,lift,?_⟩
  exact of_map S.val.toRingHom Subtype.val_injective h

end Amplify.U.Restrict.Cert
