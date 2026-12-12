import Amplify.CQCodePrim
import Amplify.CQCodeMatch

/-!
A primitive-recursive reduction from signed lists of entropy terms to ordinary
Boolean CQ codes. On well-formed input the resulting pair is arity-consistent
and uses positive arities. Both directions are verified against the literal
sum of products over all assignments of the occurring variable names.
-/

namespace Amplify.CQ.Code
variable {D : Type} [Fintype D]

theorem compile_legal (F : EncodedInequality) (h : F.WellFormed) :
    Legal (compile F) := by
  letI : Nonempty (Idx F.1) := idx_nonempty F h
  exact legal_rep (properA _ _ (pos_nonempty F h)) (properB _ _ (pos_nonempty F h))
    (left_rep F) (right_rep F)

theorem eval_left (F : EncodedInequality) (h : F.WellFormed) (d : Data D) :
    eval d (compile F).1 = valA (decodeDB F.1 d) (pos F) (neg F) := by
  letI : Nonempty (Idx F.1) := idx_nonempty F h
  exact (eval_rep (properA _ _ (pos_nonempty F h)).1 (left_rep F) d).trans (evalA _ _ _)

theorem eval_right (F : EncodedInequality) (h : F.WellFormed) (d : Data D) :
    eval d (compile F).2 = valB (decodeDB F.1 d) (pos F) (neg F) := by
  letI : Nonempty (Idx F.1) := idx_nonempty F h
  exact (eval_rep (properB _ _ (pos_nonempty F h)).1 (right_rep F) d).trans (evalB _ _ _)

theorem bag_iff (F : EncodedInequality) (h : F.WellFormed) :
    BagLe (compile F) ↔ BagHolds (pos F) (neg F) := by
  constructor
  · intro he D _ d
    have hd := he (encodeDB d)
    rwa [eval_left F h,eval_right F h,decode_encode] at hd
  · intro he D _ d
    rw [eval_left F h,eval_right F h]
    exact he _

theorem set_iff (F : EncodedInequality) (h : F.WellFormed) :
    SetLe (compile F) ↔ SetHolds (pos F) (neg F) := by
  constructor
  · intro he D _ d hd
    have hv := he (encodeDB d) (encode_isSet hd)
    rwa [eval_left F h,eval_right F h,decode_encode] at hv
  · intro he D _ d hd
    rw [eval_left F h,eval_right F h]
    exact he _ ⟨fun _ => hd _ _,fun _ _ => hd _ _⟩

theorem bag_of_valid (F : EncodedInequality) (h : F.WellFormed) (hv : F.Valid) :
    BagLe (compile F) :=
  (bag_iff F h).mpr (CQ.bag_of_valid _ _ (valid_select F h hv))

theorem not_set_of_bad (F : EncodedInequality) (h : F.WellFormed) (hb : F.BadUniform) :
    ¬ SetLe (compile F) := by
  obtain ⟨X,fin,grp,u,hs,hst⟩ := hb
  let v := fun i : Idx F.1 => u i.val
  have he : score (Law.uniform X) v (pos F) (neg F) < 0 := by
    rw [show v = (fun i : Idx F.1 => u i.val) from rfl, score_select F h]
    exact hs
  exact fun hc => CQ.not_set_of_bad _ _ v he (fun i => hst i.val) ((set_iff F h).mp hc)

end Amplify.CQ.Code
