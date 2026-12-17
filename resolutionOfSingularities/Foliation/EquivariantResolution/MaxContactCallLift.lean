import Mathlib
import Foliation.EquivariantResolution.OrderReductionFromCover
import Foliation.EquivariantResolution.ConcatLift

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem liftsAlongBlowupSeq_congr_der {k : Type u} [Field k] {X : Scheme.{u}} (s : BlowupSeq X)
    {p q : X ⟶ Spec (CommRingCat.of k)} (hq : q = p) (θ : SchemeDerivation k X p)
    (θ' : SchemeDerivation k X q) (hθ : θ'.der = θ.der) :
    LiftsAlongBlowupSeq s p θ → LiftsAlongBlowupSeq s q θ' := by
  subst hq
  have : θ' = θ := by
    cases θ; cases θ'; cases hθ; rfl
  subst this
  exact id

theorem liftsAlongBlowupData_appendData {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (d : BlowupData (s.obj s.length)) (θS : SchemeDerivation k X p)
    (θs : ∀ i, SchemeDerivation k (s.obj i) (BlowupData.proj s.toBlowupData i ≫ p))
    (h0 : (θs 0).IsLift s.isoZero.hom θS)
    (hs : ∀ i, i < s.length → (θs i).Preserves (s.center i) ∧ (θs (i + 1)).IsLift (s.map i) (θs i))
    (hd : d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) →
      LiftsAlongBlowupData d (BlowupData.proj s.toBlowupData s.length ≫ p) (θs s.length)) :
    LiftsAlongBlowupData (MaxContactBody.appendData isoInvariance s d).toBlowupData p θS := by
  by_cases hmk : d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)
  · rw [MaxContactStep.appendData_eq_concat _ s _ hmk]
    have ht : LiftsAlongBlowupSeq d.toSeq (BlowupData.proj s.toBlowupData s.length ≫ p) (θs s.length) :=
      ((liftsAlongBlowupDataIffSeq _ _ _ _).1 _).2 (hd hmk)
    exact ((liftsAlongBlowupDataIffSeq _ _ _ _).1 _).1 (liftsAlongConcat _ _ _ s.toBlowupData _ θS θs h0 hs ht)
  · rw [MaxContactStep.appendData_eq_self _ s _ hmk]
    exact ⟨θs, h0, hs⟩

theorem liftsAlongBlowupData_callStep (T S : MarkedTriple.{u})
    (rc : ∀ S' : MarkedTriple.{u}, S'.dim ≤ T.dim → ℕ → S'.Seq)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep callIdx : ℕ)
    (θS : SchemeDerivation S.base S.scheme S.structMap)
    (θs : ∀ i, SchemeDerivation S.base (s.obj i) (BlowupData.proj s.toBlowupData i ≫ S.structMap))
    (h0 : (θs 0).IsLift s.isoZero.hom θS)
    (hs : ∀ i, i < s.length → (θs i).Preserves (s.center i) ∧ (θs (i + 1)).IsLift (s.map i) (θs i))
    (hcall : ∀ (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
      (hdim : (MaxContactStep.callTriple S s hft extra keep).dim ≤ T.dim),
      (BlowupData.ofSeq (rc (MaxContactStep.callTriple S s hft extra keep) hdim callIdx).toBlowupSeq).IsMarked
        (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult (s.boundary s.length) →
      LiftsAlongBlowupSeq (rc (MaxContactStep.callTriple S s hft extra keep) hdim callIdx).toBlowupSeq
        (BlowupData.proj s.toBlowupData s.length ≫ S.structMap) (θs s.length)) :
    LiftsAlongBlowupData (MaxContactBody.callStep isoInvariance T rc S s extra keep callIdx).toBlowupData
      S.structMap θS := by
  by_cases hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap)
  swap
  · rw [MaxContactStep.callStep_of_not_locallyOfFiniteType _ _ _ _ _ _ _ _ hft]
    exact ⟨θs, h0, hs⟩
  by_cases hdim : (MaxContactStep.callTriple S s hft extra keep).dim ≤ T.dim
  swap
  · rw [MaxContactStep.callStep_of_not_dim_le _ _ _ _ _ _ _ _ hft hdim]
    exact ⟨θs, h0, hs⟩
  rw [MaxContactStep.callStep_eq_appendData _ _ _ _ _ _ _ _ hft hdim]
  exact liftsAlongBlowupData_appendData s _ θS θs h0 hs (fun hmk =>
    ((liftsAlongBlowupDataIffSeq _ _ _ _).2 _).2 (hcall hft hdim hmk))

end Foliation.EquivariantResolution
