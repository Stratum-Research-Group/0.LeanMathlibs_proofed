import Desingularization.LogResolution.PurelyInseparableApproximation.PBasisResidueExpansion
import Desingularization.LogResolution.PurelyInseparableApproximation.UnitBallResidueRing
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ReductionRelation
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisPowSpan
import Desingularization.LogResolution.FFiniteResolution.PBasis.NormalizedGroundChange
open scoped NNReal Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem existsReductionRelation (p : ℕ) [Fact p.Prime] : ExistsReductionRelation.{u} p :=
  existsReductionRelation_of_existsRingPBasisGenerators p (existsRingPBasisGenerators p) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableDenseModel.existsSeparableDenseModel_normed p)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

noncomputable def descentDataOfPBasis (T : SettingWithHull p η n n' j m) (y : Fin m → K)
    (hy : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T.tb y)) : DenseModelData p (T.K'.comap T.KK.subtype) K where
  kst := T.an.kst
  e0 := T.an.e0
  e'' := T.an.e''
  s0 := T.an.s0
  ss := T.an.ss
  pbst := T.an.pbst
  fg := T.an.fin
  l := T.l
  m := m
  tb := T.tb
  y := y
  pb := hy
  s0_tb := T.s0_mem
  x := (η : K →+* P).codRestrict T.KK T.L_le
  x_tb := fun i => T.B₀_le _ (by rw [T.B0_eq]; exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  al := (Subfield.inclusion T.le₂).comp T.an.al
  al_mem := fun c => (T.an.al c).2
  al_le := fun c => T.an.al_le c
  al_s0 := fun i => Subtype.ext (T.an.al_s0 i)
  ρ0 := T.an.ρ0
  ρ0_lt := T.an.ρ0_lt
  al_lnk := fun c => T.an.al_lnk c

theorem mem_descentDataOfPBasis_completedCompositum (T : SettingWithHull p η n n' j m) (y : Fin m → K) (hy : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T.tb y))
    (w : T.KK) (hw : (w : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) : w ∈ (descentDataOfPBasis T y hy).completedCompositum := by
  show w ∈ closure (_ : Set T.KK)
  apply subset_closure
  have hle : T.K' ⊔ η.fieldRange.toSubfield ≤ (Subfield.closure
      (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range (descentDataOfPBasis T y hy).x)).map T.KK.subtype := by
    refine sup_le (fun a ha => ⟨⟨a, T.le₂ ha⟩, Subfield.subset_closure (Or.inl ha), rfl⟩) ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨⟨η h, T.L_le h⟩, Subfield.subset_closure (Or.inr ⟨h, rfl⟩), rfl⟩
  obtain ⟨w', hw', hww⟩ := hle hw
  have hweq : w' = w := Subtype.ext hww
  rw [← hweq]
  exact hw'

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
