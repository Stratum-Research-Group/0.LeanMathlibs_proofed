import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ResidueExtensionValuationSubring
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ReducibilityConditions
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescentAndLift
open IntermediateField KaehlerDifferential
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction

section
variable {C L O V : Type*} [Field C] [Field L] [Algebra C L] [CommRing O] [CommRing V]
  [Algebra O C] [Algebra V L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}
  [Algebra O L] [IsScalarTower O C L] [Algebra O V] [IsScalarTower O V L]

theorem descends (hV : v.Integers V) (hTf : Submodule.torsion V Ω[V⁄O] = ⊥) {ι : Type*} [Fintype ι] (π : O) (a : V) (e t : ι → V)
    (h : D O L (algebraMap V L a) = ∑ i, (algebraMap O L π * algebraMap V L (e i)) • D O L (algebraMap V L (t i))) :
    D O V a = algebraMap O V π • ∑ i, e i • D O V (t i) := by
  have hfr : IsFractionRing V L := TaylorAlgebra.isFractionRing_of_integers hV
  have hmap : KaehlerDifferential.map O O V L
      (D O V a - algebraMap O V π • ∑ i, e i • D O V (t i)) = 0 := by
    rw [map_sub, KaehlerDifferential.map_D, h, map_smul, map_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul L (e i),
      ← algebraMap_smul L (algebraMap O V π), ← IsScalarTower.algebraMap_apply, smul_smul,
      sub_self]
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors V)
    (KaehlerDifferential.map O O V L)).1 hmap
  have h3 : D O V a - algebraMap O V π • ∑ i, e i • D O V (t i) ∈
      Submodule.torsion V Ω[V⁄O] :=
    (Submodule.mem_torsion_iff _).2 ⟨s, hs⟩
  rw [hTf, Submodule.mem_bot] at h3
  exact sub_eq_zero.1 h3

theorem map_smul (hO : vC.Integers O) (γ : C) (x : L) :
    D O L (algebraMap C L γ * x) = algebraMap C L γ • D O L x := by
  have h := (TaylorAlgebra.derivationToField (TaylorAlgebra.exists_eq_div_of_integers hO) (D O L)).map_smul γ x
  rw [Algebra.smul_def] at h
  rw [algebraMap_smul]
  exact h

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction
