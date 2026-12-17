import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.CoactionGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystems
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace WeightGradingCoaction

open MvPolynomial AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension

variable {κ : Type*} [CommRing κ] {σ : Type*} {M : Type*} [AddCommGroup M] [DecidableEq M] (w : σ → M)

noncomputable def weightCoaction : MvPolynomial σ κ →+* AddMonoidAlgebra (MvPolynomial σ κ) M :=
  (aeval fun i => (single (w i) (X i) : AddMonoidAlgebra (MvPolynomial σ κ) M)).toRingHom

theorem weightCoaction_C (c : κ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w (C c : MvPolynomial σ κ) = single 0 (C c) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction, AddMonoidAlgebra.coe_algebraMap, MvPolynomial.algebraMap_eq]

theorem weightCoaction_X (i : σ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w (X i : MvPolynomial σ κ) = single (w i) (X i) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction, aeval_X]

theorem weightCoaction_monomial (d : σ →₀ ℕ) (c : κ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w (monomial d c : MvPolynomial σ κ) = single (Finsupp.weight w d) (monomial d c) := by
  induction d using Finsupp.induction with
  | zero => rw [monomial_zero', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_C, map_zero]
  | single_add i n d _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_X, ih, single_pow, single_mul_single, map_add,
      Finsupp.weight_single]

theorem coeff_weightCoaction (G : MvPolynomial σ κ) (l : M) : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w G).coeff l = weightedHomogeneousComponent w l G := by
  induction G using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_monomial, coeff_single, Finsupp.single_apply,
      weightedHomogeneousComponent_of_mem (m := l) (n := Finsupp.weight w d)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_monomial w d c rfl))]
    by_cases h : Finsupp.weight w d = l
    · simp [h]
    · simp [h, Ne.symm h]
  | add a b ha hb => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, map_add]

theorem weightCoaction_eq_single_of_isWeightedHomogeneous {G : MvPolynomial σ κ} {l : M} (hG : IsWeightedHomogeneous w G l) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w G = single l G := by
  apply coeff_injective
  refine Finsupp.ext fun m => ?_
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.coeff_weightCoaction, coeff_single, Finsupp.single_apply,
    weightedHomogeneousComponent_of_mem (m := m) (n := l) ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr hG)]
  by_cases h : m = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem counit_comp_weightCoaction : (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.counit (MvPolynomial σ κ)).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction (κ := κ) w) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp only [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_C, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.counit_single, RingHom.id_apply]
  · intro i; simp only [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_X, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.counit_single, RingHom.id_apply]

theorem mapCoeffRingHom_weightCoaction_comp_eq_comul_comp : (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction (κ := κ) w)).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w) = (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.comul (MvPolynomial σ κ)).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp only [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_C, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom_single, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.comul_single]
  · intro i; simp only [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_X, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom_single, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.comul_single]

section

variable {T : Type*} [CommRing T] (ρ : T →+* AddMonoidAlgebra T M) (ψ : MvPolynomial σ κ →+* T)

theorem mapCoeffRingHom_comp_weightCoaction_of_C_of_X (hC : ∀ c, ρ (ψ (C c)) = single 0 (ψ (C c))) (hX : ∀ i, ρ (ψ (X i)) = single (w i) (ψ (X i))) :
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom ψ).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w) = ρ.comp ψ := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp only [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_C, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom_single, hC]
  · intro i; simp only [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_X, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom_single, hX]

variable {w ρ ψ}

theorem map_weightedHomogeneousComponent_eq_coeff (he : (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom ψ).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w) = ρ.comp ψ) (G : MvPolynomial σ κ) (l : M) :
    ψ (weightedHomogeneousComponent w l G) = (ρ (ψ G)).coeff l := by
  have h := congrArg (fun y => y.coeff l) (RingHom.congr_fun he G)
  simp only [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.coeff_mapCoeffRingHom, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.coeff_weightCoaction] at h
  exact h

theorem apply_map_eq_single_of_isWeightedHomogeneous (he : (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom ψ).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction w) = ρ.comp ψ) {G : MvPolynomial σ κ} {l : M}
    (hG : IsWeightedHomogeneous w G l) : ρ (ψ G) = single l (ψ G) := by
  rw [← RingHom.comp_apply, ← he, RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.weightCoaction_eq_single_of_isWeightedHomogeneous w hG, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom_single]

end

end WeightGradingCoaction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
