import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryCompatibleExponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem chartLogCoordinatesOfStratum : ChartLogCoordinatesOfStratum.{u} p := by
  classical
  intro K _ _ _ F nD D V hGS A r Q e α β hAc hAV T hb u hu hαu
  have hVv := hGS.2.2.1
  have hπI := BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors hGS
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have huV := hAV hu
  have hπu : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D u ⊆ u := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset hVv hπI huV
  obtain ⟨⟨Cu, hCuQ⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ShrunkChartStrata.isSncWithDivisors_of_isUnitIn_unitMonomial hGS hAV hb u hu hαu
  obtain ⟨ρ, hρ, huρ, -, hnon⟩ := exists_stratum_monomial_mem_nonUnitsIn hGS huV Cu hCuQ
  refine ⟨ρ, hρ, huρ, ?_⟩
  rintro ⟨Cρ, hCρQ, t, φ, ht, hφ, hφu, hδ, hdec, hCt, h4, h5⟩
  have hρV := hρ.1
  have hdown : ∀ q ∈ Q, IsUnitIn ρ (unitMonomial e q) → IsUnitIn u (unitMonomial e q) :=
    fun q hq h => isUnitIn_unitMonomial_of_isUnitIn_of_le T hb hu hπu huρ Cu hnon hq h
  have hA := fun i => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial Cu (DualMonomials.unitMonomial_mem_boundaryMonoid_of_isBoundaryCompatibleChart T hb hu (ht i) hπu)
  choose a ha hau using hA
  have hau' : ∀ i, IsUnitIn u (unitMonomial e (t i) / unitMonomial Cu.e (a i)) := hau
  have hsl : ∀ l, (Pi.single l 1 : Fin Cu.r → ℤ) ∈ Cu.Q := by
    intro l; rw [hCuQ]; intro j; by_cases hj : j = l
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj]
  have hxM : ∀ l, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial Cu.e (Pi.single l 1) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ρ := fun l =>
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.mem_boundaryMonoid_of_le hI hVv hπI huV hρV huρ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial_mem_boundaryMonoid hπu Cu (hsl l)).1
  have hB := fun l => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial Cρ (hxM l)
  choose b hbQ hbu using hB
  have hbu' : ∀ l, IsUnitIn ρ (unitMonomial Cu.e (Pi.single l 1) / unitMonomial Cρ.e (b l)) := hbu
  have hbne : ∀ l, b l ≠ 0 := by
    intro l h0
    have h1 := hbu' l
    rw [h0, unitMonomial_zero, div_one] at h1
    have hl0 : (Pi.single l 1 : Fin Cu.r → ℤ) ≠ 0 := by
      intro h; have := congrFun h l; simp at this
    exact (hnon _ (hsl l) hl0).2 h1
  have hb0 : ∀ l j, 0 ≤ b l j := fun l j => (hCρQ _).1 (hbQ l) j
  have hsum : ∀ i, (Pi.single i 1 : Fin Cρ.r → ℤ) = ∑ l, (a i l).toNat • b l := fun i =>
    single_eq_sum_toNat_smul_of_isUnitIn huρ Cu Cρ hCuQ hCρQ b hbQ hbu' i (hCt i) (ha i) (hau' i)
  obtain ⟨cβ, g₁, g₂, hg₁Q, hg₂Q, hg₁, hg₂, hβdec⟩ := hdec β T.βint.1
  have hsurj := exists_exponent_ne_zero_of_isBoundaryCompatibleChart T hb hu hπu Cu hCuQ t a ha hau' cβ g₁ g₂ (hdown g₁ hg₁Q hg₁) (hdown g₂ hg₂Q hg₂) hβdec
  have hsurj' : ∀ l, ∃ i, (fun i l => (a i l).toNat) i l ≠ 0 := hsurj
  obtain ⟨σ, hσ⟩ := exists_equiv_eq_single_of_sum_eq_single (fun i l => (a i l).toNat) b hb0 hbne hsum hsurj'
  have ha_eq : ∀ i, a i = Pi.single (σ i) 1 := by
    intro i; funext l
    have h1 := hσ i l
    have h0 := (hCuQ _).1 (ha i) l
    by_cases hl : l = σ i
    · subst hl; rw [if_pos rfl] at h1; rw [Pi.single_eq_same]; omega
    · rw [if_neg hl] at h1; rw [Pi.single_eq_of_ne hl]; omega
  refine ⟨Cu, hCuQ, fun l => t (σ.symm l), fun l => φ (σ.symm l), fun l => ht _, fun l => hφ _,
    fun l q hq hqu => hφu _ q hq (isUnitIn_of_le huρ hqu), fun l l' => ?_, fun a' ha' => ?_, fun l => ?_, fun l => ?_,
    fun j O hO huO => ?_⟩
  · rw [hδ (σ.symm l) (σ.symm l')]
    simp only [Equiv.apply_eq_iff_eq]
  · obtain ⟨c, f₁, f₂, h1Q, h2Q, h1, h2, heq⟩ := hdec a' ha'
    refine ⟨fun l => c (σ.symm l), f₁, f₂, h1Q, h2Q, hdown f₁ h1Q h1, hdown f₂ h2Q h2, ?_⟩
    rw [heq]
    congr 1
    exact (Equiv.sum_comp σ.symm (fun i => c i • t i)).symm
  · have h1 := hau' (σ.symm l)
    rw [ha_eq, Equiv.apply_symm_apply, unitMonomial_single] at h1
    exact isUnitIn_div_symm h1
  · obtain ⟨j, O, hO, hρO, hnuO, hother⟩ := h4 (σ.symm l)
    exact ⟨j, O, hO, huρ.trans hρO, hnuO, fun l' hl' => hother _ (fun h => hl' (σ.symm.injective h))⟩
  · have hval : IsValuationSubalgebra O := ((hGS.2.1.1 j).2 O hO).2.1.1
    have hπpu : pullback F.X F.π u ⊆ u :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset hVv (BoundaryIdealCoherence.isCoherentIdeal_pullback_boundaryIdeal hGS) huV
    have hsp := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap.spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn huO hval hO hπpu
    have hβmem : unitMonomial e β ∈ u := MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hu T.βint.1
    have hβrad : unitMonomial e β ∈ radicalIn u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D u) := by
      rw [(hb u hu).2]
      exact ⟨hβmem, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, N, hN⟩ := hβrad
    have hβnu : ¬ IsUnitIn O (unitMonomial e β) := fun h => (hsp hN).2 (isUnitIn_pow h N)
    by_contra hall
    push Not at hall
    have hunit : ∀ i, IsUnitIn O (unitMonomial e (t i)) := by
      intro i
      have h1 := hall (σ i)
      rw [Equiv.symm_apply_apply] at h1
      by_contra hn
      exact h1 ⟨huO (MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hu (ht i)), hn⟩
    apply hβnu
    have heqβ : unitMonomial e β = unitMonomial e g₁ * (∏ i, unitMonomial e (t i) ^ cβ i) / unitMonomial e g₂ := by
      rw [eq_div_iff (unitMonomial_ne_zero e g₂), ← unitMonomial_add, hβdec, unitMonomial_add, unitMonomial_sum]
      congr 1
      exact Finset.prod_congr rfl fun i _ => unitMonomial_nsmul _ _ _
    rw [heqβ]
    refine isUnitIn_div (isUnitIn_mul (isUnitIn_of_le huO (hdown g₁ hg₁Q hg₁)) (isUnitIn_prod _ _ fun i _ => isUnitIn_pow (hunit i) _))
      (isUnitIn_of_le huO (hdown g₂ hg₂Q hg₂))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
