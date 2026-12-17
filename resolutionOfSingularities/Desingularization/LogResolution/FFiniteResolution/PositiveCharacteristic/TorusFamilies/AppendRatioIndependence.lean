import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueOfLiftedCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ratiosAlgIndependent_append_ratio : RatiosAlgIndependentAppendRatio k := by
  intro K _ _ σ β z hz ρ F G F₀ G₀ hR hF₀ hG₀ hbG hbt
  have hloc : IsLocalRing z := isLocalRing_of_isLocalSubalgebra hz
  have hbG0 : HasCoeffsIn (z : Set K) (inrDegreeZeroPart G₀) := hasCoeffsIn_inrDegreeZeroPart z hG₀
  have hbF0 : HasCoeffsIn (z : Set K) (inrDegreeZeroPart F₀) := hasCoeffsIn_inrDegreeZeroPart z hF₀
  have hFi : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (hR.1 i).1
  have hGi : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (hR.1 i).2.1
  have hF' : ∀ i, HasCoeffsIn (z : Set K) (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀) i) := by
    intro i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasCoeffsIn_renameVars z _ (hFi i)
    · rw [Fin.append_right]; exact hF₀
  have hG' : ∀ i, HasCoeffsIn (z : Set K) (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀) i) := by
    intro i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasCoeffsIn_renameVars z _ (hGi i)
    · rw [Fin.append_right]; exact hG₀
  refine ⟨fun i => ⟨hF' i, hG' i, ?_⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasUnitCoeff_renameVars z sum_inl_injective (hR.1 i).2.2
    · rw [Fin.append_right]
      obtain ⟨d, hd⟩ := hbG
      refine ⟨d, ?_⟩
      rw [inrDegreeZeroPart_eq_of_field, coeff_inrDegreeZeroPart] at hd
      split_ifs at hd
      · exact hd
      · exact absurd rfl hd.2.1
  have hRL : ∀ D (g : (Fin ρ →₀ ℕ) → IsLocalRing.ResidueField z), (∃ α ∈ exponentBox ρ D, g α ≠ 0) →
      ∑ α ∈ exponentBox ρ D, C (g α) * monomialProduct D (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (F i) (hFi i)))
        (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (G i) (hGi i))) α ≠ 0 := by
    rintro D g ⟨α₀, hα₀, hg₀⟩
    choose y hy using fun α => IsLocalRing.residue_surjective (g α)
    have hqz : ∀ β, (polynomialOnBox D (fun a : exponentBox ρ D => (y a.1 : K))).coeff β ∈ z := by
      intro β; rw [coeff_polynomialOnBox]; split_ifs
      · exact (y _).2
      · exact z.zero_mem
    have hu := hR.2 D _ hqz ⟨α₀, by
      rw [coeff_polynomialOnBox, dif_pos hα₀]
      exact isUnitIn_of_residue_ne_zero z (y α₀) (by rw [hy]; exact hg₀)⟩ (degreeOf_polynomialOnBox_le _)
    rw [homogenizedSum_eq_sum_exponentBox (support_polynomialOnBox_subset _)] at hu
    have hsum' : ∑ α ∈ exponentBox ρ D, C ((polynomialOnBox D (fun a : exponentBox ρ D => (y a.1 : K))).coeff α) * monomialProduct D F G α =
        ∑ α ∈ exponentBox ρ D, C ((y α : K)) * monomialProduct D F G α :=
      Finset.sum_congr rfl fun α hα => by rw [coeff_polynomialOnBox, dif_pos hα]
    rw [hsum'] at hu
    have hS : HasCoeffsIn (z : Set K) (∑ α ∈ exponentBox ρ D, C ((y α : K)) * monomialProduct D F G α) :=
      hasCoeffsIn_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z _ (y α).2) (hasCoeffsIn_monomialProduct z F G hFi hGi α)
    rw [hasUnitCoeff_iff_map_residue_ne_zero z _ hS, map_residue_liftCoeffs_sum_monomialProduct z F G hFi hGi _ (fun α => (y α : K)) (fun α => (y α).2) hS] at hu
    intro h0
    apply hu
    rw [← h0]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hy α]
  have hGL : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts.inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z G₀ hG₀)) ≠ 0 := by
    have := (hasUnitCoeff_iff_map_residue_ne_zero z _ hbG0).mp hbG
    rwa [map_residue_liftCoeffs_inrDegreeZeroPart z G₀ hbG0 hG₀] at this
  have htL : MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F₀ hF₀) *
        Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts.inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z G₀ hG₀)) -
      MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z G₀ hG₀) *
        Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts.inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F₀ hF₀)) ≠ 0 := by
    have hT : HasCoeffsIn (z : Set K) (F₀ * inrDegreeZeroPart G₀ - G₀ * inrDegreeZeroPart F₀) := fun d => by
      rw [map_sub]; exact z.sub_mem (hasCoeffsIn_mul z hF₀ hbG0 d) (hasCoeffsIn_mul z hG₀ hbF0 d)
    have := (hasUnitCoeff_iff_map_residue_ne_zero z _ hT).mp hbt
    rw [liftCoeffs_eq_of_map_eq z _ hT (liftCoeffs z F₀ hF₀ * liftCoeffs z _ hbG0 - liftCoeffs z G₀ hG₀ * liftCoeffs z _ hbF0)
      (by simp only [map_sub, map_mul, map_liftCoeffs])] at this
    rw [map_sub, map_mul, map_mul, map_residue_liftCoeffs_inrDegreeZeroPart z G₀ hbG0 hG₀, map_residue_liftCoeffs_inrDegreeZeroPart z F₀ hbF0 hF₀] at this
    exact this
  intro D q hqz hqu hdeg
  have hsupp := support_subset_exponentBox_of_degreeOf_le hdeg
  rw [homogenizedSum_eq_sum_exponentBox hsupp]
  have hS : HasCoeffsIn (z : Set K) (∑ ν ∈ exponentBox (ρ + 1) D, C (q.coeff ν) *
      monomialProduct D (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀))
        (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν) :=
    hasCoeffsIn_sum z _ _ fun ν _ => hasCoeffsIn_mul z (hasCoeffsIn_C z _ (hqz ν)) (hasCoeffsIn_monomialProduct z _ _ hF' hG' ν)
  rw [hasUnitCoeff_iff_map_residue_ne_zero z _ hS, map_residue_liftCoeffs_sum_monomialProduct z _ _ hF' hG' _ (fun ν => q.coeff ν) hqz hS]
  have eF : (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ (hF' i))) =
      Fin.append (fun i => renameVars Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (F i) (hFi i))))
        (fun _ : Fin 1 => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F₀ hF₀)) := by
    funext i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [liftCoeffs_congr z (Fin.append_left _ _ i) (hF' _) (hasCoeffsIn_renameVars z _ (hFi i)), map_residue_liftCoeffs_renameVars z (F i) _ (hFi i),
        Fin.append_left]
    · rw [liftCoeffs_congr z (Fin.append_right _ _ a) (hF' _) hF₀, Fin.append_right]
  have eG : (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ (hG' i))) =
      Fin.append (fun i => renameVars Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (G i) (hGi i))))
        (fun _ : Fin 1 => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z G₀ hG₀)) := by
    funext i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [liftCoeffs_congr z (Fin.append_left _ _ i) (hG' _) (hasCoeffsIn_renameVars z _ (hGi i)), map_residue_liftCoeffs_renameVars z (G i) _ (hGi i),
        Fin.append_left]
    · rw [liftCoeffs_congr z (Fin.append_right _ _ a) (hG' _) hG₀, Fin.append_right]
  rw [eF, eG]
  refine sum_exponentBox_succ_monomialProduct_append_ne_zero _ _ _ _ hRL hGL htL D (fun ν => IsLocalRing.residue z ⟨q.coeff ν, hqz ν⟩) ?_
  obtain ⟨ν₀, hν₀⟩ := hqu
  refine ⟨ν₀, hsupp (MvPolynomial.mem_support_iff.mpr hν₀.2.1), ?_⟩
  intro h0
  exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    ((isUnitIn_iff_isUnit z _).mp hν₀)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
