import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueOfDegreeZeroPart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem rankConditionAppendTranscendental : RankConditionAppendTranscendental vk := by
  intro K _ _ σ β z hz ρ F G F₀ G₀ hR hF₀ hG₀ hbG hbt
  have hloc : IsLocalRing z := isLocalRing_of_isLocalSubalgebra hz
  have hbG0 : HasCoeffsIn (z : Set K) (degreeZeroPartInr G₀) := hasCoeffsIn_degreeZeroPartInr z hG₀
  have hbF0 : HasCoeffsIn (z : Set K) (degreeZeroPartInr F₀) := hasCoeffsIn_degreeZeroPartInr z hF₀
  have hFi : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (hR.1 i).1
  have hGi : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (hR.1 i).2.1
  have hF' : ∀ i, HasCoeffsIn (z : Set K) (Fin.append (fun i => rename Sum.inl (F i)) (fun _ : Fin 1 => F₀) i) := by
    intro i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasCoeffsIn_rename z _ (hFi i)
    · rw [Fin.append_right]; exact hF₀
  have hG' : ∀ i, HasCoeffsIn (z : Set K) (Fin.append (fun i => rename Sum.inl (G i)) (fun _ : Fin 1 => G₀) i) := by
    intro i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasCoeffsIn_rename z _ (hGi i)
    · rw [Fin.append_right]; exact hG₀
  refine ⟨fun i => ⟨hF' i, hG' i, ?_⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact hasUnitCoeff_rename z sum_inl_injective (hR.1 i).2.2
    · rw [Fin.append_right]
      obtain ⟨d, hd⟩ := hbG
      refine ⟨d, ?_⟩
      rw [degreeZeroPartInr_eq_degreeZeroInRight, coeff_degreeZeroInRight] at hd
      split_ifs at hd
      · exact hd
      · exact absurd rfl hd.2.1
  have hRL : ∀ D (g : (Fin ρ →₀ ℕ) → IsLocalRing.ResidueField z), (∃ α ∈ boxExponents ρ D, g α ≠ 0) →
      ∑ α ∈ boxExponents ρ D, C (g α) * pairMonomial D (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z (F i) (hFi i)))
        (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z (G i) (hGi i))) α ≠ 0 := by
    rintro D g ⟨α₀, hα₀, hg₀⟩
    choose y hy using fun α => IsLocalRing.residue_surjective (g α)
    have hqz : ∀ β, (polynomialOnBox D (fun a : boxExponents ρ D => (y a.1 : K))).coeff β ∈ z := by
      intro β; rw [coeff_polynomialOnBox]; split_ifs
      · exact (y _).2
      · exact z.zero_mem
    have hu := hR.2 D _ hqz ⟨α₀, by
      rw [coeff_polynomialOnBox, dif_pos hα₀]
      exact isUnitIn_of_residue_ne_zero z (y α₀) (by rw [hy]; exact hg₀)⟩ (degreeOf_polynomialOnBox_le _)
    rw [homogenization_eq_sum_boxExponents (support_polynomialOnBox_subset _)] at hu
    have hsum' : ∑ α ∈ boxExponents ρ D, C ((polynomialOnBox D (fun a : boxExponents ρ D => (y a.1 : K))).coeff α) * pairMonomial D F G α =
        ∑ α ∈ boxExponents ρ D, C ((y α : K)) * pairMonomial D F G α :=
      Finset.sum_congr rfl fun α hα => by rw [coeff_polynomialOnBox, dif_pos hα]
    rw [hsum'] at hu
    have hS : HasCoeffsIn (z : Set K) (∑ α ∈ boxExponents ρ D, C ((y α : K)) * pairMonomial D F G α) :=
      hasCoeffsIn_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z _ (y α).2) (hasCoeffsIn_pairMonomial z F G hFi hGi α)
    rw [hasUnitCoeff_iff_map_residue_ne_zero z _ hS, map_residue_liftToSubalgebra_sum_pairMonomial z F G hFi hGi _ (fun α => (y α : K)) (fun α => (y α).2) hS] at hu
    intro h0
    apply hu
    rw [← h0]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hy α]
  have hGL : degreeZeroInRight (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z G₀ hG₀)) ≠ 0 := by
    have := (hasUnitCoeff_iff_map_residue_ne_zero z _ hbG0).mp hbG
    rwa [map_residue_liftToSubalgebra_degreeZeroPartInr z G₀ hbG0 hG₀] at this
  have htL : MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z F₀ hF₀) *
        degreeZeroInRight (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z G₀ hG₀)) -
      MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z G₀ hG₀) *
        degreeZeroInRight (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z F₀ hF₀)) ≠ 0 := by
    have hT : HasCoeffsIn (z : Set K) (F₀ * degreeZeroPartInr G₀ - G₀ * degreeZeroPartInr F₀) := fun d => by
      rw [map_sub]; exact z.sub_mem (hasCoeffsIn_mul z hF₀ hbG0 d) (hasCoeffsIn_mul z hG₀ hbF0 d)
    have := (hasUnitCoeff_iff_map_residue_ne_zero z _ hT).mp hbt
    rw [liftToSubalgebra_unique z _ hT (liftToSubalgebra z F₀ hF₀ * liftToSubalgebra z _ hbG0 - liftToSubalgebra z G₀ hG₀ * liftToSubalgebra z _ hbF0)
      (by simp only [RingHom.map_sub, map_mul, map_liftToSubalgebra])] at this
    rw [RingHom.map_sub, map_mul, map_mul, map_residue_liftToSubalgebra_degreeZeroPartInr z G₀ hbG0 hG₀, map_residue_liftToSubalgebra_degreeZeroPartInr z F₀ hbF0 hF₀] at this
    exact this
  intro D q hqz hqu hdeg
  have hsupp := support_subset_boxExponents hdeg
  rw [homogenization_eq_sum_boxExponents hsupp]
  have hS : HasCoeffsIn (z : Set K) (∑ ν ∈ boxExponents (ρ + 1) D, C (q.coeff ν) *
      pairMonomial D (Fin.append (fun i => rename Sum.inl (F i)) (fun _ : Fin 1 => F₀))
        (Fin.append (fun i => rename Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν) :=
    hasCoeffsIn_sum z _ _ fun ν _ => hasCoeffsIn_mul z (hasCoeffsIn_C z _ (hqz ν)) (hasCoeffsIn_pairMonomial z _ _ hF' hG' ν)
  rw [hasUnitCoeff_iff_map_residue_ne_zero z _ hS, map_residue_liftToSubalgebra_sum_pairMonomial z _ _ hF' hG' _ (fun ν => q.coeff ν) hqz hS]
  have eF : (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z _ (hF' i))) =
      Fin.append (fun i => rename Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z (F i) (hFi i))))
        (fun _ : Fin 1 => MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z F₀ hF₀)) := by
    funext i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [liftToSubalgebra_congr z (Fin.append_left _ _ i) (hF' _) (hasCoeffsIn_rename z _ (hFi i)), map_residue_liftToSubalgebra_rename_inl z (F i) _ (hFi i),
        Fin.append_left]
    · rw [liftToSubalgebra_congr z (Fin.append_right _ _ a) (hF' _) hF₀, Fin.append_right]
  have eG : (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z _ (hG' i))) =
      Fin.append (fun i => rename Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z (G i) (hGi i))))
        (fun _ : Fin 1 => MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z G₀ hG₀)) := by
    funext i; refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · rw [liftToSubalgebra_congr z (Fin.append_left _ _ i) (hG' _) (hasCoeffsIn_rename z _ (hGi i)), map_residue_liftToSubalgebra_rename_inl z (G i) _ (hGi i),
        Fin.append_left]
    · rw [liftToSubalgebra_congr z (Fin.append_right _ _ a) (hG' _) hG₀, Fin.append_right]
  rw [eF, eG]
  refine sum_pairMonomial_append_ne_zero _ _ _ _ hRL hGL htL D (fun ν => IsLocalRing.residue z ⟨q.coeff ν, hqz ν⟩) ?_
  obtain ⟨ν₀, hν₀⟩ := hqu
  refine ⟨ν₀, hsupp (MvPolynomial.mem_support_iff.mpr hν₀.2.1), ?_⟩
  intro h0
  exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    ((isUnitIn_iff_isUnit z _).mp hν₀)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
