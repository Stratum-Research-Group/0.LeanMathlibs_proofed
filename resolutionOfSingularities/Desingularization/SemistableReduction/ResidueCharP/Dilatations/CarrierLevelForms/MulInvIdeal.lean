import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsInImageSubalgebra
import Desingularization.SemistableReduction.SeriesFamilies.LogTranslation
import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomial
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulInvIdeal_image_mul_left (S : Subalgebra k K) (D : Set K) {c : K} (hc : c ≠ 0) : mulInvIdeal S ((fun δ => c * δ) '' D) = mulInvIdeal S D := by
  unfold mulInvIdeal
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, z, hz, rfl⟩
    exact ⟨δ, hδ, z * c, fun δ' hδ' => by rw [mul_assoc]; exact hz _ ⟨δ', hδ', rfl⟩, by ring⟩
  · rintro ⟨δ, hδ, z, hz, rfl⟩
    refine ⟨c * δ, ⟨δ, hδ, rfl⟩, z * c⁻¹, ?_, by field_simp⟩
    rintro _ ⟨δ', hδ', rfl⟩
    have h2 : z * c⁻¹ * (c * δ') = z * δ' := by field_simp
    rw [h2]
    exact hz δ' hδ'

theorem mul_mem_of_mem_span (S : Subalgebra k K) {D₀ : Set K} {z : K} {M : Submodule S K} (hz : ∀ δ ∈ D₀, z * δ ∈ M) {δ : K}
    (hδ : δ ∈ Submodule.span S D₀) : z * δ ∈ M := by
  induction hδ using Submodule.span_induction with
  | mem x hx => exact hz x hx
  | zero => rw [mul_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact M.add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact M.smul_mem a hx

theorem mulInvIdeal_eq_of_subset_span (S : Subalgebra k K) {D₀ D : Set K} (h0 : D₀ ⊆ D) (h1 : D ⊆ Desingularization.LogRegularModels.spanIn S D₀) : mulInvIdeal S D = mulInvIdeal S D₀ := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨δ, hδ, z, hz, rfl⟩
    exact mul_mem_of_mem_span S (M := Submodule.span S {x | ∃ δ ∈ D₀, ∃ z : K, (∀ δ' ∈ D₀, z * δ' ∈ S) ∧ x = z * δ})
      (fun δ₀ hδ₀ => Submodule.subset_span ⟨δ₀, hδ₀, z, fun δ' hδ' => hz δ' (h0 hδ'), rfl⟩) (h1 hδ)
  · refine Submodule.span_mono ?_
    rintro _ ⟨δ, hδ, z, hz, rfl⟩
    refine ⟨δ, h0 hδ, z, fun δ' hδ' => ?_, rfl⟩
    have h3 := mul_mem_of_mem_span S (M := (1 : Submodule S K)) (z := z) (D₀ := D₀)
      (fun δ₀ hδ₀ => Submodule.mem_one.2 ⟨(⟨_, hz δ₀ hδ₀⟩ : S), rfl⟩) (h1 hδ')
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 h3
    rw [← hy]
    exact y.2

theorem mulInvIdeal_subset (S : Subalgebra k K) (D : Set K) : mulInvIdeal S D ⊆ S := by
  intro x hx
  have h1 : x ∈ (1 : Submodule S K) := by
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨δ, hδ, z, hz, rfl⟩
    exact Submodule.mem_one.2 ⟨⟨_, hz δ hδ⟩, rfl⟩
  obtain ⟨y, hy⟩ := Submodule.mem_one.1 h1
  rw [← hy]
  exact y.2

theorem preservesCoeffs_mulInvIdeal (hK : CoeffPreservationProperties k) {σ : Type} (τ : SeriesAlgHom k K σ) {S : Subalgebra k K} (hk : PreservesCoeffs τ (S : Set K)) {D : Set K}
    (hD : ∀ δ ∈ D, MapsToUnitMultiple (S : Set K) τ δ) : PreservesCoeffs τ (mulInvIdeal S D) := by
  intro f hf
  refine hK.kspan τ hk ?_ f hf
  rintro _ ⟨δ, hδ, z, hz, rfl⟩
  have key : ∀ δ' ∈ D, HasCoeffsIn (S : Set K) (τ z * C δ') := by
    intro δ' hδ'
    obtain ⟨u, hu, hu1, he⟩ := hD δ' hδ'
    have hU : Desingularization.LogRegularModels.IsUnitIn S (constantCoeff u) := by
      rw [hu1]; exact ⟨one_mem S, one_ne_zero, by rw [inv_one]; exact one_mem S⟩
    obtain ⟨hinv, hmul⟩ := FlattenSeries.hasCoeffsIn_inv_of_isUnit hu hU
    have e : τ z * C δ' = τ (z * δ') * u⁻¹ := by
      rw [map_mul, he, mul_assoc, mul_assoc, hmul, mul_one]
    rw [e, FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring]
    exact Subring.mul_mem _ ((FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring S _).1 (hk _ (hz δ' hδ'))) ((FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring S _).1 hinv)
  obtain ⟨u, hu, -, he⟩ := hD δ hδ
  have e : τ (z * δ) = u * (τ z * C δ) := by rw [map_mul, he]; ring
  rw [e]
  refine FlattenSeries.hasCoeffsIn_span_mul hu fun d => Submodule.subset_span ⟨δ, hδ, coeff d (τ z), fun δ' hδ' => ?_, ?_⟩
  · have h4 := key δ' hδ' d
    rwa [coeff_mul_C] at h4
  · rw [coeff_mul_C]

theorem mulInvIdeal_eq_spanIn_monomials [Desingularization.PerfectBaseField k] (π : Desingularization.LogRegularModels.IdealSheaf k K) {R : Subalgebra k K} (hR : IsPoint R) (hπ : π R ⊆ R) (hg : Desingularization.LogRegularModels.IsLogRegular π R) {D : Set K}
    (hD : ∀ δ ∈ D, δ = 0 ∨ ∃ v m m₀, Desingularization.LogRegularModels.IsUnitIn R v ∧ m ∈ Desingularization.LogRegularModels.monomials π R ∧ m₀ ∈ Desingularization.LogRegularModels.monomials π R ∧ δ = v * m / m₀) :
    mulInvIdeal R D = Desingularization.LogRegularModels.spanIn R (mulInvIdeal R D ∩ Desingularization.LogRegularModels.monomials π R) := by
  obtain ⟨C₀⟩ := hg
  have hTP := ChartAxioms.existsUniqueTaylorMapAtPoint k
  obtain ⟨τ, h0, hT, hk⟩ := (hTP K π R hR C₀).1 1
  have hk' : PreservesCoeffs τ (R : Set K) := hk R.one_mem
  have hsM : ∀ m ∈ Desingularization.LogRegularModels.monomials π R, MapsToUnitMultiple (R : Set K) τ m := by
    intro m hm
    obtain ⟨u, hu, he⟩ := CoeffUnits.exists_logTranslation_eq_C_mul (ChartAxioms.monomialDivisorUnitTimesMonomial k) hTP hR C₀ τ h0 hT hm
    refine ⟨u, hu, ?_, he⟩
    have h5 := congrArg constantCoeff he
    rw [h0, map_mul, constantCoeff_C] at h5
    exact (mul_eq_left₀ hm.2.1).1 h5.symm
  have hs : ∀ δ ∈ D, MapsToUnitMultiple (R : Set K) τ δ := by
    intro δ hδ
    rcases hD δ hδ with rfl | ⟨v, m, m₀, hv, hm, hm₀, rfl⟩
    · exact ⟨1, fun d => by classical rw [coeff_one]; split_ifs <;> simp [one_mem R, zero_mem R], by simp, by simp⟩
    · rw [div_eq_mul_inv]
      exact LogCoordinateSystems.mapsToUnitMultiple_mul (LogCoordinateSystems.mapsToUnitMultiple_mul (LogCoordinateSystems.mapsToUnitMultiple_of_isUnit h0 hk' hv) (hsM m hm)) (LogCoordinateSystems.mapsToUnitMultiple_inv hm₀.2.1 (hsM m₀ hm₀))
  have hML := ChartAxioms.taylorStableIdealMonomial k K π R hR C₀ τ (mulInvIdeal R D) h0 hT (mulInvIdeal_subset R D) (StableIdealsRestrictAndPullBack.spanIn_spanIn R _)
    (preservesCoeffs_mulInvIdeal (ChartAxioms.coeffPreservationProperties k) τ hk' hs)
  apply Set.Subset.antisymm
  · intro x hx
    rw [hML] at hx
    refine Submodule.span_mono ?_ hx
    rintro y ⟨hy, a, ha, rfl⟩
    exact ⟨hy, (ChartAxioms.monoidMonomialsAreMonomial k K π R hR hπ C₀ a ha).1⟩
  · intro x hx
    have h6 : Desingularization.LogRegularModels.spanIn R (mulInvIdeal R D) = mulInvIdeal R D := StableIdealsRestrictAndPullBack.spanIn_spanIn R _
    rw [← h6]
    exact Submodule.span_mono Set.inter_subset_left hx

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
