import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra vk.integer K'}

abbrev weightZeroSubalgebra (i : K →ₐ[k] K') (R' : Subalgebra vk.integer K') : Subalgebra vk.integer K' := (R'.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer)

theorem mem_weightZeroSubalgebra {R' : Subalgebra vk.integer K'} {x : K'} : x ∈ weightZeroSubalgebra i R' ↔ x ∈ R' ∧ HasWeight i μ 0 x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf, hasWeight_zero_apply i f⟩
  · rintro ⟨hx, g, rfl⟩
    refine ⟨g, ?_, by simp⟩
    show i g ∈ R'
    simpa using hx

theorem weightZeroSubalgebra_le (R' : Subalgebra vk.integer K') : weightZeroSubalgebra i R' ≤ R' := by
  rintro _ ⟨f, hf, rfl⟩
  exact hf

theorem mem_span_weightZeroSubalgebra_of_mem_span (hb : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsWeightInvariant i μ E)
    {R' : Subalgebra vk.integer K'} (hR : R' ∈ spec E)
    {S : Set K'} (hS : ∀ f ∈ S, IsWeightHomogeneous i μ f) {l : ℤ} {x : K'} (hx : HasWeight i μ l x) (hxs : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' S) :
    x ∈ Submodule.span (weightZeroSubalgebra i R') {z | ∃ s ∈ S, ∃ a ∈ R', IsWeightHomogeneous i μ a ∧ HasWeight i μ l z ∧ z = a * s} := by
  classical
  have hμ := MuPowerGradings.ne_zero_of_transcendental i μ ht
  obtain ⟨h, hE, hh, hU, hhx⟩ := hG.denom (G := muGrading i ht htop) (A := E) (R := R') (muGrading_isHomogeneousSubalgebra i ht htop hinv) hR
    (fun f hf => (isHomogeneous_muGrading_iff i ht htop f).2 (hS f hf)) ((isHomogeneous_muGrading_iff i ht htop x).2 ⟨l, hx⟩) hxs
  obtain ⟨wh, hwh⟩ := (isHomogeneous_muGrading_iff i ht htop h).1 hh
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  obtain ⟨n, f, gg, hsum⟩ := (Submodule.mem_span_set' (R := E)).1 (show h * x ∈ Submodule.span E S from hhx)
  have hdec : ∀ j, ∃ (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → K'),
      (∀ m, c m ∈ (muGrading i ht htop).pc m ∧ c m ∈ E) ∧ ((f j : E) : K') = ∑ m ∈ s, c m :=
    fun j => hG.decomp (muGrading_isHomogeneousSubalgebra i ht htop hinv) (f j).2
  choose s c hc hfc using hdec
  have hw : ∀ j, ∃ w, HasWeight i μ w ((gg j : S) : K') := fun j => hS _ (gg j).2
  choose w hw using hw
  set P := (Finset.univ : Finset (Fin n)).sigma s with hP
  let term : (Σ _ : Fin n, Fin 1 → ℤ) → K' := fun q => c q.1 q.2 * (gg q.1 : K')
  let wt : (Σ _ : Fin n, Fin 1 → ℤ) → ℤ := fun q => q.2 0 + w q.1
  have hterm : ∀ q, HasWeight i μ (wt q) (term q) := fun q =>
    hasWeight_mul i hμ ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1) (hw q.1)
  have htot : ∑ q ∈ P, term q = h * x := by
    rw [← hsum, hP, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, hfc j, smul_eq_mul, Finset.sum_mul]
  set T := P.image wt ∪ {l + wh} with hT
  have hTl : l + wh ∈ T := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let W : ℤ → K' := fun t => (∑ q ∈ P with wt q = t, term q) - if t = l + wh then h * x else 0
  have hWmem : ∀ t ∈ T, W t ∈ MuPowerGradings.muPowerPiece i μ t := by
    intro t _
    rw [MuPowerGradings.mem_muPowerPiece_iff]
    refine hasWeight_sub i (hasWeight_sum i _ _ fun q hq => ?_) ?_
    · have := (Finset.mem_filter.1 hq).2
      rw [← this]
      exact hterm q
    · split_ifs with h'
      · rw [h', add_comm]
        exact hasWeight_mul i hμ hwh hx
      · exact hasWeight_zero i t
  have hWsum : ∑ t ∈ T, W t = 0 := by
    simp only [W, Finset.sum_sub_distrib]
    rw [Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_union_left _ (Finset.mem_image_of_mem wt hq))]
    rw [Finset.sum_ite_eq' T (l + wh) (fun _ => h * x), if_pos hTl, htot, sub_self]
  have h0 := MuPowerGradings.eq_zero_of_iSupIndep_of_sum_eq_zero (MuPowerGradings.iSupIndep_muPowerPiece i μ ht) T W hWmem hWsum (l + wh) hTl
  have hfil : h * x = ∑ q ∈ P with wt q = l + wh, term q := by
    simp only [W] at h0
    exact (sub_eq_zero.1 h0).symm
  have hx' : x = ∑ q ∈ P with wt q = l + wh, (h⁻¹ * c q.1 q.2) * (gg q.1 : K') := by
    have : x = h⁻¹ * (h * x) := by rw [← mul_assoc, inv_mul_cancel₀ hU.2.1, one_mul]
    rw [this, hfil, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
  rw [hx']
  refine Submodule.sum_mem _ fun q hq => Submodule.subset_span
    ⟨_, (gg q.1).2, h⁻¹ * c q.1 q.2, R'.mul_mem hU.2.2 (hle (hc q.1 q.2).2), ⟨-wh + q.2 0, ?_⟩, ?_, rfl⟩
  · exact hasWeight_mul i hμ (hasWeight_inv i hwh) ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1)
  · have hq' : q.2 0 + w q.1 = l + wh := (Finset.mem_filter.1 hq).2
    have := hasWeight_mul i hμ (hasWeight_mul i hμ (hasWeight_inv i hwh) ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1)) (hw q.1)
    convert this using 1
    omega

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
