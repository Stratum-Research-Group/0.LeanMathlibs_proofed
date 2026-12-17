import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousLogCoordLocalization
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}

abbrev weightZeroSubalgebra (i : K →ₐ[k] K') (R' : Subalgebra k K') : Subalgebra k K' := (R'.comap i).map i

theorem mem_weightZeroSubalgebra_iff {R' : Subalgebra k K'} {x : K'} : x ∈ weightZeroSubalgebra i R' ↔ x ∈ R' ∧ HasMuWeight i μ 0 x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf, hasMuWeight_zero_map i f⟩
  · rintro ⟨hx, g, rfl⟩
    refine ⟨g, ?_, by simp⟩
    show i g ∈ R'
    simpa using hx

theorem weightZeroSubalgebra_le (R' : Subalgebra k K') : weightZeroSubalgebra i R' ≤ R' := by
  rintro _ ⟨f, hf, rfl⟩
  exact hf

theorem mem_span_weightZeroSubalgebra_of_mem_span (hb : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsMuInvariant i μ E)
    {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E)
    {S : Set K'} (hS : ∀ f ∈ S, IsMuHomogeneous i μ f) {l : ℤ} {x : K'} (hx : HasMuWeight i μ l x) (hxs : x ∈ Desingularization.LogRegularModels.spanIn R' S) :
    x ∈ Submodule.span (weightZeroSubalgebra i R') {z | ∃ s ∈ S, ∃ a ∈ R', IsMuHomogeneous i μ a ∧ HasMuWeight i μ l z ∧ z = a * s} := by
  classical
  have hμ := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨h, hE, hh, hU, hhx⟩ := hG.denom (G := muGrading i ht htop) (A := E) (R := R') (muGrading_inv_of_isMuInvariant i ht htop hinv) hR
    (fun f hf => (isHomogeneous_muGrading_iff i ht htop f).2 (hS f hf)) ((isHomogeneous_muGrading_iff i ht htop x).2 ⟨l, hx⟩) hxs
  obtain ⟨wh, hwh⟩ := (isHomogeneous_muGrading_iff i ht htop h).1 hh
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  obtain ⟨n, f, gg, hsum⟩ := (Submodule.mem_span_set' (R := E)).1 (show h * x ∈ Submodule.span E S from hhx)
  have hdec : ∀ j, ∃ (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → K'),
      (∀ m, c m ∈ (muGrading i ht htop).pc m ∧ c m ∈ E) ∧ ((f j : E) : K') = ∑ m ∈ s, c m :=
    fun j => hG.decomp (muGrading_inv_of_isMuInvariant i ht htop hinv) (f j).2
  choose s c hc hfc using hdec
  have hw : ∀ j, ∃ w, HasMuWeight i μ w ((gg j : S) : K') := fun j => hS _ (gg j).2
  choose w hw using hw
  set P := (Finset.univ : Finset (Fin n)).sigma s with hP
  let term : (Σ _ : Fin n, Fin 1 → ℤ) → K' := fun q => c q.1 q.2 * (gg q.1 : K')
  let wt : (Σ _ : Fin n, Fin 1 → ℤ) → ℤ := fun q => q.2 0 + w q.1
  have hterm : ∀ q, HasMuWeight i μ (wt q) (term q) := fun q =>
    hasMuWeight_mul i hμ ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1) (hw q.1)
  have htot : ∑ q ∈ P, term q = h * x := by
    rw [← hsum, hP, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, hfc j, smul_eq_mul, Finset.sum_mul]
  set T := P.image wt ∪ {l + wh} with hT
  have hTl : l + wh ∈ T := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let W : ℤ → K' := fun t => (∑ q ∈ P with wt q = t, term q) - if t = l + wh then h * x else 0
  have hWmem : ∀ t ∈ T, W t ∈ WeightGrading.weightPiece i μ t := by
    intro t _
    rw [WeightGrading.mem_weightPiece]
    refine hasMuWeight_sub i (hasMuWeight_sum i _ _ fun q hq => ?_) ?_
    · have := (Finset.mem_filter.1 hq).2
      rw [← this]
      exact hterm q
    · split_ifs with h'
      · rw [h', add_comm]
        exact hasMuWeight_mul i hμ hwh hx
      · exact hasMuWeight_zero i t
  have hWsum : ∑ t ∈ T, W t = 0 := by
    simp only [W, Finset.sum_sub_distrib]
    rw [Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_union_left _ (Finset.mem_image_of_mem wt hq))]
    rw [Finset.sum_ite_eq' T (l + wh) (fun _ => h * x), if_pos hTl, htot, sub_self]
  have h0 := Desingularization.Families.TranscendentalPowers.eq_zero_of_sum_eq_zero_of_iSupIndep (WeightGrading.iSupIndep_weightPiece i μ ht) T W hWmem hWsum (l + wh) hTl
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
  · exact hasMuWeight_mul i hμ (hasMuWeight_inv i hwh) ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1)
  · have hq' : q.2 0 + w q.1 = l + wh := (Finset.mem_filter.1 hq).2
    have := hasMuWeight_mul i hμ (hasMuWeight_mul i hμ (hasMuWeight_inv i hwh) ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1)) (hw q.1)
    convert this using 1
    omega

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
