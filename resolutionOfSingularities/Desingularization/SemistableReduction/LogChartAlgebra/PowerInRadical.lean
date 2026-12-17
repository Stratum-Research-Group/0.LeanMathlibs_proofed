import Desingularization.SemistableReduction.LogChartAlgebra.ChartGrading
namespace Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_spanIn_pow_subset_of_subset_rad (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} {Sπ SJ : Set K} (fπ : Sπ.Finite) (sπ : Sπ ⊆ A)
    (sJ : SJ ⊆ A) (hcos : ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.spanIn R Sπ ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R SJ)) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.spanIn R (Sπ ^ M) ⊆ Desingularization.LogRegularModels.spanIn R SJ := by
  have hle : idealSpan A Sπ ≤ (idealSpan A SJ).radical := by
    unfold idealSpan
    rw [Ideal.span_le]
    intro t ht
    rw [SetLike.mem_coe, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP1, hP⟩
    have hR : Desingularization.LogRegularModels.localizationAt A P ∈ Desingularization.LogRegularModels.spec A := ⟨P, hP, rfl⟩
    obtain ⟨-, n, hn⟩ := hcos _ hR (subset_spanIn _ _ ht)
    rw [spanIn_spanIn] at hn
    obtain ⟨c, hc, hcU, hcn⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).1 hn
    have h1 : (⟨c, hc⟩ : A) * t ^ n ∈ idealSpan A SJ := (mem_spanIn_iff_mem_idealSpan sJ).1 (by simpa using hcn)
    have hcP : (⟨c, hc⟩ : A) ∉ P := not_mem_of_isUnit_locAt hP hcU
    exact hP.mem_of_pow_mem n ((hP.mem_or_mem (hP1 h1)).resolve_left hcP)
  have hfg : (idealSpan A Sπ).FG := by
    unfold idealSpan Ideal.span
    exact Submodule.fg_span (fπ.preimage Subtype.val_injective.injOn)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hfg
  refine ⟨N, fun M hM R hR => ?_⟩
  have hsub : Sπ ^ M ⊆ Desingularization.LogRegularModels.spanIn A SJ := by
    intro x hx
    have h1 : x ∈ span A Sπ ^ M := by
      rw [span_pow]
      exact subset_span hx
    have h2 : span A Sπ ^ M ≤ span A SJ := by
      rw [← map_idealSpan A sπ, ← map_idealSpan A sJ, ← Submodule.map_pow]
      exact Submodule.map_mono ((Ideal.pow_le_pow_right hM).trans hN)
    exact h2 h1
  exact spanIn_subset_spanIn_of_le le_rfl fun x hx => spanIn_subset_spanIn_of_le (le_of_mem_spec hR) (subset_spanIn R SJ) (hsub hx)

theorem rad_mono {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ Desingularization.LogRegularModels.spanIn R Y) : Desingularization.LogRegularModels.radical R X ⊆ Desingularization.LogRegularModels.radical R Y :=
  fun _ ⟨hf, n, hn⟩ => ⟨hf, n, spanIn_subset_spanIn_of_le le_rfl h hn⟩

theorem subset_rad {R : Subalgebra k K} {X : Set K} (h : X ⊆ R) : X ⊆ Desingularization.LogRegularModels.radical R X :=
  fun f hf => ⟨h hf, 1, by simpa using subset_spanIn R X hf⟩

theorem subset_of_isIdealSheaf {W : Desingularization.LogRegularModels.Model k K} {I : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsOpenSubspace W W) (hI : Desingularization.LogRegularModels.IsCoherentIdeal W I) {R} (hR : R ∈ W) :
    I R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hR
  obtain ⟨S, -, hS, -, e⟩ := hI A hA hAW
  rw [e R hRA]
  exact spanIn_subset_of_subset fun x hx => le_of_mem_spec hRA (hS hx)

theorem finite_pow {S : Set K} (h : S.Finite) : ∀ n : ℕ, (S ^ n).Finite := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    exact Set.finite_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h

end Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings
