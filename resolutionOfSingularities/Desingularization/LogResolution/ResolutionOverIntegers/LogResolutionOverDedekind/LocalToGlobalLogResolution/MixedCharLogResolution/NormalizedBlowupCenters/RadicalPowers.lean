import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_spanIn_pow_subset_of_subset_radicalIn (hB : SpecAxioms k) {A : Subalgebra k K} {Sπ SJ : Set K} (fπ : Sπ.Finite) (sπ : Sπ ⊆ A)
    (sJ : SJ ⊆ A) (hcos : ∀ R ∈ spec A, spanIn R Sπ ⊆ radicalIn R (spanIn R SJ)) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ R ∈ spec A, spanIn R (Sπ ^ M) ⊆ spanIn R SJ := by
  have hle : spanIdeal A Sπ ≤ (spanIdeal A SJ).radical := by
    unfold spanIdeal; rw [Ideal.span_le]; intro t ht
    rw [SetLike.mem_coe, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP1, hP⟩
    have hR : localizationAt A P ∈ spec A := ⟨P, hP, rfl⟩
    obtain ⟨-, n, hn⟩ := hcos _ hR (subset_spanIn _ _ ht)
    rw [spanIn_spanIn] at hn
    obtain ⟨c, hc, hcU, hcn⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).1 hn
    have h1 : (⟨c, hc⟩ : A) * t ^ n ∈ spanIdeal A SJ := (mem_spanIn_iff_mem_spanIdeal sJ).1 (by simpa using hcn)
    have hcP : (⟨c, hc⟩ : A) ∉ P := not_mem_of_isUnitIn_localizationAt hP hcU
    exact hP.mem_of_pow_mem n ((hP.mem_or_mem (hP1 h1)).resolve_left hcP)
  have hfg : (spanIdeal A Sπ).FG := by
    unfold spanIdeal Ideal.span
    exact Submodule.fg_span (fπ.preimage Subtype.val_injective.injOn)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hfg
  refine ⟨N, fun M hM R hR => ?_⟩
  have hsub : Sπ ^ M ⊆ spanIn A SJ := by
    intro x hx
    have h1 : x ∈ span A Sπ ^ M := by rw [span_pow]; exact subset_span hx
    have h2 : span A Sπ ^ M ≤ span A SJ := by
      rw [← map_spanIdeal_eq_span A sπ, ← map_spanIdeal_eq_span A sJ, ← Submodule.map_pow]
      exact Submodule.map_mono ((Ideal.pow_le_pow_right hM).trans hN)
    exact h2 h1
  exact spanIn_subset_spanIn_of_le_of_subset le_rfl fun x hx => spanIn_subset_spanIn_of_le_of_subset (le_of_mem_spec hR) (subset_spanIn R SJ) (hsub hx)

theorem radicalIn_mono {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ spanIn R Y) : radicalIn R X ⊆ radicalIn R Y :=
  fun _ ⟨hf, n, hn⟩ => ⟨hf, n, spanIn_subset_spanIn_of_le_of_subset le_rfl h hn⟩

theorem subset_radicalIn {R : Subalgebra k K} {X : Set K} (h : X ⊆ R) : X ⊆ radicalIn R X :=
  fun f hf => ⟨h hf, 1, by simpa using subset_spanIn R X hf⟩

theorem subset_of_isCoherentIdeal {W : PointSpace k K} {I : IdealSheaf k K} (hW : IsOpenSubspace W W) (hI : IsCoherentIdeal W I) {R} (hR : R ∈ W) :
    I R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hR
  obtain ⟨S, -, hS, -, e⟩ := hI A hA hAW
  rw [e R hRA]
  exact spanIn_subset_of_subset fun x hx => le_of_mem_spec hRA (hS hx)

theorem finite_pow {S : Set K} (h : S.Finite) : ∀ n : ℕ, (S ^ n).Finite := by
  intro n
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartGrading
