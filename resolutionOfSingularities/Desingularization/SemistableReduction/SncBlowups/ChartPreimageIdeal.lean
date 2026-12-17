import Desingularization.SemistableReduction.SncBlowups.WeightedBlowupChartNormal
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pow_mul_le_of_le_span_sup_of_mul_self_le {O : Subalgebra k K} {φ : K} (hφ : φ ∈ O) {J I N0 T : Submodule O K}
    (hJ : J ≤ Submodule.span O {φ} ⊔ I) (hI1 : I ≤ 1) (hN0I : N0 ≤ I) (hIT : I * I ≤ T) (t : ℕ)
    (hstep : ∀ m ∈ N0, φ ^ t * m ∈ T) : J ^ t * N0 ≤ T := by
  have hsing : ∀ n : ℕ, Submodule.span O {φ ^ n} ≤ 1 := fun n =>
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (mem_one_of_mem (O.pow_mem hφ n)))
  have hφ1 : Submodule.span O {φ} ≤ 1 :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (mem_one_of_mem hφ))
  have hP : ∀ n : ℕ, J ^ n ≤ Submodule.span O {φ ^ n} ⊔ I := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]; exact le_sup_left
    | succ n ih =>
      rw [pow_succ]
      refine (mul_le_mul' ih hJ).trans ?_
      rw [Submodule.mul_sup, Submodule.sup_mul, Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · rw [Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ]; exact le_sup_left
      · exact le_sup_of_le_right (le_trans (mul_le_mul' (le_refl I) hφ1) (le_of_eq (mul_one I)))
      · exact le_sup_of_le_right (le_trans (mul_le_mul' (hsing n) (le_refl I)) (le_of_eq (one_mul I)))
      · exact le_sup_of_le_right (le_trans (mul_le_mul' (le_refl I) hI1) (le_of_eq (mul_one I)))
  refine (mul_le_mul' (hP t) le_rfl).trans ?_
  rw [Submodule.sup_mul]
  refine sup_le (Submodule.mul_le.2 fun a ha m hm => ?_) ((mul_le_mul' le_rfl hN0I).trans hIT)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]; exact T.smul_mem c (hstep m hm)

theorem chartPreimageIdeal_subset_and_mem_integralClosureIdeal (hI : IntegralClosureProperties k) {O ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ)
    {φ : ξ} (hφO : (φ : K) ∈ O) (hφ : Desingularization.LogRegularModels.IsUnitIn ξ (φ : K)) {S : Set K'}
    (hNn : IsNormal (Desingularization.LogRegularModels.normalization (residueImage ρ O))) (hSN : S ⊆ Desingularization.LogRegularModels.normalization (residueImage ρ O))
    (hφS : ρ φ ∈ Desingularization.LogRegularModels.radical (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S) {t0 : ℕ}
    (ht0 : ∀ z ∈ Desingularization.LogRegularModels.normalization (residueImage ρ O), ρ φ ^ t0 * z ∈ residueImage ρ O) {s d : ℕ} (hs : t0 + 1 ≤ s) :
    chartPreimageIdeal O ρ φ S s d ⊆ O ∧
    (∀ f ∈ chartPreimageIdeal O ρ φ S s d, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈
      Desingularization.LogRegularModels.integralClosureIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ((Submodule.span (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S ^ d :
        Submodule (Desingularization.LogRegularModels.normalization (residueImage ρ O)) K') : Set K')) ∧
    (∀ h ∈ Desingularization.LogRegularModels.integralClosureIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ((Submodule.span (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S ^ d :
        Submodule (Desingularization.LogRegularModels.normalization (residueImage ρ O)) K') : Set K'), ρ φ ^ s * h ∈ residueImage ρ O ∧
      ∃ f ∈ chartPreimageIdeal O ρ φ S s d, ∃ hf : f ∈ ξ, ρ ⟨f, hf⟩ = ρ φ ^ s * h) ∧
    (∀ f ∈ chartPreimageIdeal O ρ φ S s d, ∃ u ∈ O, f - φ * u ∈ Desingularization.LogRegularModels.nonUnits ξ) ∧
    (∃ n, (φ : K) ^ n ∈ chartPreimageIdeal O ρ φ S s d) ∧
    (∀ f ∈ O, f ∈ Desingularization.LogRegularModels.nonUnits ξ → f ∈ chartPreimageIdeal O ρ φ S s d) := by
  set N := Desingularization.LogRegularModels.normalization (residueImage ρ O)
  set ICL := Desingularization.LogRegularModels.integralClosureIdeal N ((Submodule.span N S ^ d : Submodule N K') : Set K')
  have hρφ : ρ φ ≠ 0 := map_ne_zero_of_isUnitIn hρ hφ
  have hρφs : ρ φ ^ s ≠ 0 := pow_ne_zero _ hρφ
  have hφbar : ρ φ ∈ residueImage ρ O := mem_residueImage.2 ⟨φ, hφO, rfl⟩
  have hpowN : ((Submodule.span N S ^ d : Submodule N K') : Set K') ⊆ N := fun z hz =>
    mem_of_mem_one (pow_le_one_of_le_one (Submodule.span_le.2 fun f hf => mem_one_of_mem (hSN hf)) d hz)
  have hICL : ICL ⊆ N := fun z hz => (hI.sub hNn hpowN hz).1
  have hcond : ∀ m ≥ t0, ∀ h ∈ N, ρ φ ^ m * h ∈ residueImage ρ O := by
    intro m hm h hh
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hφbar _) (ht0 h hh)
  have hmem : ∀ {f : K} (hf : f ∈ ξ), f ∈ O → ρ ⟨f, hf⟩ / ρ φ ^ s ∈ ICL → f ∈ chartPreimageIdeal O ρ φ S s d :=
    fun hf hfO h => ⟨hfO, fun _ => h⟩
  have h0ICL : (0 : K') ∈ ICL := hI.span.2.2.1 (Submodule.zero_mem _)
  refine ⟨fun f hf => hf.1, fun f hf h => hf.2 h, fun h hh => ?_, fun f hf => ?_, ?_,
    fun f hfO hfN => ?_⟩
  · have h1 := hcond s (by omega) h (hICL hh)
    refine ⟨h1, ?_⟩
    obtain ⟨w, hwO, hw⟩ := mem_residueImage.1 h1
    refine ⟨w, hmem w.2 hwO ?_, w.2, hw⟩
    rw [hw, mul_div_cancel_left₀ _ hρφs]; exact hh
  · have hf' := hf.2 (hOξ hf.1)
    have h1 := hcond (s - 1) (by omega) _ (hICL hf')
    obtain ⟨w, hwO, hw⟩ := mem_residueImage.1 h1
    refine ⟨w, hwO, ?_⟩
    have := sub_mem_nonUnits_of_map_eq hρ (a := ⟨f, hOξ hf.1⟩) (b := φ * w) (by
      rw [map_mul, hw, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s),
        mul_div_cancel₀ _ hρφs])
    simpa using this
  · obtain ⟨_, m, hm⟩ := hφS
    refine ⟨s + m * d, hmem (ξ.pow_mem φ.2 _) (O.pow_mem hφO _) ?_⟩
    have e1 : ρ ⟨(φ : K) ^ (s + m * d), ξ.pow_mem φ.2 _⟩ = ρ φ ^ (s + m * d) := by
      rw [← map_pow]; rfl
    rw [e1, pow_add, mul_div_cancel_left₀ _ hρφs, pow_mul]
    exact hI.span.2.2.1 (Submodule.subset_span (Submodule.pow_mem_pow _ hm d))
  · refine hmem (hOξ hfO) hfO ?_
    rw [map_eq_zero_of_not_isUnitIn hρ (b := ⟨f, hOξ hfO⟩) hfN.2, zero_div]; exact h0ICL
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
