import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma preservesCoeffs_spanIn (hK : CoeffPreservationProperties k) (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra k K} {S : Set K}
    (hR : PreservesCoeffs τ (R : Set K)) (hS : PreservesCoeffs τ S) : PreservesCoeffs τ (Desingularization.LogRegularModels.spanIn R S) :=
  fun f hf => hK.kspan τ hR (fun g hg d => Submodule.subset_span (hS g hg d)) f hf

lemma preservesCoeffs_union {τ : K → MvPowerSeries σ K} {I J : Set K} (hI : PreservesCoeffs τ I) (hJ : PreservesCoeffs τ J) :
    PreservesCoeffs τ (I ∪ J) := by
  rintro f (hf | hf) d
  · exact Or.inl (hI f hf d)
  · exact Or.inr (hJ f hf d)

lemma preservesCoeffs_iUnion {ι : Type*} {τ : K → MvPowerSeries σ K} {E : ι → Set K} (hE : ∀ i, PreservesCoeffs τ (E i)) :
    PreservesCoeffs τ (⋃ i, E i) := by
  intro f hf d
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
  exact Set.mem_iUnion.2 ⟨i, hE i f hi d⟩

lemma hasCoeffsIn_spanIn_mul_of_mem (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra k K} {I J : Set K}
    (hI : PreservesCoeffs τ I) (hJ : PreservesCoeffs τ J) (f : K) (hf : f ∈ {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) :
    HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) (τ f) := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  intro d
  rw [map_mul, coeff_mul]
  exact Submodule.sum_mem _ fun e _ => Submodule.subset_span ⟨_, hI a ha e.1, _, hJ b hb e.2, rfl⟩

lemma preservesCoeffs_spanIn_mul (hK : CoeffPreservationProperties k) (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra k K} {I J : Set K}
    (hR : PreservesCoeffs τ (R : Set K)) (hI : PreservesCoeffs τ I) (hJ : PreservesCoeffs τ J) :
    PreservesCoeffs τ (Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) :=
  fun f hf => hK.kspan τ hR (hasCoeffsIn_spanIn_mul_of_mem τ hI hJ) f hf

lemma coe_span_pow_succ_eq_spanIn_mul {R : Subalgebra k K} (I : Set K) (n : ℕ) :
    (((Submodule.span R I) ^ (n + 1) : Submodule R K) : Set K) =
      Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ (((Submodule.span R I) ^ n : Submodule R K) : Set K), ∃ b ∈ I, f = a * b} := by
  rw [pow_succ]
  unfold Desingularization.LogRegularModels.spanIn
  conv_lhs => rw [← Submodule.span_eq ((Submodule.span R I) ^ n), Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_mul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

lemma preservesCoeffs_one (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : PreservesCoeffs τ (R : Set K)) :
    PreservesCoeffs τ (((1 : Submodule R K)) : Set K) := by
  intro f hf d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf
  exact Submodule.mem_one.2 ⟨⟨_, hR _ y.2 d⟩, rfl⟩

lemma preservesCoeffs_span_pow (hK : CoeffPreservationProperties k) (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra k K} {I : Set K}
    (hR : PreservesCoeffs τ (R : Set K)) (hI : PreservesCoeffs τ I) (n : ℕ) :
    PreservesCoeffs τ (((Submodule.span R I) ^ n : Submodule R K) : Set K) := by
  induction n with
  | zero => rw [pow_zero]; exact preservesCoeffs_one τ hR
  | succ n ih => rw [coe_span_pow_succ_eq_spanIn_mul]; exact preservesCoeffs_spanIn_mul hK τ hR ih hI

end Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
