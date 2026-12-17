import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma preserves_spanIn (hK : PreservationProperties k) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {S : Set K}
    (hR : Preserves τ (R : Set K)) (hS : Preserves τ S) : Preserves τ (spanIn R S) :=
  fun f hf => hK.kspan τ hR (fun g hg d => Submodule.subset_span (hS g hg d)) f hf

lemma preserves_union {τ : K → MvPowerSeries σ K} {I J : Set K} (hI : Preserves τ I) (hJ : Preserves τ J) :
    Preserves τ (I ∪ J) := by
  rintro f (hf | hf) d
  · exact Or.inl (hI f hf d)
  · exact Or.inr (hJ f hf d)

lemma preserves_iUnion {ι : Type*} {τ : K → MvPowerSeries σ K} {E : ι → Set K} (hE : ∀ i, Preserves τ (E i)) :
    Preserves τ (⋃ i, E i) := by
  intro f hf d
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
  exact Set.mem_iUnion.2 ⟨i, hE i f hi d⟩

lemma hasCoeffsIn_spanIn_mul_of_mem (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {I J : Set K}
    (hI : Preserves τ I) (hJ : Preserves τ J) (f : K) (hf : f ∈ {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) :
    HasCoeffsIn (spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) (τ f) := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  intro d
  rw [map_mul, coeff_mul]
  exact Submodule.sum_mem _ fun e _ => Submodule.subset_span ⟨_, hI a ha e.1, _, hJ b hb e.2, rfl⟩

lemma preserves_spanIn_mul (hK : PreservationProperties k) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {I J : Set K}
    (hR : Preserves τ (R : Set K)) (hI : Preserves τ I) (hJ : Preserves τ J) :
    Preserves τ (spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) :=
  fun f hf => hK.kspan τ hR (hasCoeffsIn_spanIn_mul_of_mem τ hI hJ) f hf

lemma span_pow_succ_eq_spanIn_mul {R : Subalgebra k K} (I : Set K) (n : ℕ) :
    (((Submodule.span R I) ^ (n + 1) : Submodule R K) : Set K) =
      spanIn R {f | ∃ a ∈ (((Submodule.span R I) ^ n : Submodule R K) : Set K), ∃ b ∈ I, f = a * b} := by
  rw [pow_succ]
  unfold spanIn
  conv_lhs => rw [← Submodule.span_eq ((Submodule.span R I) ^ n), Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_mul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma preserves_one (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : Preserves τ (R : Set K)) :
    Preserves τ (((1 : Submodule R K)) : Set K) := by
  intro f hf d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf
  exact Submodule.mem_one.2 ⟨⟨_, hR _ y.2 d⟩, rfl⟩

lemma preserves_span_pow (hK : PreservationProperties k) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {I : Set K}
    (hR : Preserves τ (R : Set K)) (hI : Preserves τ I) (n : ℕ) :
    Preserves τ (((Submodule.span R I) ^ n : Submodule R K) : Set K) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact preserves_one τ hR
  | succ n ih =>
    rw [span_pow_succ_eq_spanIn_mul]
    exact preserves_spanIn_mul hK τ hR ih hI

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties
