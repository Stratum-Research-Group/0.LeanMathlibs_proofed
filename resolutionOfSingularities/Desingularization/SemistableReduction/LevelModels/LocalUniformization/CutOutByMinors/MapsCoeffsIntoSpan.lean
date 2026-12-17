import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma mapsCoeffsInto_span (hK : CoeffPreservationProperties vk) (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra vk.integer K} {S : Set K}
    (hR : MapsCoeffsInto τ (R : Set K)) (hS : MapsCoeffsInto τ S) : MapsCoeffsInto τ (span R S) :=
  fun f hf => hK.kspan τ hR (fun g hg d => Submodule.subset_span (hS g hg d)) f hf

lemma mapsCoeffsInto_union {τ : K → MvPowerSeries σ K} {I J : Set K} (hI : MapsCoeffsInto τ I) (hJ : MapsCoeffsInto τ J) :
    MapsCoeffsInto τ (I ∪ J) := by
  rintro f (hf | hf) d
  · exact Or.inl (hI f hf d)
  · exact Or.inr (hJ f hf d)

lemma mapsCoeffsInto_iUnion {ι : Type*} {τ : K → MvPowerSeries σ K} {E : ι → Set K} (hE : ∀ i, MapsCoeffsInto τ (E i)) :
    MapsCoeffsInto τ (⋃ i, E i) := by
  intro f hf d
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
  exact Set.mem_iUnion.2 ⟨i, hE i f hi d⟩

lemma hasCoeffsIn_span_mul (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra vk.integer K} {I J : Set K}
    (hI : MapsCoeffsInto τ I) (hJ : MapsCoeffsInto τ J) (f : K) (hf : f ∈ {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) :
    HasCoeffsIn (span R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) (τ f) := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  intro d
  rw [map_mul, coeff_mul]
  exact Submodule.sum_mem _ fun e _ => Submodule.subset_span ⟨_, hI a ha e.1, _, hJ b hb e.2, rfl⟩

lemma mapsCoeffsInto_span_mul (hK : CoeffPreservationProperties vk) (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra vk.integer K} {I J : Set K}
    (hR : MapsCoeffsInto τ (R : Set K)) (hI : MapsCoeffsInto τ I) (hJ : MapsCoeffsInto τ J) :
    MapsCoeffsInto τ (span R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) :=
  fun f hf => hK.kspan τ hR (hasCoeffsIn_span_mul τ hI hJ) f hf

lemma span_pow_succ_eq {R : Subalgebra vk.integer K} (I : Set K) (n : ℕ) :
    (((Submodule.span R I) ^ (n + 1) : Submodule R K) : Set K) =
      span R {f | ∃ a ∈ (((Submodule.span R I) ^ n : Submodule R K) : Set K), ∃ b ∈ I, f = a * b} := by
  rw [pow_succ]
  unfold span
  conv_lhs => rw [← Submodule.span_eq ((Submodule.span R I) ^ n), Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_mul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

lemma mapsCoeffsInto_one (τ : K → MvPowerSeries σ K) {R : Subalgebra vk.integer K} (hR : MapsCoeffsInto τ (R : Set K)) :
    MapsCoeffsInto τ (((1 : Submodule R K)) : Set K) := by
  intro f hf d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf
  exact Submodule.mem_one.2 ⟨⟨_, hR _ y.2 d⟩, rfl⟩

lemma mapsCoeffsInto_span_pow (hK : CoeffPreservationProperties vk) (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra vk.integer K} {I : Set K}
    (hR : MapsCoeffsInto τ (R : Set K)) (hI : MapsCoeffsInto τ I) (n : ℕ) :
    MapsCoeffsInto τ (((Submodule.span R I) ^ n : Submodule R K) : Set K) := by
  induction n with
  | zero => rw [pow_zero]; exact mapsCoeffsInto_one τ hR
  | succ n ih => rw [span_pow_succ_eq]; exact mapsCoeffsInto_span_mul hK τ hR ih hI

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties
