import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupEqNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem span_spanIn {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) (S : Set K) :
    Submodule.span R₂ (spanIn R₁ S) = Submodule.span R₂ S := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    change x ∈ Submodule.span R₁ S at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul t a _ ha =>
      have e : t • a = (⟨(t : K), h t.2⟩ : R₂) • a := rfl
      rw [e]
      exact Submodule.smul_mem _ _ ha
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem spanIn_subset_spanIn_of_le {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) {S : Set K} :
    spanIn R₁ S ⊆ spanIn R₂ S := by
  intro x hx
  have hmem : x ∈ Submodule.span R₂ (spanIn R₁ S) := Submodule.subset_span hx
  rwa [span_spanIn h] at hmem

theorem spanIn_subset_of_le {A B : Subalgebra k K} (h : A ≤ B) {S : Set K} (hS : S ⊆ B) :
    spanIn A S ⊆ B := by
  intro x hx
  change x ∈ Submodule.span A S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact B.zero_mem
  | add a b _ _ ha hb => exact B.add_mem ha hb
  | smul t a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact B.mul_mem (h t.2) ha

theorem div_mem_of_mem_spanIn {R R₃ : Subalgebra k K} (h : R ≤ R₃) {c : K} {S : Set K}
    (hS : ∀ s ∈ S, s / c ∈ R₃) :
    ∀ x ∈ spanIn R S, x / c ∈ R₃ := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero =>
    rw [zero_div]
    exact R₃.zero_mem
  | add a b _ _ ha hb =>
    rw [add_div]
    exact R₃.add_mem ha hb
  | smul t a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact R₃.mul_mem (h t.2) ha

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (hd : Dominates S R) {x : K} (hx : x ∈ R)
    (hU : IsUnitIn S x) : IsUnitIn R x := by
  by_contra hn
  exact (hd.2 ⟨hx, hn⟩).2 hU

theorem mem_of_pow_mem_of_integrallyClosed {R : Subalgebra k K} (hR : ∀ x, IsIntegral R x → x ∈ R) {y : K} {n : ℕ}
    (hn : 0 < n) (hy : y ^ n ∈ R) : y ∈ R :=
  hR y (IsIntegral.of_pow hn (isIntegral_algebraMap (R := R) (x := (⟨y ^ n, hy⟩ : R))))

theorem normalization_le {X R : Subalgebra k K} (h : X ≤ R) (hR : ∀ x, IsIntegral R x → x ∈ R) :
    normalization X ≤ R :=
  Algebra.adjoin_le fun x hx => hR x (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.isIntegral_of_le h hx)

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct
