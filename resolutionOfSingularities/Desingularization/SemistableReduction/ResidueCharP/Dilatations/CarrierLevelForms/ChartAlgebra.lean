import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.WeightedCenterGenerator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def adjoinQuotientsSpan (O : Subalgebra vk.integer K) (Jset : Set K) (j : K) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (Submodule.span O Jset : Set K))

def chartAlgebra (O ξ : Subalgebra vk.integer K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (j : K) (e : ℕ) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (Submodule.span O Jset : Set K) ∪
    Set.range (fun i => x i / j ^ (e + 2 * e)) ∪ (fun f => f / j ^ (2 * e)) '' (nonUnitIdeal O ξ : Set K))

section
variable {O ξ : Subalgebra vk.integer K} {Jset : Set K} {r : ℕ} {x : Fin r → K} {j : K} {e : ℕ}

theorem le_adjoinQuotientsSpan : O ≤ adjoinQuotientsSpan O Jset j := fun z hz => Algebra.subset_adjoin (Or.inl hz)

theorem adjoinQuotientsSpan_le_chartAlgebra : adjoinQuotientsSpan O Jset j ≤ chartAlgebra O ξ Jset x j e :=
  Algebra.adjoin_mono (fun _ hz => Or.inl (Or.inl hz))

theorem le_chartAlgebra : O ≤ chartAlgebra O ξ Jset x j e := le_adjoinQuotientsSpan.trans adjoinQuotientsSpan_le_chartAlgebra

theorem div_mem_of_mem_span {O C : Subalgebra vk.integer K} (hOC : O ≤ C) {S : Set K} {t : K} (hS : ∀ z ∈ S, z / t ∈ C) :
    ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S, z / t ∈ C := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [zero_div]; exact C.zero_mem
  | add x y _ _ a b => rw [add_div]; exact C.add_mem a b
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact C.mul_mem (hOC r.2) hx

theorem div_pow_mem_adjoinQuotientsSpan (n : ℕ) : ∀ z ∈ (Submodule.span O Jset ^ n : Submodule O K), z / j ^ n ∈ adjoinQuotientsSpan O Jset j :=
  fun z hz => div_pow_mem_adjoin_of_mem_pow n z hz

theorem div_pow_mem_chartAlgebra (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) (hj : j ∈ Jset) (hj0 : j ≠ 0) :
    ∀ h ∈ weightedCenterIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O,
      h / j ^ (e + 2 * e + 1) ∈ chartAlgebra O ξ Jset x j e := by
  rw [weightedCenterIdeal_eq_span_mul_coordinateFactorSet]
  have hjn : ∀ n : ℕ, j ^ n ≠ 0 := fun n => pow_ne_zero _ hj0
  have hM : ∀ b ∈ coordinateFactorSet O ξ Jset x e, b / j ^ (e + 2 * e) ∈ chartAlgebra O ξ Jset x j e := by
    refine div_mem_of_mem_span le_chartAlgebra (fun z hz => ?_)
    rcases hz with ⟨i, rfl⟩ | hz
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · refine div_mem_of_mem_span le_chartAlgebra (fun z hz => ?_) z hz
      rcases hz with hz | hz
      · refine div_mem_of_mem_span le_chartAlgebra (fun z hz => ?_) z hz
        obtain ⟨a, ha, f, hf, rfl⟩ := hz
        have e1 : a * f / j ^ (e + 2 * e) = a / j ^ e * (f / j ^ (2 * e)) := by
          rw [pow_add, mul_div_mul_comm]
        rw [e1]
        refine Subalgebra.mul_mem _ (adjoinQuotientsSpan_le_chartAlgebra (div_pow_mem_adjoinQuotientsSpan e a ha)) (Algebra.subset_adjoin (Or.inr ⟨f, ?_, rfl⟩))
        exact (mem_nonUnitIdeal_iff hξ hOξ).2 ⟨hf.1, hf.2 hOξ⟩
      · exact adjoinQuotientsSpan_le_chartAlgebra (div_pow_mem_adjoinQuotientsSpan _ z hz)
  refine div_mem_of_mem_span le_chartAlgebra (fun z hz => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  have e1 : a * b / j ^ (e + 2 * e + 1) = a / j * (b / j ^ (e + 2 * e)) := by
    rw [pow_succ]; ring
  rw [e1]
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨a, Submodule.subset_span ha, rfl⟩))))
    (hM b hb)

theorem chartAlgebra_le {R' : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hJ : ∀ f ∈ Jset, f / j ∈ R')
    (hx : ∀ i, x i / j ^ (e + 2 * e) ∈ R') (hI : ∀ f ∈ closureIdeal ξ O, f / j ^ (2 * e) ∈ R') :
    chartAlgebra O ξ Jset x j e ≤ R' := by
  have hOξ := hOR.trans hRξ
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨f, hf, rfl⟩) | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
  · exact hOR hz
  · exact div_mem_of_mem_span hOR hJ f hf
  · exact hx i
  · have := (mem_nonUnitIdeal_iff hξ hOξ).1 hf
    exact hI f ⟨this.1, fun _ => this.2⟩
end

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
