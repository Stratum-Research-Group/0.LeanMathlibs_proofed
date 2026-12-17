import Desingularization.SemistableReduction.SncBlowups.WeightedBlowupIdealGenerator
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def blowupChart (O : Subalgebra k K) (Jset : Set K) (j : K) : Subalgebra k K :=
  Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (Submodule.span O Jset : Set K))

def weightedBlowupChart (O ξ : Subalgebra k K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (j : K) (e : ℕ) : Subalgebra k K :=
  Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (Submodule.span O Jset : Set K) ∪
    Set.range (fun i => x i / j ^ (e + 2 * e)) ∪ (fun f => f / j ^ (2 * e)) '' (nonUnitSpan O ξ : Set K))

section
variable {O ξ : Subalgebra k K} {Jset : Set K} {r : ℕ} {x : Fin r → K} {j : K} {e : ℕ}

theorem le_blowupChart : O ≤ blowupChart O Jset j := fun z hz => Algebra.subset_adjoin (Or.inl hz)

theorem blowupChart_le_weightedBlowupChart : blowupChart O Jset j ≤ weightedBlowupChart O ξ Jset x j e :=
  Algebra.adjoin_mono (fun _ hz => Or.inl (Or.inl hz))

theorem le_weightedBlowupChart : O ≤ weightedBlowupChart O ξ Jset x j e := le_blowupChart.trans blowupChart_le_weightedBlowupChart

theorem div_mem_of_mem_spanIn {O C : Subalgebra k K} (hOC : O ≤ C) {S : Set K} {t : K} (hS : ∀ z ∈ S, z / t ∈ C) :
    ∀ z ∈ Desingularization.LogRegularModels.spanIn O S, z / t ∈ C := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [zero_div]; exact C.zero_mem
  | add x y _ _ a b => rw [add_div]; exact C.add_mem a b
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact C.mul_mem (hOC r.2) hx

theorem div_pow_mem_blowupChart (n : ℕ) : ∀ z ∈ (Submodule.span O Jset ^ n : Submodule O K), z / j ^ n ∈ blowupChart O Jset j :=
  fun z hz => div_pow_mem_adjoin_div n z hz

theorem div_pow_mem_weightedBlowupChart (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) (hj : j ∈ Jset) (hj0 : j ≠ 0) :
    ∀ h ∈ weightedBlowupIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O,
      h / j ^ (e + 2 * e + 1) ∈ weightedBlowupChart O ξ Jset x j e := by
  rw [weightedBlowupIdeal_eq_spanIn_mul_weightedBlowupSecondFactor]
  have hM : ∀ b ∈ weightedBlowupSecondFactor O ξ Jset x e, b / j ^ (e + 2 * e) ∈ weightedBlowupChart O ξ Jset x j e := by
    refine div_mem_of_mem_spanIn le_weightedBlowupChart (fun z hz => ?_)
    rcases hz with ⟨i, rfl⟩ | hz
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · refine div_mem_of_mem_spanIn le_weightedBlowupChart (fun z hz => ?_) z hz
      rcases hz with hz | hz
      · refine div_mem_of_mem_spanIn le_weightedBlowupChart (fun z hz => ?_) z hz
        obtain ⟨a, ha, f, hf, rfl⟩ := hz
        have e1 : a * f / j ^ (e + 2 * e) = a / j ^ e * (f / j ^ (2 * e)) := by
          rw [pow_add, mul_div_mul_comm]
        rw [e1]
        refine Subalgebra.mul_mem _ (blowupChart_le_weightedBlowupChart (div_pow_mem_blowupChart e a ha)) (Algebra.subset_adjoin (Or.inr ⟨f, ?_, rfl⟩))
        exact (mem_nonUnitSpan hξ hOξ).2 ⟨hf.1, hf.2 hOξ⟩
      · exact blowupChart_le_weightedBlowupChart (div_pow_mem_blowupChart _ z hz)
  refine div_mem_of_mem_spanIn le_weightedBlowupChart (fun z hz => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  have e1 : a * b / j ^ (e + 2 * e + 1) = a / j * (b / j ^ (e + 2 * e)) := by
    rw [pow_succ]; ring
  rw [e1]
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨a, Submodule.subset_span ha, rfl⟩))))
    (hM b hb)

theorem weightedBlowupChart_le {R' : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hJ : ∀ f ∈ Jset, f / j ∈ R')
    (hx : ∀ i, x i / j ^ (e + 2 * e) ∈ R') (hI : ∀ f ∈ closureIdeal ξ O, f / j ^ (2 * e) ∈ R') :
    weightedBlowupChart O ξ Jset x j e ≤ R' := by
  have hOξ := hOR.trans hRξ
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨f, hf, rfl⟩) | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
  · exact hOR hz
  · exact div_mem_of_mem_spanIn hOR hJ f hf
  · exact hx i
  · have := (mem_nonUnitSpan hξ hOξ).1 hf
    exact hI f ⟨this.1, fun _ => this.2⟩
end

theorem eq_of_dominates_of_isNormal (hB : SubalgebraSpectrumProperties k) {O B R' : Subalgebra k K} {Js : Set K} {g : K} (hBl : IsLocalSubalgebra B)
    (hDom : Desingularization.LogRegularModels.Dominates R' B) (hR' : R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart O Js g)) (hBn : IsNormal B) (hOB : O ≤ B)
    (hsub : ∀ h ∈ Js, h / g ∈ B) : R' = B := by
  have hR'l := (hB.spec_iff.1 hR').1
  have hA : Algebra.adjoin k ((O : Set K) ∪ (fun f => f / g) '' Js) ≤ B :=
    Algebra.adjoin_le (Set.union_subset (fun z hz => hOB hz) (by rintro _ ⟨h, hh, rfl⟩; exact hsub h hh))
  have hblc : normalizedBlowupChart O Js g ≤ B := by
    refine Algebra.adjoin_le (fun z hz => hBn z (isIntegral_of_le hB hA hz))
  have hR'B : R' ∈ Desingularization.LogRegularModels.spec B := hB.mid hR' hblc hDom.1
  obtain ⟨R0, _, huniq⟩ := hB.centre hR'l hDom.1
  have h1 := huniq R' ⟨hR'B, le_refl _, subset_refl _⟩
  have h2 := huniq B ⟨hB.self hBl, hDom⟩
  rw [h1, h2]
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
