import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MulSumPowIdealQuotients
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def adjoinDivSpan (O : Subalgebra k K) (Jset : Set K) (j : K) : Subalgebra k K :=
  Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (Submodule.span O Jset : Set K))

def adjoinWeightedQuotients (O ξ : Subalgebra k K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (j : K) (e : ℕ) : Subalgebra k K :=
  Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (Submodule.span O Jset : Set K) ∪
    Set.range (fun i => x i / j ^ (e + 2 * e)) ∪ (fun f => f / j ^ (2 * e)) '' (spanInterNonunits O ξ : Set K))

section
variable {O ξ : Subalgebra k K} {Jset : Set K} {r : ℕ} {x : Fin r → K} {j : K} {e : ℕ}

theorem le_adjoinDivSpan : O ≤ adjoinDivSpan O Jset j := fun _ hz => Algebra.subset_adjoin (Or.inl hz)

theorem adjoinDivSpan_le_adjoinWeightedQuotients : adjoinDivSpan O Jset j ≤ adjoinWeightedQuotients O ξ Jset x j e :=
  Algebra.adjoin_mono (fun _ hz => Or.inl (Or.inl hz))

theorem le_adjoinWeightedQuotients : O ≤ adjoinWeightedQuotients O ξ Jset x j e := le_adjoinDivSpan.trans adjoinDivSpan_le_adjoinWeightedQuotients

theorem div_mem_of_mem_spanIn {O C : Subalgebra k K} (hOC : O ≤ C) {S : Set K} {t : K} (hS : ∀ z ∈ S, z / t ∈ C) :
    ∀ z ∈ spanIn O S, z / t ∈ C := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [zero_div]; exact C.zero_mem
  | add x y _ _ a b => rw [add_div]; exact C.add_mem a b
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact C.mul_mem (hOC r.2) hx

theorem div_pow_mem_adjoinDivSpan_of_mem_span_pow (n : ℕ) : ∀ z ∈ (Submodule.span O Jset ^ n : Submodule O K), z / j ^ n ∈ adjoinDivSpan O Jset j :=
  fun z hz => div_pow_mem_adjoin_of_mem_pow n z hz

theorem div_pow_mem_adjoinWeightedQuotients (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) (hj : j ∈ Jset) (hj0 : j ≠ 0) :
    ∀ h ∈ mulSumPowIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O,
      h / j ^ (e + 2 * e + 1) ∈ adjoinWeightedQuotients O ξ Jset x j e := by
  rw [mulSumPowIdeal_closureIdeal_eq]
  have hM : ∀ b ∈ weightedIdealSecondFactor O ξ Jset x e, b / j ^ (e + 2 * e) ∈ adjoinWeightedQuotients O ξ Jset x j e := by
    refine div_mem_of_mem_spanIn le_adjoinWeightedQuotients (fun z hz => ?_)
    rcases hz with ⟨i, rfl⟩ | hz
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · refine div_mem_of_mem_spanIn le_adjoinWeightedQuotients (fun z hz => ?_) z hz
      rcases hz with hz | hz
      · refine div_mem_of_mem_spanIn le_adjoinWeightedQuotients (fun z hz => ?_) z hz
        obtain ⟨a, ha, f, hf, rfl⟩ := hz
        have e1 : a * f / j ^ (e + 2 * e) = a / j ^ e * (f / j ^ (2 * e)) := by
          rw [pow_add, mul_div_mul_comm]
        rw [e1]
        refine Subalgebra.mul_mem _ (adjoinDivSpan_le_adjoinWeightedQuotients (div_pow_mem_adjoinDivSpan_of_mem_span_pow e a ha))
          (Algebra.subset_adjoin (Or.inr ⟨f, ?_, rfl⟩))
        exact (mem_spanInterNonunits_iff hξ hOξ).2 ⟨hf.1, hf.2 hOξ⟩
      · exact adjoinDivSpan_le_adjoinWeightedQuotients (div_pow_mem_adjoinDivSpan_of_mem_span_pow _ z hz)
  refine div_mem_of_mem_spanIn le_adjoinWeightedQuotients (fun z hz => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  have e1 : a * b / j ^ (e + 2 * e + 1) = a / j * (b / j ^ (e + 2 * e)) := by
    rw [pow_succ]; ring
  rw [e1]
  exact Subalgebra.mul_mem _
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨a, Submodule.subset_span ha, rfl⟩))))
    (hM b hb)

theorem adjoinWeightedQuotients_le_of_div_mem {R' : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hJ : ∀ f ∈ Jset, f / j ∈ R')
    (hx : ∀ i, x i / j ^ (e + 2 * e) ∈ R') (hI : ∀ f ∈ closureIdeal ξ O, f / j ^ (2 * e) ∈ R') :
    adjoinWeightedQuotients O ξ Jset x j e ≤ R' := by
  have hOξ := hOR.trans hRξ
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨f, hf, rfl⟩) | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
  · exact hOR hz
  · exact div_mem_of_mem_spanIn hOR hJ f hf
  · exact hx i
  · have h := (mem_spanInterNonunits_iff hξ hOξ).1 hf
    exact hI f ⟨h.1, fun _ => h.2⟩
end

theorem eq_of_mem_spec_normalizedBlowupChart (hB : SubalgebraSpecProperties k) {O B R' : Subalgebra k K} {Js : Set K} {g : K} (hBl : IsLocalSubalgebra B)
    (hDom : Dominates R' B) (hR' : R' ∈ spec (normalizedBlowupChart O Js g)) (hBn : IsNormal B) (hOB : O ≤ B)
    (hsub : ∀ h ∈ Js, h / g ∈ B) : R' = B := by
  have hR'l := (hB.spec_iff.1 hR').1
  have hA : Algebra.adjoin k ((O : Set K) ∪ (fun f => f / g) '' Js) ≤ B :=
    Algebra.adjoin_le (Set.union_subset (fun z hz => hOB hz)
      (by rintro _ ⟨h, hh, rfl⟩; exact hsub h hh))
  have hblc : normalizedBlowupChart O Js g ≤ B :=
    Algebra.adjoin_le (fun z hz => hBn z (isIntegral_mono hB hA hz))
  have hR'B : R' ∈ spec B := hB.mid hR' hblc hDom.1
  obtain ⟨R0, _, huniq⟩ := hB.centre hR'l hDom.1
  have h1 := huniq R' ⟨hR'B, le_refl _, subset_refl _⟩
  have h2 := huniq B ⟨hB.self hBl, hDom⟩
  rw [h1, h2]
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
