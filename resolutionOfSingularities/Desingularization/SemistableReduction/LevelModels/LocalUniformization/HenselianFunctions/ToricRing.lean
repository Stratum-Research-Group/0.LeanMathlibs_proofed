import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra
namespace ToricSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have e : b = a + (b - a) := by ring
  have h' : ‖b - a‖ < ‖a‖ := by rw [norm_sub_rev]; exact h
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h').symm]
  exact max_eq_left h'.le

theorem norm_lt_of_norm_sub_lt {a b : Ω} {c : ℝ} (ha : ‖a‖ < c) (h : ‖a - b‖ < c) : ‖b‖ < c := by
  have e : b = a + -(a - b) := by ring
  rw [e]
  exact norm_add_lt_of_norm_lt ha (by rw [norm_neg]; exact h)

variable {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}

theorem norm_coe_le_one (r : C.R) : ‖(r : Ω)‖ ≤ 1 := normValuation_le_one_iff.1 (C.valuation_le_one r.2)

theorem norm_apply_eq_one_of_norm_eq_one (hπ : IsCentredPoint C.R C.x π) (r : C.R) (h : ‖(r : Ω)‖ = 1) : ‖π r‖ = 1 := by
  have hi : (r : Ω)⁻¹ ∈ C.R := by
    have := inv_mem_centerSubalgebra (w := normValuation Ω) (B := C.R) (by rw [C.centerSubalgebra_ring]; exact r.2) (normValuation_eq_one_iff.2 h)
    rwa [C.centerSubalgebra_ring] at this
  have hr0 : (r : Ω) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  have hm : r * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [hr0])
  have h1 := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h1
  have a1 := (hπ.1 r).1
  have a2 := (hπ.1 ⟨_, hi⟩).1
  by_contra hne
  have hlt : ‖π r‖ < 1 := lt_of_le_of_ne a1 hne
  have : ‖π r‖ * ‖π ⟨_, hi⟩‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) a2) hlt
  rw [h1] at this
  exact lt_irrefl _ this

variable (π) in
def IsInToricRing (s : Ω) : Prop := IsFractionNonvanishingAt π s ∧ ‖s‖ ≤ 1 ∧ ‖evalFraction π s‖ ≤ 1 ∧ ∃ r : C.R, ‖s - r‖ < 1 ∧ ‖evalFraction π s - π r‖ < 1

theorem isInToricRing_coe (hπ : IsCentredPoint C.R C.x π) (r : C.R) : IsInToricRing π r :=
  ⟨isFractionNonvanishingAt_coe r, norm_coe_le_one r, by rw [evalFraction_coe]; exact (hπ.1 r).1, r, by simp, by rw [evalFraction_coe]; simp⟩

theorem isInToricRing_add {s t : Ω} (hs : IsInToricRing π s) (ht : IsInToricRing π t) : IsInToricRing π (s + t) := by
  obtain ⟨gs, ns, vs, r, hr, hvr⟩ := hs
  obtain ⟨gt, nt, vt, r', hr', hvr'⟩ := ht
  obtain ⟨g, hv⟩ := evalFraction_add gs gt
  refine ⟨g, norm_add_le_of_norm_le ns nt, by rw [hv]; exact norm_add_le_of_norm_le vs vt, r + r', ?_, ?_⟩
  · have : s + t - ((r + r' : C.R) : Ω) = (s - r) + (t - r') := by push_cast; ring
    rw [this]
    exact norm_add_lt_of_norm_lt hr hr'
  · have : evalFraction π (s + t) - π (r + r') = (evalFraction π s - π r) + (evalFraction π t - π r') := by
      rw [hv, map_add]; ring
    rw [this]
    exact norm_add_lt_of_norm_lt hvr hvr'

theorem isInToricRing_mul (hπ : IsCentredPoint C.R C.x π) {s t : Ω} (hs : IsInToricRing π s) (ht : IsInToricRing π t) : IsInToricRing π (s * t) := by
  obtain ⟨gs, ns, vs, r, hr, hvr⟩ := hs
  obtain ⟨gt, nt, vt, r', hr', hvr'⟩ := ht
  obtain ⟨g, hv⟩ := evalFraction_mul gs gt
  refine ⟨g, by rw [norm_mul]; exact mul_le_one₀ ns (norm_nonneg _) nt,
    by rw [hv, norm_mul]; exact mul_le_one₀ vs (norm_nonneg _) vt, r * r', ?_, ?_⟩
  · have : s * t - ((r * r' : C.R) : Ω) = s * (t - r') + (r' : Ω) * (s - r) := by push_cast; ring
    rw [this]
    refine norm_add_lt_of_norm_lt ?_ ?_
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ns) hr'
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_le_one r')) hr
  · have : evalFraction π (s * t) - π (r * r') = evalFraction π s * (evalFraction π t - π r') + π r' * (evalFraction π s - π r) := by
      rw [hv, map_mul]; ring
    rw [this]
    refine norm_add_lt_of_norm_lt ?_ ?_
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) vs) hvr'
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hπ.1 r').1) hvr

variable (π) in
def toricSubalgebra (hπ : IsCentredPoint C.R C.x π) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω where
  carrier := {s | IsInToricRing π s}
  mul_mem' := fun hs ht => isInToricRing_mul hπ hs ht
  add_mem' := fun hs ht => isInToricRing_add hs ht
  algebraMap_mem' := fun c => isInToricRing_coe hπ (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R c)

end ToricSubalgebra
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
