import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MonomialExponentCounting
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialReduction
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.UnitDenominatorFractionField
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def adjoinSubfield (K₀ : Subfield Ω) {e : ℕ} (s : Fin e → Ω) : Subfield Ω := K₀ ⊔ Subfield.closure (Set.range s)

def adjoinClosure (K₀ : Subfield Ω) {e : ℕ} (s : Fin e → Ω) : Subfield Ω := (adjoinSubfield K₀ s).topologicalClosure

variable {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem adjoinSubfield_le_adjoinClosure : adjoinSubfield K₀ s ≤ adjoinClosure K₀ s := fun x hx => subset_closure hx

theorem le_adjoinClosure : K₀ ≤ adjoinClosure K₀ s := fun x hx => adjoinSubfield_le_adjoinClosure (le_sup_left (a := K₀) hx)

theorem apply_mem_adjoinClosure (i : Fin e) : s i ∈ adjoinClosure K₀ s :=
  adjoinSubfield_le_adjoinClosure (le_sup_right (a := K₀) (Subfield.subset_closure ⟨i, rfl⟩))

theorem isClosed_adjoinClosure : IsClosed (adjoinClosure K₀ s : Set Ω) := isClosed_closure

theorem exists_one_lt_norm_mem_adjoinClosure (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r) : ∃ x ∈ adjoinClosure K₀ s, 1 < ‖x‖ := by
  obtain ⟨x, hx, h2⟩ := honto 2 (by norm_num)
  exact ⟨x, le_adjoinClosure hx, by rw [h2]; norm_num⟩

theorem exists_mem_adjoinSubfield_norm_sub_lt {x : Ω} (hx : x ∈ adjoinClosure K₀ s) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ adjoinSubfield K₀ s, ‖x - y‖ < ε := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx ε hε
  exact ⟨y, hy, by rwa [← dist_eq_norm]⟩

variable (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG in
theorem norm_coeff_le_norm_aeval (a : MvPolynomial (Fin e) K₀) (I : Fin e →₀ ℕ) :
    ‖((a.coeff I : K₀) : Ω)‖ ≤ ‖MvPolynomial.aeval s a‖ := Desingularization.SemistableReduction.AlgClosedValuedFields.PowerSpanApproximation.norm_coeff_le_norm_aeval hG a I

include hG hs1 in
theorem exists_eq_div_of_mem_adjoinSubfield {x : Ω} (hx : x ∈ adjoinSubfield K₀ s) : ∃ a h : MvPolynomial (Fin e) K₀,
    ‖MvPolynomial.aeval s h‖ = 1 ∧ x = MvPolynomial.aeval s a / MvPolynomial.aeval s h :=
  PowerSpanApproximation.sup_closure_le_unitDenominatorFractionField hG hs1 hx

include hG hs1 in
theorem exists_residue_mul_eq_of_mem_adjoinClosure {c : Ω} (hc : c ∈ adjoinClosure K₀ s) (hc1 : ‖c‖ ≤ 1) : ∃ a h : MvPolynomial (Fin e) K₀,
    HasCoeffsNormLeOne K₀ a ∧ HasCoeffsNormLeOne K₀ h ∧ ‖MvPolynomial.aeval s h‖ = 1 ∧
      residue c * residue (MvPolynomial.aeval s h) = residue (MvPolynomial.aeval s a) := by
  obtain ⟨b, hb, hcb⟩ := exists_mem_adjoinSubfield_norm_sub_lt hc one_pos
  obtain ⟨a, h, hh, rfl⟩ := exists_eq_div_of_mem_adjoinSubfield hG hs1 hb
  have hh0 : MvPolynomial.aeval s h ≠ 0 := PowerSpanApproximation.ne_zero_of_norm_eq_one hh
  have hb1 : ‖MvPolynomial.aeval s a / MvPolynomial.aeval s h‖ ≤ 1 := by
    have : MvPolynomial.aeval s a / MvPolynomial.aeval s h =
        c - (c - MvPolynomial.aeval s a / MvPolynomial.aeval s h) := by ring
    rw [this]; exact (norm_sub_le_max _ _).trans (max_le hc1 hcb.le)
  have ha1 : ‖MvPolynomial.aeval s a‖ ≤ 1 := by
    rw [norm_div, hh, div_one] at hb1; exact hb1
  refine ⟨a, h, fun I => (norm_coeff_le_norm_aeval hG a I).trans ha1, fun I => (norm_coeff_le_norm_aeval hG h I).trans hh.le, hh, ?_⟩
  rw [(residue_eq_residue_iff hc1 hb1).2 hcb, ← residue_mul hb1 hh.le, div_mul_cancel₀ _ hh0]

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
