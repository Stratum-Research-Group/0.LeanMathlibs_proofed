import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MonomialCounting
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PolynomialReduction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CommonDenominator
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace StabilizerClosure

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def baseExtension (K₀ : Subfield Ω) {e : ℕ} (s : Fin e → Ω) : Subfield Ω := K₀ ⊔ Subfield.closure (Set.range s)

def compositeField (K₀ : Subfield Ω) {e : ℕ} (s : Fin e → Ω) : Subfield Ω := (baseExtension K₀ s).topologicalClosure

variable {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem baseField_le_topologicalClosure : baseExtension K₀ s ≤ compositeField K₀ s := fun _ hx => subset_closure hx

theorem groundField_le_topologicalClosure : K₀ ≤ compositeField K₀ s := fun _ hx => baseField_le_topologicalClosure (le_sup_left (a := K₀) hx)

theorem generator_mem_topologicalClosure (i : Fin e) : s i ∈ compositeField K₀ s :=
  baseField_le_topologicalClosure (le_sup_right (a := K₀) (Subfield.subset_closure ⟨i, rfl⟩))

theorem isClosed_topologicalClosure : IsClosed (compositeField K₀ s : Set Ω) := isClosed_closure

theorem topologicalClosure_nontrivial (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r) : ∃ x ∈ compositeField K₀ s, 1 < ‖x‖ := by
  obtain ⟨x, hx, h2⟩ := honto 2 (by norm_num)
  exact ⟨x, groundField_le_topologicalClosure hx, by rw [h2]; norm_num⟩

theorem exists_approx_mem_topologicalClosure {x : Ω} (hx : x ∈ compositeField K₀ s) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ baseExtension K₀ s, ‖x - y‖ < ε := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx ε hε
  exact ⟨y, hy, by rwa [← dist_eq_norm]⟩

variable (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG in
theorem gaussNorm_mul (a : MvPolynomial (Fin e) K₀) (I : Fin e →₀ ℕ) :
    ‖((a.coeff I : K₀) : Ω)‖ ≤ ‖MvPolynomial.aeval s a‖ := AdmissibleBasis.gaussNorm_le hG a I

include hG hs1 in
theorem exists_div_of_mem_baseField {x : Ω} (hx : x ∈ baseExtension K₀ s) : ∃ a h : MvPolynomial (Fin e) K₀,
    ‖MvPolynomial.aeval s h‖ = 1 ∧ x = MvPolynomial.aeval s a / MvPolynomial.aeval s h :=
  AdmissibleBasis.le_fractionField hG hs1 hx

include hG hs1 in
theorem residueField_topologicalClosure_eq {c : Ω} (hc : c ∈ compositeField K₀ s) (hc1 : ‖c‖ ≤ 1) : ∃ a h : MvPolynomial (Fin e) K₀,
    integralProjectiveLine K₀ a ∧ integralProjectiveLine K₀ h ∧ ‖MvPolynomial.aeval s h‖ = 1 ∧
      residue c * residue (MvPolynomial.aeval s h) = residue (MvPolynomial.aeval s a) := by
  obtain ⟨b, hb, hcb⟩ := exists_approx_mem_topologicalClosure hc one_pos
  obtain ⟨a, h, hh, rfl⟩ := exists_div_of_mem_baseField hG hs1 hb
  have hh0 : MvPolynomial.aeval s h ≠ 0 := AdmissibleBasis.ne_zero_of_norm_one hh
  have hb1 : ‖MvPolynomial.aeval s a / MvPolynomial.aeval s h‖ ≤ 1 := by
    have : MvPolynomial.aeval s a / MvPolynomial.aeval s h =
        c - (c - MvPolynomial.aeval s a / MvPolynomial.aeval s h) := by ring
    rw [this]; exact (norm_sub_le _ _).trans (max_le hc1 hcb.le)
  have ha1 : ‖MvPolynomial.aeval s a‖ ≤ 1 := by
    rw [norm_div, hh, div_one] at hb1; exact hb1
  refine ⟨a, h, fun I => (gaussNorm_mul hG a I).trans ha1, fun I => (gaussNorm_mul hG h I).trans hh.le, hh, ?_⟩
  rw [(residue_eq_iff hc1 hb1).2 hcb, ← residue_mul hb1 hh.le, div_mul_cancel₀ _ hh0]

end StabilizerClosure
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
