import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.UniformizerPowerValuation
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

theorem FiniteUniformizedExtension.exists_le_and_forall_mem_finset (hB : IsDiscreteAlgebraicBase g B) (L : FiniteUniformizedExtension g B) (s : Finset g.Eb) : ∃ L' : FiniteUniformizedExtension g B, L.E ≤ L'.E ∧ ∀ c ∈ s, c ∈ L'.E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, ha⟩ := L₁.exists_le_and_mem hB a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact h12 (h1 x hx)

theorem FiniteUniformizedExtension.exists_subfield_eq_of_le_of_eq_closure_finset (hB : IsDiscreteAlgebraicBase g B) (L' : FiniteUniformizedExtension g B) (E : Subfield g.Eb) (h0 : B ≤ E) (h1 : E ≤ L'.E)
    (hfin : ∃ s : Finset g.Eb, E = Subfield.closure ((B : Set g.Eb) ∪ (s : Set g.Eb))) :
    ∃ L : FiniteUniformizedExtension g B, L.E = E := by
  classical
  have hex : ∃ k : ℕ, ∃ x ∈ E, x ≠ 0 ∧ g.vE x < 1 ∧ g.vE x = g.vE L'.ϖ ^ k := by
    obtain ⟨k, hk⟩ := L'.exists_valuation_eq_uniformizer_pow g.π (h1 (h0 hB.1)) g.π_ne g.π_lt.le
    exact ⟨k, g.π, h0 hB.1, g.π_ne, g.π_lt, hk⟩
  obtain ⟨x₀, hx₀, hx₀0, hx₀1, hx₀k⟩ := Nat.find_spec hex
  refine ⟨⟨E, h0, hfin, h0 hB.1, x₀, hx₀, hx₀0, hx₀1, ?_⟩, rfl⟩
  intro x hx hx1
  by_cases hx0 : x = 0
  · exact ⟨0, E.zero_mem, by simp, by rw [hx0, mul_zero]⟩
  obtain ⟨k, hk⟩ := L'.exists_valuation_eq_uniformizer_pow x (h1 hx) hx0 hx1.le
  have hkk : Nat.find hex ≤ k := Nat.find_min' hex ⟨x, hx, hx0, hx1, hk⟩
  have hle : g.vE x ≤ g.vE x₀ := by
    rw [hk, hx₀k]
    exact pow_le_pow_of_le_one zero_le' L'.lt.le hkk
  refine ⟨x₀⁻¹ * x, mul_mem (inv_mem hx₀) hx, ?_, by rw [mul_inv_cancel_left₀ hx₀0]⟩
  rw [map_mul, map_inv₀]
  have hv0 : g.vE x₀ ≠ 0 := (Valuation.ne_zero_iff _).mpr hx₀0
  rw [inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hv0), mul_one]
  exact hle

theorem FiniteUniformizedExtension.exists_subfield_eq_closure_finset (hB : IsDiscreteAlgebraicBase g B) (s : Finset g.Eb) :
    ∃ L : FiniteUniformizedExtension g B, L.E = Subfield.closure ((B : Set g.Eb) ∪ (s : Set g.Eb)) := by
  obtain ⟨L', h0, hs⟩ := (FiniteUniformizedExtension.base hB).exists_le_and_forall_mem_finset hB s
  refine L'.exists_subfield_eq_of_le_of_eq_closure_finset hB _ ?_ ?_ ⟨s, rfl⟩
  · exact fun x hx => Subfield.subset_closure (Or.inl hx)
  · refine Subfield.closure_le.mpr ?_
    rintro x (hx | hx)
    · exact h0 hx
    · exact hs x hx

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
