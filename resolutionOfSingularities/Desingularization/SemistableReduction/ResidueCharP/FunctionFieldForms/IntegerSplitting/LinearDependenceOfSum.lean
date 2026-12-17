import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LinearDependenceOfIndependent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FiniteUniformizedExtensionInField.exists_linearDependence_over_subfield_of_eq_sum (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) (hE : L.E ≤ L'.E) : ∀ (N : ℕ) (h : Fin N → L.FormField) {n : ℕ}
    (x : Fin n → K) (a : Fin n → Fin N → g.Eb) (_ha : ∀ i k, a i k ∈ L'.E)
    (_hx : ∀ i, x i = ∑ k, algebraMap g.Eb K (a i k) * L.incl (h k)) (c : Fin n → g.Eb) (_hc : ∃ i, c i ≠ 0)
    (_hs : ∑ i, algebraMap g.Eb K (c i) * x i = 0),
    ∃ e : Fin n → g.Eb, (∀ i, e i ∈ L'.E) ∧ (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap g.Eb K (e i) * x i = 0 := by
  intro N
  induction N with
  | zero =>
    intro h n x a ha hx c hc hs
    obtain ⟨i0, _⟩ := hc
    refine ⟨fun _ => 1, fun _ => one_mem _, ⟨i0, one_ne_zero⟩, ?_⟩
    simp [hx]
  | succ N ih =>
    intro h n x a ha hx c hc hs
    by_cases hli : LinearIndependent g.Eb (fun k => L.incl (h k))
    · simp only [hx] at hs ⊢
      exact L.exists_linearDependence_over_subfield_of_linearIndependent L' h hli a ha c hc hs
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨μ, hμ, k1, hk1⟩ := hli
      obtain ⟨μ', hμ'E, ⟨k0, hk0⟩, hμ'⟩ :=
        L.ld (N+1) h μ (by simpa only [Algebra.smul_def] using hμ) ⟨k1, hk1⟩
      let h' : Fin N → L.FormField := fun j => h (k0.succAbove j)
      let a' : Fin n → Fin N → g.Eb :=
        fun i j => a i (k0.succAbove j) - a i k0 * (μ' (k0.succAbove j) / μ' k0)
      refine ih h' x a' (fun i j => sub_mem (ha i _)
        (mul_mem (ha i k0) (div_mem (hE (hμ'E _)) (hE (hμ'E k0))))) ?_ c hc hs
      intro i
      rw [Fin.sum_univ_succAbove _ k0] at hμ'
      have hne : algebraMap g.Eb K (μ' k0) ≠ 0 := (map_ne_zero _).mpr hk0
      have hm : ∀ j, μ' k0 * (μ' j / μ' k0) = μ' j := fun j => by field_simp
      have hinc : L.incl (h k0) =
          -∑ j, algebraMap g.Eb K (μ' (k0.succAbove j) / μ' k0) * L.incl (h (k0.succAbove j)) := by
        apply mul_left_cancel₀ hne
        rw [mul_neg, Finset.mul_sum]
        simp only [← mul_assoc, ← map_mul, hm]
        exact eq_neg_of_add_eq_zero_left hμ'
      rw [hx i, Fin.sum_univ_succAbove _ k0, hinc, mul_neg, Finset.mul_sum, neg_add_eq_sub,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [a', h', map_sub, map_mul]
      ring

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
