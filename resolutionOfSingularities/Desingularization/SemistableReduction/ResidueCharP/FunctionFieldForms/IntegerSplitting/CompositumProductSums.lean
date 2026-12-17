import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.CompositumProducts
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FiniteUniformizedExtensionInField.exists_sum_eq_of_mem_addClosure_compositumProducts (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) {x : K} (hx : x ∈ AddSubmonoid.closure (L.compositumProducts L')) :
    ∃ (N : ℕ) (h : Fin N → L.FormField) (a : Fin N → g.Eb), (∀ k, a k ∈ L'.E) ∧
      x = ∑ k, algebraMap g.Eb K (a k) * L.incl (h k) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem w hw =>
    obtain ⟨a, ha, h, rfl⟩ := hw
    exact ⟨1, fun _ => h, fun _ => a, fun _ => ha, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, h1, a1, ha1, rfl⟩ := hx
    obtain ⟨N2, h2, a2, ha2, rfl⟩ := hy
    refine ⟨N1 + N2, Fin.append h1 h2, Fin.append a1 a2, fun k => ?_, ?_⟩
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [Fin.append_left]; exact ha1 k
      · rw [Fin.append_right]; exact ha2 k
    · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem FiniteUniformizedExtensionInField.exists_common_sum_of_forall_mem_addClosure_compositumProducts (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) : ∀ (n : ℕ) (x : Fin n → K),
    (∀ i, x i ∈ AddSubmonoid.closure (L.compositumProducts L')) →
    ∃ (N : ℕ) (h : Fin N → L.FormField) (a : Fin n → Fin N → g.Eb), (∀ i k, a i k ∈ L'.E) ∧
      ∀ i, x i = ∑ k, algebraMap g.Eb K (a i k) * L.incl (h k) := by
  intro n
  induction n with
  | zero => intro x _; exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro x hx
    obtain ⟨N1, h1, a1, ha1, e1⟩ := L.exists_sum_eq_of_mem_addClosure_compositumProducts L' (hx 0)
    obtain ⟨N2, h2, a2, ha2, e2⟩ := ih (fun i => x i.succ) (fun i => hx i.succ)
    refine ⟨N1 + N2, Fin.append h1 h2,
      fun i => Fin.cases (Fin.append a1 0) (fun i' => Fin.append 0 (a2 i')) i, fun i k => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simp only [Fin.cases_zero, Fin.append_left]; exact ha1 k
        · simp only [Fin.cases_zero, Fin.append_right, Pi.zero_apply]; exact zero_mem _
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simp only [Fin.cases_succ, Fin.append_left, Pi.zero_apply]; exact zero_mem _
        · simp only [Fin.cases_succ, Fin.append_right]; exact ha2 i' k
    · refine Fin.cases ?_ (fun i' => ?_) i
      · rw [e1, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
      · rw [e2 i', Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
