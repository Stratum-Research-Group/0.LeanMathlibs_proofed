import Mathlib

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality

section
variable {G : Type*} [AddCommGroup G]

theorem exists_add_mem_of_closure_eq_top (M : AddSubmonoid G) (hM : AddSubgroup.closure (M : Set G) = ⊤) (g : G) :
    ∃ c ∈ M, c + g ∈ M := by
  have hg : g ∈ AddSubgroup.closure (M : Set G) := hM ▸ AddSubgroup.mem_top g
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨0, M.zero_mem, by simpa using hx⟩
  | zero => exact ⟨0, M.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c + d, M.add_mem hc hd, ?_⟩
    have := M.add_mem hcx hdy
    rwa [add_add_add_comm] at this
  | neg x _ hx =>
    obtain ⟨c, hc, hcx⟩ := hx
    exact ⟨c + x, hcx, by simpa using hc⟩

theorem exists_add_mem_finset (M : AddSubmonoid G) (hgen : ∀ g, ∃ c ∈ M, c + g ∈ M) (F : Finset G) :
    ∃ b ∈ M, ∀ f ∈ F, b + f ∈ M := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, M.zero_mem, by simp⟩
  | insert a F _ ih =>
    obtain ⟨b, hb, hbF⟩ := ih
    obtain ⟨c, hc, hca⟩ := hgen a
    refine ⟨b + c, M.add_mem hb hc, ?_⟩
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · have := M.add_mem hb hca
      rwa [← add_assoc] at this
    · have := M.add_mem (hbF f hf) hc
      rwa [add_right_comm] at this

theorem mem_of_forall_add_nsmul_mem (M : AddSubmonoid G) (hfg : M.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M) (b g : G) (h : ∀ j : ℕ, b + j • g ∈ M) :
    g ∈ M := by
  classical
  obtain ⟨s, hs, -⟩ := hfg.exists_minimal_closure_eq
  have hc : ∀ j : ℕ, ∃ f : G → ℕ, Function.support f ⊆ ↑s ∧ ∑ a ∈ s, f a • a = b + j • g :=
    fun j => AddSubmonoid.mem_closure_finset.1 (hs ▸ h j)
  choose f _ hf using hc
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (fun j : ℕ => fun a : s => f j a)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  apply hsat g (d + 1) (Nat.succ_pos d)
  have h1 : ∑ a ∈ s, f (i + d + 1) a • a =
      ∑ a ∈ s, (f (i + d + 1) a - f i a) • a + ∑ a ∈ s, f i a • a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← add_nsmul, Nat.sub_add_cancel (hle ⟨a, ha⟩)]
  rw [hf, hf] at h1
  have key : (d + 1) • g = ∑ a ∈ s, (f (i + d + 1) a - f i a) • a := by
    have e2 := congrArg (fun z => z - (b + i • g)) h1
    rw [add_sub_cancel_right] at e2
    rw [← e2, show i + d + 1 = i + (d + 1) by omega, add_nsmul g i (d + 1)]
    abel
  rw [key, ← hs]
  exact AddSubmonoid.sum_mem _ fun a ha =>
    AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ha) _

end

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality
