import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.PointwiseModelSystem
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies
open Set

theorem cubeVariables_subset_succ (i : ℕ) : cubeVariables i ⊆ cubeVariables (i+1) := Finset.subset_insert _ _
theorem inl_mem_cubeVariables_succ (i : ℕ) : (Sum.inl i : VariableIndex) ∈ cubeVariables (i+1) := Finset.mem_insert_self _ _
theorem mem_cubeVariables {i : ℕ} {v : VariableIndex} : v ∈ cubeVariables i ↔ ∃ l < i, v = Sum.inl l := by
  induction i with
  | zero => simp [cubeVariables]
  | succ i ih =>
    simp only [cubeVariables, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨l, hl, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨l, by omega, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | rfl
      · exact Or.inr ⟨l, h, rfl⟩
      · exact Or.inl rfl
theorem inl_mem_cubeVariables {i l : ℕ} : (Sum.inl l : VariableIndex) ∈ cubeVariables i ↔ l < i := by
  simp [mem_cubeVariables]
theorem inl_not_mem_cubeVariables_self (i : ℕ) : (Sum.inl i : VariableIndex) ∉ cubeVariables i := by simp [inl_mem_cubeVariables]

namespace PointwiseModelSystem
variable (G : PointwiseModelSystem)

def coordinateIdeals : ∀ i, Fin i → G.LogFunctionIndex (cubeVariables i)
  | 0 => fun l => l.elim0
  | i+1 => Fin.lastCases (G.mu (Sum.inl i) (inl_mem_cubeVariables_succ i)) (fun l => G.pull (cubeVariables_subset_succ i) (coordinateIdeals i l))

theorem logNorm_coordinateIdeals : ∀ i (l : Fin i) (w : G.L (cubeVariables i)),
    G.lg (G.coordinateIdeals i l) w = G.lg (G.mu (Sum.inl l.1) (inl_mem_cubeVariables.2 l.2)) w
  | 0, l, _ => l.elim0
  | i+1, l, w => by
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp [coordinateIdeals]
    · simp only [coordinateIdeals, Fin.lastCases_castSucc, G.lg_pull, logNorm_coordinateIdeals i l]
      exact (G.lg_mu (cubeVariables_subset_succ i) _ _ w).symm

variable {G}
theorem seeingLocus_subset_of_logNorm_eq {S : Finset VariableIndex} (s : G.Mod S) {J J' : G.LogFunctionIndex S} (h : ∀ w, G.lg J w = G.lg J' w) :
    G.PS s J ⊆ G.PS s J' := fun w hw =>
  G.ps_loc s _ _ J J' w (G.ps_sub s J hw) (G.ps_sub s J hw) (fun w' _ => h w') hw

variable (G)
def toGerm : ValuationSpaceTower where
  L i := G.L (cubeVariables i)
  top i := G.top _
  cpt i := G.cpt _
  t2 i := G.t2 _
  pr i := G.pr (cubeVariables_subset_succ i)
  pr_cont i := G.pr_cont _
  LogFunctionIndex i := G.LogFunctionIndex (cubeVariables i)
  lg := G.lg
  lg_cont := G.lg_cont
  lg_nonpos := G.lg_nonpos
  one i := G.one _
  pi i := G.pi _
  mul := G.mul
  sup := G.sup
  pow := G.pow
  mu i := G.mu (Sum.inl i) (inl_mem_cubeVariables_succ i)
  pull {i} := G.pull (cubeVariables_subset_succ i)
  lg_one i := G.lg_one _
  lg_pi i := G.lg_pi _
  lg_mul := G.lg_mul
  lg_sup := G.lg_sup
  lg_pow := G.lg_pow
  lg_pull := G.lg_pull _
  Str i := G.Mod (cubeVariables i)
  str_ne i := G.mod_ne _
  idl := G.idl
  See s J := interior (G.PS s J)
  see_open _ _ := isOpen_interior
  see_sub s J := interior_mono (G.ps_sub s J)
  see_idl s := interior_mono (G.ps_idl s)
  see_pi s := interior_mono (G.ps_pi s)
  see_mu s := interior_mono (G.ps_mu s _ _)
  crd := G.coordinateIdeals
  crd_last i := by simp [coordinateIdeals]
  crd_cast i l := by simp [coordinateIdeals]
  see_crd {i} s l := interior_mono ((G.ps_mu s _ (inl_mem_cubeVariables.2 l.2)).trans
    (seeingLocus_subset_of_logNorm_eq s fun w => (G.logNorm_coordinateIdeals i l w).symm))
  see_trans t s J := by rw [← interior_inter]; exact interior_mono (G.ps_trans t s J)
  see_mul s a b := by rw [G.ps_mul, interior_inter]
  see_sup s a b := by rw [← interior_inter]; exact interior_mono (G.ps_sup s a b)
  see_pow s a q := by rw [G.ps_pow]
  see_loc {i} s a b J J' x y w ha hb hx hy h hJ := by
    have hc : Continuous fun w' => G.lg a w' - G.lg b w' := (G.lg_cont a).sub (G.lg_cont b)
    have ho : IsOpen ((interior (G.PS s a) ∩ interior (G.PS s b) ∩ interior (G.PS s J)) ∩
        (fun w' => G.lg a w' - G.lg b w') ⁻¹' Ioo x y) :=
      ((isOpen_interior.inter isOpen_interior).inter isOpen_interior).inter (isOpen_Ioo.preimage hc)
    refine mem_interior.2 ⟨_, ?_, ho, ⟨⟨⟨ha, hb⟩, hJ⟩, hx, hy⟩⟩
    rintro u ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact G.ps_loc s a b J J' u (interior_subset h1) (interior_subset h2)
      (fun w' e => h w' (by rw [e]; exact h4) (by rw [e]; exact h5)) (interior_subset h3)
  up {i} := G.up (cubeVariables_subset_succ i)
  idl_up s := G.idl_up _ s
  see_up {i} s J := (preimage_interior_subset_interior_preimage (G.pr_cont (cubeVariables_subset_succ i))).trans
    (interior_mono (G.ps_up _ s J))
  Princ := G.Princ
  Ext := G.Ext

theorem toGerm_seeingLocus {i} (s : G.toGerm.Str i) (J : G.toGerm.LogFunctionIndex i) :
    G.toGerm.See s J = interior (G.PS (S := cubeVariables i) s J) := rfl
theorem toGerm_equivalenceLocus {i} (s t : G.toGerm.Str i) :
    ValuationSpaceTower.equivalenceLocus s t = interior (equivalenceLocus (G := G) (S := cubeVariables i) s t) := by
  unfold equivalenceLocus; rw [interior_inter]; rfl
theorem toGerm_logAbs {i} (J : G.toGerm.LogFunctionIndex i) (w : G.toGerm.L i) :
    G.toGerm.lg J w = G.lg (S := cubeVariables i) J w := rfl
end PointwiseModelSystem
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies
