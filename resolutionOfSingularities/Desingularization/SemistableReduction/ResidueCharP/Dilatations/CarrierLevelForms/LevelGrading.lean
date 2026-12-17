import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelModelInvariance
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk]

section
variable {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)

def comapSubspace (M : Submodule g.Eb K) : Submodule L.E L.FormField where
  carrier := {x | L.incl x ∈ M}
  add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_add] at *; exact M.add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact M.zero_mem
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, L.compat] at *
    rw [← Algebra.smul_def]; exact M.smul_mem _ hx

theorem mem_comapInclusion_iff {M : Submodule g.Eb K} {x : L.FormField} : x ∈ comapSubspace L M ↔ L.incl x ∈ M := Iff.rfl

theorem inclusion_injective : Function.Injective L.incl := L.incl.injective

variable {j : ℕ}

def levelGrading (G : TorusGrading g.vE K j)
    (hfr : ∀ x : L.FormField, ∃ a ∈ ⨆ l, comapSubspace L (G.pc l), ∃ b ∈ ⨆ l, comapSubspace L (G.pc l), b ≠ 0 ∧ x = a / b) :
    TorusGrading L.valuation L.FormField j where
  pc l := comapSubspace L (G.pc l)
  one := by show L.incl 1 ∈ G.pc 0; rw [map_one]; exact G.one
  mul l l' x y hx hy := by show L.incl (x * y) ∈ G.pc (l + l'); rw [map_mul]; exact G.mul l l' _ _ hx hy
  inv l x hx := by show L.incl x⁻¹ ∈ G.pc (-l); rw [map_inv₀]; exact G.inv l _ hx
  indep := by
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have key : (⨆ l, ⨆ (_ : l ≠ i), comapSubspace L (G.pc l)) ≤ comapSubspace L (⨆ l, ⨆ (_ : l ≠ i), G.pc l) :=
      iSup₂_le fun l hl y hy => (le_iSup₂ (f := fun l (_ : l ≠ i) => G.pc l) l hl) hy
    have h0 : L.incl x = 0 := Submodule.disjoint_def.1 (G.indep i) _ hx (key hx')
    exact inclusion_injective L (by rw [h0, map_zero])
  frac := hfr
end

private theorem add_mem_gradedSums {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {A' : Subalgebra L.valuation.integer L.FormField} {f f' : L.FormField}
    (h : ∃ (s : Finset (Fin A.j → ℤ)) (c : (Fin A.j → ℤ) → L.FormField), (∀ l ∈ s, c l ∈ A' ∧ L.incl (c l) ∈ A.F.G.pc l) ∧ f = ∑ l ∈ s, c l)
    (h' : ∃ (s : Finset (Fin A.j → ℤ)) (c : (Fin A.j → ℤ) → L.FormField), (∀ l ∈ s, c l ∈ A' ∧ L.incl (c l) ∈ A.F.G.pc l) ∧ f' = ∑ l ∈ s, c l) :
    ∃ (s : Finset (Fin A.j → ℤ)) (c : (Fin A.j → ℤ) → L.FormField), (∀ l ∈ s, c l ∈ A' ∧ L.incl (c l) ∈ A.F.G.pc l) ∧ f + f' = ∑ l ∈ s, c l := by
  classical
  obtain ⟨s, c, hc, rfl⟩ := h
  obtain ⟨s', c', hc', rfl⟩ := h'
  refine ⟨s ∪ s', fun l => (if l ∈ s then c l else 0) + (if l ∈ s' then c' l else 0), fun l _ => ?_, ?_⟩
  · have h1 : (if l ∈ s then c l else 0) ∈ A' ∧ L.incl (if l ∈ s then c l else 0) ∈ A.F.G.pc l := by
      split_ifs with hl
      · exact hc l hl
      · exact ⟨A'.zero_mem, by rw [map_zero]; exact Submodule.zero_mem _⟩
    have h2 : (if l ∈ s' then c' l else 0) ∈ A' ∧ L.incl (if l ∈ s' then c' l else 0) ∈ A.F.G.pc l := by
      split_ifs with hl
      · exact hc' l hl
      · exact ⟨A'.zero_mem, by rw [map_zero]; exact Submodule.zero_mem _⟩
    exact ⟨A'.add_mem h1.1 h2.1, by rw [map_add]; exact Submodule.add_mem _ h1.2 h2.2⟩
  · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right]

theorem levelGrading_of_rankOneBase (g : RankOneBase kk) : LevelGradingExists g := by
  intro A L hL
  have hne : ∃ S, S ∈ L.formSpace A.variety := by
    obtain ⟨⟨s, -, ⟨affineChart, hA0⟩, -, hX⟩, -⟩ := hL.var
    refine ⟨localizationAt affineChart ⊥, ?_⟩
    rw [hX]
    exact Set.mem_biUnion hA0 ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have hsum : ∀ {A' : Subalgebra L.valuation.integer L.FormField}, IsGraded A L A' → ∀ a ∈ A', a ∈ ⨆ l, comapSubspace L (A.F.G.pc l) := by
    intro A' hgr a ha
    obtain ⟨s, c, hc, rfl⟩ := hgr a ha
    exact Submodule.sum_mem _ fun l hl => Submodule.mem_iSup_of_mem l ((mem_comapInclusion_iff L).2 (hc l hl).2)
  have hfr : ∀ x : L.FormField, ∃ a ∈ ⨆ l, comapSubspace L (A.F.G.pc l), ∃ b ∈ ⨆ l, comapSubspace L (A.F.G.pc l), b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨S, hS⟩ := hne
    obtain ⟨A', hch, hgr, -, -⟩ := hL.inv S hS
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hch.2.1 x
    exact ⟨a, hsum hgr a ha, b, hsum hgr b hb, hb0, rfl⟩
  refine ⟨levelGrading L A.F.G hfr, fun l x => Iff.rfl, fun A' => ⟨fun hgr f hf => ?_, fun hinv f hf => ?_⟩⟩
  · obtain ⟨s, c, hc, rfl⟩ := hgr f hf
    refine Submodule.sum_mem _ fun l hl => Submodule.mem_iSup_of_mem l ?_
    exact Submodule.mem_inf.2 ⟨(mem_comapInclusion_iff L).2 (hc l hl).2, (hc l hl).1⟩
  · have hf' := hinv hf
    refine Submodule.iSup_induction _ (motive := fun f => ∃ (s : Finset (Fin A.j → ℤ)) (c : (Fin A.j → ℤ) → L.FormField),
      (∀ l ∈ s, c l ∈ A' ∧ L.incl (c l) ∈ A.F.G.pc l) ∧ f = ∑ l ∈ s, c l) hf' ?_ ?_ ?_
    · intro l x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      exact ⟨{l}, fun _ => x, fun l' hl' => by rw [Finset.mem_singleton.1 hl']; exact ⟨hx2, hx1⟩, by simp⟩
    · exact ⟨∅, 0, fun l hl => absurd hl (Finset.notMem_empty l), by simp⟩
    · intro x y hx hy
      exact add_mem_gradedSums hx hy

end Desingularization.SemistableReduction.LevelIdeals
