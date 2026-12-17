import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.GoodDiscreteSubfield
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelFormExtension

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

def EventuallySpreadExists : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
    Nonempty (FunctionFieldForm g K) → EventuallyLarge fun L : FunctionFieldForm g K => Nonempty (FormModel L X)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_forall_of_fieldFormsDirected (hDir : FieldFormsDirected.{u}) {ι : Type*} (L_b : FunctionFieldForm g K) (P : ι → FunctionFieldForm g K → Prop) (hP : ∀ i L L', L ≤ L' → P i L → P i L') (T : Finset ι)
    (h : ∀ i ∈ T, ∃ L, L_b ≤ L ∧ P i L) : ∃ L, L_b ≤ L ∧ ∀ i ∈ T, P i L := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L_b, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a T _ ih =>
    obtain ⟨L, h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨L', h3, h4⟩ := h a (Finset.mem_insert_self a T)
    obtain ⟨L'', h5, h6⟩ := (hDir kk g K).1 L L'
    refine ⟨L'', le_trans h1 h5, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hP _ _ _ h6 h4
    · exact hP _ _ _ h5 (h2 i hi)

theorem exists_le_hasLogCoordOfLevel_of_local_cover (hDir : FieldFormsDirected.{u}) (L_b : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K)
    (hloc : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R')
    (hcov : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R → ∃ L', L_b ≤ L' ∧ ∃ f ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f ∧
      ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' f → HasLogCoordOfLevel L' R') :
    ∃ L, L_b ≤ L ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → HasLogCoordOfLevel L R' := by
  classical
  let P : A → FunctionFieldForm g K → Prop := fun f L => (f : K) = algebraMap g.Eb K g.π ∨
    ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (f : K) → HasLogCoordOfLevel L R'
  let Gs : Set A := {f | ∃ L, L_b ≤ L ∧ P f L}
  have htop : Ideal.span Gs = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔪 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := ⟨𝔪, hmax.isPrime, rfl⟩
    have hπ : (⟨algebraMap g.Eb K g.π, algebraMap_uniformizer_mem g A⟩ : A) ∈ 𝔪 :=
      hle (Ideal.subset_span ⟨L_b, le_rfl, Or.inl rfl⟩)
    have hv : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔪) := ⟨algebraMap_uniformizer_mem g _, not_isUnitIn_localizationAt_of_mem_base A 𝔪 hmax.isPrime _ hπ⟩
    obtain ⟨L', hL', f, hf, hfU, hall⟩ := hcov _ hR hv
    have hfm : (⟨f, hf⟩ : A) ∈ 𝔪 := hle (Ideal.subset_span ⟨L', hL', Or.inr hall⟩)
    exact not_isUnitIn_localizationAt_of_mem_base A 𝔪 hmax.isPrime _ hfm hfU
  have h1 : (1 : A) ∈ Submodule.span A Gs := by
    have : (1 : A) ∈ Ideal.span Gs := by rw [htop]; exact Submodule.mem_top
    exact this
  obtain ⟨T, hT, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
  obtain ⟨L, hL, hPL⟩ := exists_le_forall_of_fieldFormsDirected hDir L_b P (fun f L L' hLL' h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr fun R' hR' hv hU => good_discreteSubfield_mono hLL' (h R' hR' hv hU)) T (fun f hf => hT hf)
  refine ⟨L, hL, fun R' hR' hv => ?_⟩
  obtain ⟨M, hM⟩ := hloc R' hR'
  have hAR : A ≤ R' := subfield_le_of_spec hR'
  have hex : ∃ f ∈ T, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (f : K) := by
    by_contra hno
    push_neg at hno
    have key : ∀ x ∈ Submodule.span A (T : Set A), (x : K) ∈ M := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        have : (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := ⟨hAR x.2, hno x hx⟩
        rw [← hM] at this
        exact this
      | zero => exact M.zero_mem
      | add x y _ _ hx hy => exact M.add_mem hx hy
      | smul a x _ hx =>
        have := M.smul_mem (⟨(a : K), hAR a.2⟩ : R') hx
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
    have h2 : ((1 : A) : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := by
      rw [← hM]
      exact key 1 h1T
    exact h2.2 ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩
  obtain ⟨f, hfT, hfU⟩ := hex
  rcases hPL f hfT with h | h
  · rw [h] at hfU
    exact absurd hfU hv.2
  · exact h R' hR' hv hfU

theorem FunctionFieldForm.exists_le_of_subfield_eq (L : FunctionFieldForm g K) (L' : DiscreteSubfield g) (h : L.E = L'.E) : ∃ L'' : FunctionFieldForm g K, L''.toDiscreteSubfieldOver = L' ∧ L ≤ L'' := by
  obtain ⟨E, le, fin, pim, ϖ, mem, ne, lt, unif⟩ := L'
  change L.E = E at h
  subst h
  exact ⟨{ toDiscreteSubfieldOver := ⟨L.E, le, fin, pim, ϖ, mem, ne, lt, unif⟩, FormField := L.FormField, incl := L.incl, compat := L.compat, fg := L.fg, ld := L.ld, gen := L.gen }, rfl,
    show (L.E, L.incl.fieldRange) ≤ (L.E, L.incl.fieldRange) from le_rfl⟩

end

end Desingularization.SemistableReduction.LevelIdeals
