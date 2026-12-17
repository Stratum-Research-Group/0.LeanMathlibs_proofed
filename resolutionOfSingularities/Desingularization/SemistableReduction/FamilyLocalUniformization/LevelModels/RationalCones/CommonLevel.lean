import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LogCoordinatesAtLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CommonLevelStrata
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EventualSpreadingOut
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_forall_of_upwardClosed {ι : Type*} (L_b : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (P : ι → Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K → Prop) (hP : ∀ i L L', L ≤ L' → P i L → P i L') (T : Finset ι)
    (h : ∀ i ∈ T, ∃ L, L_b ≤ L ∧ P i L) : ∃ L, L_b ≤ L ∧ ∀ i ∈ T, P i L := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L_b, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a T _ ih =>
    obtain ⟨L, h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨L', h3, h4⟩ := h a (Finset.mem_insert_self a T)
    obtain ⟨L'', h5, h6⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).1 L L'
    refine ⟨L'', le_trans h1 h5, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hP _ _ _ h6 h4
    · exact hP _ _ _ h5 (h2 i hi)

theorem exists_le_hasLogCoordinatesAtLevel_of_local (L_b : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K)
    (hloc : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R')
    (hcov : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ L', L_b ≤ L' ∧ ∃ f ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f ∧
      ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' f → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L' R') :
    ∃ L, L_b ≤ L ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R' := by
  classical
  let P : A → Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K → Prop := fun f L => (f : K) = algebraMap g.Eb K g.π ∨
    ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (f : K) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R'
  let Gs : Set A := {f | ∃ L, L_b ≤ L ∧ P f L}
  have htop : Ideal.span Gs = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔪 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := ⟨𝔪, hmax.isPrime, rfl⟩
    have hπ : (⟨algebraMap g.Eb K g.π, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem g A⟩ : A) ∈ 𝔪 := hle (Ideal.subset_span ⟨L_b, le_rfl, Or.inl rfl⟩)
    have hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔪) := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem g _, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.not_isUnitIn_integer_localizationAt_of_mem A 𝔪 hmax.isPrime _ hπ⟩
    obtain ⟨L', hL', f, hf, hfU, hall⟩ := hcov _ hR hv
    have hfm : (⟨f, hf⟩ : A) ∈ 𝔪 := hle (Ideal.subset_span ⟨L', hL', Or.inr hall⟩)
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.not_isUnitIn_integer_localizationAt_of_mem A 𝔪 hmax.isPrime _ hfm hfU
  have h1 : (1 : A) ∈ Submodule.span A Gs := by
    have : (1 : A) ∈ Ideal.span Gs := by rw [htop]; exact Submodule.mem_top
    exact this
  obtain ⟨T, hT, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
  obtain ⟨L, hL, hPL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_forall_of_upwardClosed L_b P (fun f L L' hLL' h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr fun R' hR' hv hU => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.hasLogCoordinatesAtLevel_mono hLL' (h R' hR' hv hU)) T (fun f hf => hT hf)
  refine ⟨L, hL, fun R' hR' hv => ?_⟩
  obtain ⟨M, hM⟩ := hloc R' hR'
  have hAR : A ≤ R' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec hR'
  have hex : ∃ f ∈ T, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (f : K) := by
    by_contra hno
    push_neg at hno
    have key : ∀ x ∈ Submodule.span A (T : Set A), (x : K) ∈ M := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        have : (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := ⟨hAR x.2, hno x hx⟩
        rw [← hM] at this; exact this
      | zero => exact M.zero_mem
      | add x y _ _ hx hy => exact M.add_mem hx hy
      | smul a x _ hx =>
        have := M.smul_mem (⟨(a : K), hAR a.2⟩ : R') hx
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
    have h2 : ((1 : A) : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := by rw [← hM]; exact key 1 h1T
    exact h2.2 ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩
  obtain ⟨f, hfT, hfU⟩ := hex
  rcases hPL f hfT with h | h
  · rw [h] at hfU; exact absurd hfU hv.2
  · exact h R' hR' hv hfU

theorem exists_le_spaceIsOfLevel_hasLogCoordinatesAtLevel (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K)
    (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (hG : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R) (L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) :
    ∃ L, L₁ ≤ L ∧ ∀ L', L ≤ L' → Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L' V ∧ ∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L' R := by
  classical
  obtain ⟨L_a, hLa⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallySpreadingOutExists kk g K V hV ⟨L₁⟩
  obtain ⟨L_b, h1, h2⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).1 L₁ L_a
  obtain ⟨s_b⟩ := hLa L_b h2
  obtain ⟨sA, hfin, hch, hVeq⟩ := s_b.cov
  have hsub : ∀ A ∈ sA, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V := fun A hA R hR => by
    rw [hVeq]; exact Set.mem_iUnion₂.2 ⟨A, hA, hR⟩
  have hone : ∀ A ∈ hfin.toFinset, ∃ L, L_b ≤ L ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R' := by
    intro A hA
    have hA' : A ∈ sA := hfin.mem_toFinset.1 hA
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_hasLogCoordinatesAtLevel_of_local L_b A (fun R' hR' => ?_) (fun R hR hv => ?_)
    · obtain ⟨C⟩ := hG R' (hsub A hA' hR')
      exact ⟨_, C.maxl.symm⟩
    · obtain ⟨L_R, hLR, hGL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_hasLogCoordinatesAtLevel L_b (hG R (hsub A hA' hR))
      obtain ⟨s⟩ := hLa L_R (le_trans h2 hLR)
      exact ⟨L_R, hLR, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isUnitIn_nbhd_hasLogCoordinatesAtLevel p L_R V s hF hG A (hch A hA').1 (hsub A hA') (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isChartDefinedOver_mono hLR (hch A hA').2) R hR hv hGL⟩
  obtain ⟨L, hL, hall⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_forall_of_upwardClosed L_b (fun (A : Subalgebra g.vE.integer K) L => ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R')
    (fun A L L' hLL' h R' hR' hv => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.hasLogCoordinatesAtLevel_mono hLL' (h R' hR' hv)) hfin.toFinset hone
  refine ⟨L, le_trans h1 hL, fun L' hL' => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono (le_trans hL hL') s_b.cov, fun R hR hv => ?_⟩⟩
  rw [hVeq] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.hasLogCoordinatesAtLevel_mono hL' (hall A (hfin.mem_toFinset.2 hA) R hRA hv)

def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.withLevel (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (h : L.E = L'.E) : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K where
  toDiscretelyValuedSubfield := L'
  formField := L.formField
  incl := L.incl
  compat := L.compat
  base := fun x hx => L.base x (h ▸ hx)
  fg := L.fg
  ld := fun n f c h1 h2 => by
    obtain ⟨e, he, h3, h4⟩ := L.ld n f c h1 h2
    exact ⟨e, fun i => h ▸ he i, h3, h4⟩
  gen := L.gen

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.le_withLevel (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (h : L.E = L'.E) : L ≤ L.withLevel L' h :=
  show (L.E, L.incl.fieldRange) ≤ (L'.E, L.incl.fieldRange) from ⟨h.le, le_rfl⟩
end

theorem existsCommonLevel : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonLevel.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₁
  classical
  choose Lm hLm1 hLm2 using fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_spaceIsOfLevel_hasLogCoordinatesAtLevel p (V i) (hF i) (hV i) (hG i) (L₁ i)
  have hLev : ∃ L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g, ∀ i, (Lm i).E ≤ L₂₀.E := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · exact ⟨Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.bot g, fun i => i.elim0⟩
    · choose sE hsE using fun i => (Lm i).fin
      obtain ⟨L'', -, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_forall_mem_subfield (Lm ⟨0, hpos⟩) (Finset.univ.biUnion sE)
      refine ⟨L''.toDiscretelyValuedSubfield, fun i => ?_⟩
      rw [hsE i, IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact L''.le hx
      · exact hT x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
  obtain ⟨L₂₀, hE⟩ := hLev
  choose L3 hL3E hL3le using fun i => (Lm i).exists_le_subfield_eq L₂₀ (hE i)
  refine ⟨L₂₀, fun i => (L3 i).withLevel L₂₀ (hL3E i), fun i => ?_, fun i => rfl, fun i => ?_⟩
  · exact le_trans (hLm1 i) (le_trans (hL3le i) ((L3 i).le_withLevel _ _))
  · exact hLm2 i _ (le_trans (hL3le i) ((L3 i).le_withLevel _ _))

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
