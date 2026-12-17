import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CommonGoodLevel
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateMonotonicity
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelFormExtension
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescentOfSplitting
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateAscent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinatesOfLevel
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u

def ExistsFormModelForLargeForms : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
    Nonempty (FunctionFieldForm g K) → EventuallyLarge fun L : FunctionFieldForm g K => Nonempty (FormModel L X)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_forall_mem_of_monotone (hDir : FieldFormsDirected.{u}) {ι : Type*} (L_b : FunctionFieldForm g K) (P : ι → FunctionFieldForm g K → Prop) (hP : ∀ i L L', L ≤ L' → P i L → P i L') (T : Finset ι)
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

theorem exists_le_forall_isVertical_hasLogCoordOfLevel_of_cover (hDir : FieldFormsDirected.{u}) (L_b : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K)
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
    have hv : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A 𝔪) :=
      ⟨algebraMap_uniformizer_mem g _, not_isUnitIn_localizationAt_of_mem_base A 𝔪 hmax.isPrime _ hπ⟩
    obtain ⟨L', hL', f, hf, hfU, hall⟩ := hcov _ hR hv
    have hfm : (⟨f, hf⟩ : A) ∈ 𝔪 := hle (Ideal.subset_span ⟨L', hL', Or.inr hall⟩)
    exact not_isUnitIn_localizationAt_of_mem_base A 𝔪 hmax.isPrime _ hfm hfU
  have h1 : (1 : A) ∈ Submodule.span A Gs := by
    have : (1 : A) ∈ Ideal.span Gs := by rw [htop]; exact Submodule.mem_top
    exact this
  obtain ⟨T, hT, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
  obtain ⟨L, hL, hPL⟩ := exists_le_forall_mem_of_monotone hDir L_b P (fun f L L' hLL' h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr fun R' hR' hv hU => hasLogCoordOfLevel_mono hLL' (h R' hR' hv hU)) T (fun f hf => hT hf)
  refine ⟨L, hL, fun R' hR' hv => ?_⟩
  obtain ⟨M, hM⟩ := hloc R' hR'
  have hAR : A ≤ R' := le_of_mem_spec hR'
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

theorem exists_le_isCoveredByFormCharts_and_hasLogCoordOfLevel (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLevelPropertiesOfDiscrete : LevelPropertiesOfDiscrete g) (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u})
    (hDir : FieldFormsDirected.{u}) (hExistsFormModelForLargeForms : ExistsFormModelForLargeForms.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u}) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hF : IsFunctionField g K)
    (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (hG : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) (L₁ : FunctionFieldForm g K) :
    ∃ L, L₁ ≤ L ∧ ∀ L', L ≤ L' → IsCoveredByFormCharts L' V ∧ ∀ R ∈ V, IsVertical g R → HasLogCoordOfLevel L' R := by
  classical
  obtain ⟨L_a, hLa⟩ := hExistsFormModelForLargeForms kk g K V hV ⟨L₁⟩
  obtain ⟨L_b, h1, h2⟩ := (hDir kk g K).1 L₁ L_a
  obtain ⟨s_b⟩ := hLa L_b h2
  obtain ⟨sA, hfin, hch, hVeq⟩ := s_b.cov
  have hsub : ∀ A ∈ sA, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V := fun A hA R hR => by
    rw [hVeq]; exact Set.mem_iUnion₂.2 ⟨A, hA, hR⟩
  have hone : ∀ A ∈ hfin.toFinset, ∃ L, L_b ≤ L ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → HasLogCoordOfLevel L R' := by
    intro A hA
    have hA' : A ∈ sA := hfin.mem_toFinset.1 hA
    refine exists_le_forall_isVertical_hasLogCoordOfLevel_of_cover hDir L_b A (fun R' hR' => ?_) (fun R hR hv => ?_)
    · obtain ⟨C⟩ := hG R' (hsub A hA' hR')
      exact ⟨_, C.maxl.symm⟩
    · obtain ⟨L_R, hLR, hGL⟩ := exists_le_hasLogCoordOfLevel hDir L_b (hG R (hsub A hA' hR))
      obtain ⟨s⟩ := hLa L_R (le_trans h2 hLR)
      exact ⟨L_R, hLR, exists_isUnitIn_forall_hasLogCoordOfLevel p hLevelPropertiesOfDiscrete hDn L_R V s (hVerticalPointsBijective kk g K V L_R s hV) hF hG A (hch A hA').1
        (hsub A hA') (isChartDefinedOverForm_mono hLR (hch A hA').2) R hR hv hGL⟩
  obtain ⟨L, hL, hall⟩ := exists_le_forall_mem_of_monotone hDir L_b
    (fun (A : Subalgebra g.vE.integer K) L => ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → HasLogCoordOfLevel L R')
    (fun A L L' hLL' h R' hR' hv => hasLogCoordOfLevel_mono hLL' (h R' hR' hv)) hfin.toFinset hone
  refine ⟨L, le_trans h1 hL, fun L' hL' => ⟨isCoveredByFormCharts_mono (le_trans hL hL') s_b.cov, fun R hR hv => ?_⟩⟩
  rw [hVeq] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact hasLogCoordOfLevel_mono hL' (hall A (hfin.mem_toFinset.2 hA) R hRA hv)

end

theorem existsCommonLevelWithLogCoord_of_logCoordDescends (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hDir : FieldFormsDirected.{u}) (hExt : ExistsLevelFormExtension.{u}) (hExistsFormModelForLargeForms : ExistsFormModelForLargeForms.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u})
    (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g) : ExistsCommonLevelWithLogCoord.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₁
  classical
  have hW : ∀ (K' : Type u) [Field K'] [Algebra g.Eb K'] (L : FunctionFieldForm g K') (L' : DiscreteSubfield g), L.E = L'.E →
      ∃ L'' : FunctionFieldForm g K', L''.toDiscreteSubfieldOver = L' ∧ L ≤ L'' := by
    intro K' _ _ L L' hEq
    obtain ⟨E, le, fin, pim, ϖ, mem, ne, lt, unif⟩ := L'
    change L.E = E at hEq
    subst hEq
    exact ⟨{ toDiscreteSubfieldOver := ⟨L.E, le, fin, pim, ϖ, mem, ne, lt, unif⟩, FormField := L.FormField, incl := L.incl, compat := L.compat, fg := L.fg, ld := L.ld, gen := L.gen }, rfl,
      show (L.E, L.incl.fieldRange) ≤ (L.E, L.incl.fieldRange) from le_rfl⟩
  choose Lm hLm1 hLm2 using fun i =>
    exists_le_isCoveredByFormCharts_and_hasLogCoordOfLevel p (hL p kk g) hDn hDir hExistsFormModelForLargeForms hVerticalPointsBijective (V i) (hF i) (hV i) (hG i) (L₁ i)
  have hLev : ∃ L₂₀ : DiscreteSubfield g, ∀ i, (Lm i).E ≤ L₂₀.E := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · exact ⟨DiscreteSubfield.bot g, fun i => i.elim0⟩
    · choose sE hsE using fun i => (Lm i).fin
      obtain ⟨L'', -, hT⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.exists_le_forall_mem_subfield hDir (Lm ⟨0, hpos⟩) (Finset.univ.biUnion sE)
      refine ⟨L''.toDiscreteSubfieldOver, fun i => ?_⟩
      rw [hsE i, Subfield.closure_le]
      rintro x (hx | hx)
      · exact L''.le hx
      · exact hT x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
  obtain ⟨L₂₀, hE⟩ := hLev
  choose L3 hL3E hL3le using fun i => hExt kk g (K i) (Lm i) L₂₀ (hE i)
  choose L4 hL4 hL4le using fun i => hW (K i) (L3 i) L₂₀ (hL3E i)
  refine ⟨L₂₀, L4, fun i => ?_, hL4, fun i => ?_⟩
  · exact le_trans (hLm1 i) (le_trans (hL3le i) (hL4le i))
  · exact hLm2 i _ (le_trans (hL3le i) (hL4le i))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
