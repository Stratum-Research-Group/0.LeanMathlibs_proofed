import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CommonGoodLevel
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.GoodLevelNeighborhood

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_level_ge_forall_goodLevel_vertical [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (hLib : PropertiesAtAllLevels g) (hDn : LogCoordDescendsToLevel.{u})
    (hDir : FieldFormsDirected.{u}) (hSE : EventuallySpreadExists.{u}) (hSP : FormModelVerticalPointsBijective.{u}) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hF : IsFunctionField g K)
    (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (hG : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) (L₁ : FunctionFieldForm g K) :
    ∃ L, L₁ ≤ L ∧ ∀ L', L ≤ L' → IsCoveredByFormCharts L' V ∧ ∀ R ∈ V, IsVertical g R → HasLogCoordOfLevel L' R := by
  classical
  obtain ⟨L_a, hLa⟩ := hSE kk g K V hV ⟨L₁⟩
  obtain ⟨L_b, h1, h2⟩ := (hDir kk g K).1 L₁ L_a
  obtain ⟨s_b⟩ := hLa L_b h2
  obtain ⟨sA, hfin, hch, hVeq⟩ := s_b.cov
  have hsub : ∀ A ∈ sA, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V := fun A hA R hR => by
    rw [hVeq]; exact Set.mem_iUnion₂.2 ⟨A, hA, hR⟩
  have hone : ∀ A ∈ hfin.toFinset, ∃ L, L_b ≤ L ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → HasLogCoordOfLevel L R' := by
    intro A hA
    have hA' : A ∈ sA := hfin.mem_toFinset.1 hA
    refine exists_le_hasLogCoordOfLevel_of_local_cover hDir L_b A (fun R' hR' => ?_) (fun R hR hv => ?_)
    · obtain ⟨C⟩ := hG R' (hsub A hA' hR')
      exact ⟨_, C.maxl.symm⟩
    · obtain ⟨L_R, hLR, hGL⟩ := exists_good_discreteSubfield hDir L_b (hG R (hsub A hA' hR))
      obtain ⟨s⟩ := hLa L_R (le_trans h2 hLR)
      exact ⟨L_R, hLR, exists_nbhd_goodLevel hLib hDn L_R V s (hSP kk g K V L_R s hV) hF hG A (hch A hA').1 (hsub A hA') (isChartDefinedOverForm_mono hLR (hch A hA').2) R hR hv hGL⟩
  obtain ⟨L, hL, hall⟩ := exists_le_forall_of_fieldFormsDirected hDir L_b (fun (A : Subalgebra g.vE.integer K) L => ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R' → HasLogCoordOfLevel L R')
    (fun A L L' hLL' h R' hR' hv => good_discreteSubfield_mono hLL' (h R' hR' hv)) hfin.toFinset hone
  refine ⟨L, le_trans h1 hL, fun L' hL' => ⟨isCoveredByFormCharts_mono (le_trans hL hL') s_b.cov, fun R hR hv => ?_⟩⟩
  rw [hVeq] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact good_discreteSubfield_mono hL' (hall A (hfin.mem_toFinset.2 hA) R hRA hv)

end

theorem levelsExist_of_directed (hDn : LogCoordDescendsToLevel.{u}) (hDir : FieldFormsDirected.{u}) (hExt : ExistsLevelFormExtension.{u}) (hSE : EventuallySpreadExists.{u}) (hSP : FormModelVerticalPointsBijective.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g) : ExistsCommonGoodLevel.{u} := by
  intro kk _ _ _ g _ h K _ _ V hF hV hG L₁
  classical
  choose Lm hLm1 hLm2 using fun i => exists_level_ge_forall_goodLevel_vertical (hL kk g) hDn hDir hSE hSP (V i) (hF i) (hV i) (hG i) (L₁ i)
  have hLev : ∃ L₂₀ : DiscreteSubfield g, ∀ i, (Lm i).E ≤ L₂₀.E := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · exact ⟨DiscreteSubfield.bot g, fun i => i.elim0⟩
    · choose sE hsE using fun i => (Lm i).fin
      obtain ⟨L'', -, hT⟩ := constants_mem_subfield hDir (Lm ⟨0, hpos⟩) (Finset.univ.biUnion sE)
      refine ⟨L''.toDiscreteSubfieldOver, fun i => ?_⟩
      rw [hsE i, Subfield.closure_le]
      rintro x (hx | hx)
      · exact L''.le hx
      · exact hT x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
  obtain ⟨L₂₀, hE⟩ := hLev
  choose L3 hL3E hL3le using fun i => hExt kk g (K i) (Lm i) L₂₀ (hE i)
  choose L4 hL4 hL4le using fun i => (L3 i).exists_le_of_subfield_eq L₂₀ (hL3E i)
  refine ⟨L₂₀, L4, fun i => ?_, hL4, fun i => ?_⟩
  · exact le_trans (hLm1 i) (le_trans (hL3le i) (hL4le i))
  · exact hLm2 i _ (le_trans (hL3le i) (hL4le i))

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
