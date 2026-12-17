import Foliation.AllRanks.Global.FieldCriterion.InvariantBlowup
import Foliation.AllRanks.Global.FieldCriterion.LastStepBlowupTrivialOnOm

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem normalizedBlowupCompositionTrivial : NormalizedBlowupCompositionTrivial K F X π := by
  intro h0 ff Ys cs l O hY0 hch
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hβ : IsCoherentIdeal ff.model ff.β := frameReducedIdealIsIdeal_holds k E K F X π h0 ff
  rcases (Ys 0).eq_empty_or_nonempty with he | hne
  ·
    have hall : ∀ j ≤ l, Ys j = ∅ := by
      intro j
      induction j with
      | zero => exact fun _ => he
      | succ j ih => intro hj; rw [(hch j (by omega)).2.2.1, ih (by omega), nbl_empty_left]
    refine ⟨oneIdeal, ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal _, by rw [he]; intro R hR; exact absurd hR (Set.notMem_empty R),
      fun R _ => R.one_mem, ?_⟩
    rw [hall l le_rfl, he, nbl_empty_left]
  have hv : IsNormalVariety (Ys 0) := isNormalVariety_of_isFrameOpen K F X π ff hY0 hne
  have hover0 : LiesOver (Ys 0) ff.model := fun R' hR' => exists_dominated_mem_W K F X π ff hY0 hR'
  have hVoo : IsOpenSubspace (Ys 0) (Ys 0) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
  have hπV : IsCoherentIdeal (Ys 0) (pullback ff.model ff.β) := ((ChartProperties.idealSheafAxioms k).pull_idl ff.isNormalVariety hVoo hover0 hβ).1
  have key : ∀ i ≤ l, ∃ a : IdealSheaf k K, IsCoherentIdeal (Ys 0) a ∧ IsCosupportedIn (Ys 0) a (pullback ff.model ff.β) ∧
      (∀ R ∈ O, (1 : K) ∈ a R) ∧ Ys i = normalizedBlowup (Ys 0) a := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨oneIdeal, ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal _, fun R hR => ?_, fun R _ => R.one_mem,
        (ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal (ChartProperties.normalizedBlowupChartDescription k) (ChartProperties.subalgebraSpectrumProperties k) hv).symm⟩
      exact Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) hv (ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal _) hπV
        (fun R' _ _ => R'.one_mem) R hR
    | succ i ih =>
      intro hi
      obtain ⟨a, ha, hac, hat, hYa⟩ := ih (by omega)
      obtain ⟨hc, hcc, hst, hO⟩ := hch i (by omega)
      rw [hYa] at hc hcc
      have hvY := (ChartProperties.normalizedBlowupChartDescription k).var hv ha
      have hY : IsNormalVariety (normalizedBlowup (Ys 0) a) := hvY.1
      have hover : LiesOver (normalizedBlowup (Ys 0) a) (Ys 0) := hvY.2.1.1
      have hYo : IsOpenSubspace (normalizedBlowup (Ys 0) a) (normalizedBlowup (Ys 0) a) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hY hR⟩
      obtain ⟨d₀, hd₀⟩ := (ChartProperties.normalizedBlowupComp k) hv ha hc
      obtain ⟨-, hnbl⟩ := hd₀ d₀ le_rfl
      have hPJ := (ChartProperties.idealSheafAxioms k).pull_idl hv hYo hover ha
      have hPC : IsCosupportedIn (normalizedBlowup (Ys 0) a) (pullback (Ys 0) a) (pullback (Ys 0) (pullback ff.model ff.β)) := hPJ.2.1 _ hac
      have hPI : IsCoherentIdeal (normalizedBlowup (Ys 0) a) (powIdeal (pullback (Ys 0) a) d₀) := ((ChartProperties.idealSheafAxioms k).ops hPJ.1 hPJ.1).2.2.1 d₀
      have hPCd : IsCosupportedIn (normalizedBlowup (Ys 0) a) (powIdeal (pullback (Ys 0) a) d₀) (pullback (Ys 0) (pullback ff.model ff.β)) :=
        ((ChartProperties.idealSheafAxioms k).ops_cos hYo hPJ.1 hPJ.1 hPC).2.2.2.1 d₀
      have hcc' : IsCosupportedIn (normalizedBlowup (Ys 0) a) (cs i) (pullback (Ys 0) (pullback ff.model ff.β)) := by
        intro R hR
        rw [(ChartProperties.idealSheafAxioms k).pull_pull ff.isNormalVariety hv hover0 (isLocalSubalgebra_of_mem_variety hY hR) (hover R hR)]
        exact hcc R hR
      have hMI : IsCoherentIdeal (normalizedBlowup (Ys 0) a) (mulIdeal (powIdeal (pullback (Ys 0) a) d₀) (cs i)) := ((ChartProperties.idealSheafAxioms k).ops hPI hc).1
      have hMC : IsCosupportedIn (normalizedBlowup (Ys 0) a) (mulIdeal (powIdeal (pullback (Ys 0) a) d₀) (cs i)) (pullback (Ys 0) (pullback ff.model ff.β)) :=
        ((ChartProperties.idealSheafAxioms k).ops_cos hYo hPI hc hPCd).1 hcc'
      have hcg := (ChartProperties.closureExtensionProperties k) hv hY hMI
      refine ⟨extendByClosure (normalizedBlowup (Ys 0) a) (mulIdeal (powIdeal (pullback (Ys 0) a) d₀) (cs i)), hcg.1, hcg.2.2.1 _ hπV hMC, ?_,
        by rw [hst, hYa, hnbl]⟩
      intro R hR
      obtain ⟨hRi, h1c⟩ := hO R hR
      have hR0 : R ∈ Ys 0 := (hch 0 (by omega)).2.2.2 R hR |>.1
      rw [hYa] at hRi
      refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
      obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_of_mem_nbl hR'
      have hRl' : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem_nbl hR'
      have hle0 : R ≤ R₀ := le_of_dominates_of_le hv hR0 hR₀ hRl' hle hd
      have h1a : (1 : K) ∈ a R₀ := by
        rw [(ChartProperties.idealSheafAxioms k).gen hv ha hR0 hR₀ hle0]
        exact Submodule.subset_span (hat R hR)
      have h1p' : (1 : K) ∈ pullback (Ys 0) a R' := Submodule.subset_span ⟨R₀, hR₀, hd, h1a⟩
      have h1c' : (1 : K) ∈ cs i R' := by
        rw [(ChartProperties.idealSheafAxioms k).gen hY hc hRi hR' hle]
        exact Submodule.subset_span h1c
      exact one_mem_mulIdeal_of_one_mem (one_mem_powIdeal_of_one_mem h1p' d₀) h1c'
  exact key l le_rfl

end Foliation.AllRanks.Global.FieldCriterion
