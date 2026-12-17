import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussExtensionScaledCoefficients
import Desingularization.SemistableReduction.StableCharts.SeriesExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ChartCast
attribute [local irreducible] castCoordinate castChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsStableChartAdaptedToAxes_of_charP [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hB : LargeField k Ω) (hInd : FlowStabilizationAllCoranks k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtendToGaussExtensions k Ω) (hFormalFlowExtendsToGauss : FormalFlowExtendsToGauss k Ω)
    (hAC : ExistsTranslationDatumOfCoordinateTranslation k Ω) : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxes k Ω := by
  classical
  intro K₀ j T hEssFiniteType hAI hHasLocalMonomialization hFull N a hN hGa n FF hGrp hTor m Ax g hg A hA Ψ hΨ
  choose axisFlows hA0 using fun l => hAC hB (adjoinTuple K₀ T) (Ax l)
  have hg0 : (0 : ℝ) ≤ g := by linarith
  obtain ⟨b, r, _root_.Desingularization.SemistableReduction.LocalMonomialization.FrobeniusApproxOfStableDiscs, Φ', τB, s, u', c', z, C, FF'', hb, hr, hr1, hA1, hΦ', hτB, hEFb, hGaKb, hc, hGu, hDen,
    hSΨ, hSb, hSu, hF1, hF3, hTorS, hAxes⟩ :=
    exists_gaussExtension_chart_scaledCoeffs p hB hInd hAx hFE hFormalFlowExtendsToGauss K₀ j T hEssFiniteType hAI hHasLocalMonomialization hFull N a hN hGa n FF hGrp hTor m axisFlows ⟨g, hg0⟩
      (show (1 : ℝ≥0) < ⟨g, hg0⟩ from hg) A hA Ψ hΨ
  have hT' : adjoinTuple (adjoinTuple K₀ T) b = adjoinTuple K₀ (Fin.append T b) := adjoinTuple_adjoinTuple K₀ T b
  have hL : adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u' = adjoinTuple (adjoinTuple K₀ T) (Fin.append b u') := adjoinTuple_append_adjoinTuple K₀ T b u'
  have hKK' : adjoinTuple K₀ T ≤ adjoinTuple K₀ (Fin.append T b) := le_sup_left.trans hT'.le
  have hbmem : ∀ i, b i ∈ adjoinTuple K₀ (Fin.append T b) := fun i => hT'.le (mem_adjoinTuple _ b i)
  have hEFK' : Algebra.EssFiniteType k (adjoinTuple K₀ (Fin.append T b)) := by rw [← hT']; exact hEFb
  have hGaK' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T b)).val a 1 := by rw [← hT']; exact hGaKb
  obtain ⟨hE1, -⟩ := hFE hB _ N a hEFK' hGaK'
  obtain ⟨-, -, htor⟩ := hE1 s u' c' (fun i => (hc i).1) hGu
  choose τU hτU using fun i => htor i hN
  have hG2 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append b u') (Fin.append r c') := by
    refine ProductChartPushforward.isGaussTuple_append hb (MonomialElements.isGaussTuple_of_le ?_ hGu)
    refine sup_le (sup_le_sup_right hKK' _) ((adjoin_le_iff).2 ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_adjoinTuple_of_mem _ a (hbmem i)
  have hcn : ∀ i, Fin.append r c' i = ‖Fin.append b u' i‖₊ := fun i => (hG2.1 i).symm
  have key : ∀ l, ∃ i : Fin (m + 1 + s), Fin.append (Fin.append T b) u' (z l) = Fin.append b u' i := by
    intro l
    rcases (hAxes l).2.2.1 with ⟨l', hz⟩ | ⟨i, hz⟩
    · exact ⟨Fin.castAdd s (Fin.castAdd 1 l'), by rw [hz]; simp⟩
    · exact ⟨Fin.natAdd (m + 1) i, by rw [hz]; simp⟩
  choose ℓ hℓ using key
  obtain ⟨C1, hC1⟩ : ∃ C1 : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) (Fin.append b u')), C1 = castChart hL C := ⟨_, rfl⟩
  obtain ⟨FF1, hFF1⟩ : ∃ FF1 : Fin n → IsometricFamily (adjoinTuple (adjoinTuple K₀ T) (Fin.append b u')) a,
      ∀ t, FF1 t = FamilyCast.cast hL (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))) := ⟨_, fun _ => rfl⟩
  obtain ⟨Tor1, hTa, hTb⟩ : ∃ Tor1 : Fin (m + 1 + s) → IsometricFamily (adjoinTuple (adjoinTuple K₀ T) (Fin.append b u')) a,
      (∀ i, Tor1 (Fin.castAdd s i) = FamilyCast.cast hL (FF'' (Fin.natAdd (n + m) i))) ∧
      (∀ i, Tor1 (Fin.natAdd (m + 1) i) = FamilyCast.cast hL (τU i)) :=
    ⟨Fin.append (fun i => FamilyCast.cast hL (FF'' (Fin.natAdd (n + m) i))) (fun i => FamilyCast.cast hL (τU i)),
      fun i => by simp, fun i => by simp⟩
  refine ⟨m + 1 + s, Fin.append b u', Fin.append r c', ℓ, C1, FF1, Tor1, fun i => ?_, hG2, ?_, ?_, ?_,
    fun t => ?_, fun i => ?_, fun l => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hr i
    · rw [Fin.append_right]; exact hc i
  · rw [hC1, hasMonomialDenominatorsOver_castChart_iff]
    have e : A ⊔ Algebra.adjoin k (Set.range (Fin.append b u')) =
        A ⊔ Algebra.adjoin k (Set.range b) ⊔ Algebra.adjoin k (Set.range u') := by
      rw [range_append, Algebra.adjoin_union, sup_assoc]
    rw [e]; exact hDen
  · intro ψ hψ; rw [hC1, isAdaptedMonomial_castChart_iff]; exact hSΨ ψ hψ
  · intro i; rw [hC1, isAdaptedMonomial_castChart_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hSb i
    · rw [Fin.append_right]; exact hSu i
  · obtain ⟨h1, h2, h3⟩ := hF1 t
    refine ⟨fun f hf => ?_, fun i => ?_, ?_⟩
    · rw [hFF1, FamilyCast.cast_toAlgEquiv, h1 f (hKK' hf)]
      exact (hΦ' t).1 f (Desingularization.LocalUniformization.mem_henselization_of_mem (normValuation Ω) _ (mem_adjoinTuple_of_mem _ a hf))
    · rw [hFF1, FamilyCast.cast_toAlgEquiv]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, h1 _ (hbmem i)]; exact (hΦ' t).2 i
      · rw [Fin.append_right]; exact h2 i
    · rw [hFF1, FamilyCast.cast_toAlgEquiv, hC1, stableAt_castChart_iff]; exact h3
  · rw [hC1, stableAt_castChart_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨h1, h2, h3⟩ := hF3 i
      rw [hTa, FamilyCast.cast_toAlgEquiv]
      refine ⟨isTorus_append_left _ (τB i).g (hτB i) (fun f hf => by rw [FamilyCast.cast_toAlgEquiv]; exact h1 f (hT'.le hf))
        (fun i' => by rw [FamilyCast.cast_toAlgEquiv]; exact h2 i'), h3⟩
    · rw [hTb, FamilyCast.cast_toAlgEquiv]
      refine ⟨isTorus_append_right _ i ?_, hTorS _ i (hτU i).1⟩
      rw [isTorus_cast_iff, hT']; exact (hτU i).1
  · obtain ⟨h1, h2, -, h5⟩ := hAxes l
    have hcl : Fin.append r c' (ℓ l) = ‖Fin.append (Fin.append T b) u' (z l)‖₊ := by rw [hcn, hℓ l]
    refine ⟨?_, fun t ht hnf => ?_, fun τ' hτ' => ?_⟩
    · rw [hcl, ← (hA0 l).1]; exact_mod_cast h1
    · have hnf' : ¬ (axisFlows l).IsNormNonincreasingOnDisc ⟨t, ht.le⟩ := fun hf => hnf (by
        intro f e
        have := (isNormNonincreasingOnDisc_iff (axisFlows l) ⟨t, ht.le⟩).1 hf f e
        rw [(hA0 l).2] at this; exact this)
      have hth : ((axisFlows l).radius : ℝ) ≤ t := by exact_mod_cast radius_le_of_not_isNormNonincreasingOnDisc (axisFlows l) hnf'
      have h2' : (‖Fin.append (Fin.append T b) u' (z l)‖₊ : ℝ) < ((axisFlows l).radius : ℝ) * g := by exact_mod_cast h2
      rw [hcl]
      exact h2'.trans_le (mul_le_mul_of_nonneg_right hth hg0)
    · obtain ⟨A2, hA2, -⟩ := hFormalFlowExtendsToGauss hB _ (castCoordinate hT' (_root_.Desingularization.SemistableReduction.LocalMonomialization.FrobeniusApproxOfStableDiscs l)) s u' c' (fun i => ⟨(hc i).1, (hc i).2.le⟩)
        (MonomialElements.isGaussTuple_of_le le_sup_left hGu)
      obtain ⟨hRA, hRB⟩ := h5 A2 hA2
      have hco : ∀ (f : adjoinTuple K₀ T) (f' : adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u') e, (f' : Ω) = f →
          A2.coeff e f' = ((PowerSeries.coeff e ((Ax l).τ f) : adjoinTuple K₀ T) : Ω) := by
        intro f f' e hf
        rw [coeff_eq_of_extendsTo hA2 ⟨(f : Ω), hKK' f.2⟩ f' hf e,
          coeff_castCoordinate hT' (_root_.Desingularization.SemistableReduction.LocalMonomialization.FrobeniusApproxOfStableDiscs l) ⟨(f : Ω), (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) b) f.2⟩ _ rfl e,
          coeff_eq_of_extendsTo (hA1 l).1 f _ rfl e]
        show ((PowerSeries.coeff e ((axisFlows l).τ f) : adjoinTuple K₀ T) : Ω) = _
        rw [(hA0 l).2]
      have hfixu : ∀ i (f' : adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u'), (f' : Ω) = Fin.append b u' i →
          A2.τ f' = PowerSeries.C f' := by
        intro i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · intro f' hf
          rw [Fin.append_left] at hf
          refine toPowerSeries_eq_C_of_coeff A2 fun e => ?_
          rw [coeff_eq_of_extendsTo hA2 ⟨b i, hbmem i⟩ f' hf e, coeff_castCoordinate hT' (_root_.Desingularization.SemistableReduction.LocalMonomialization.FrobeniusApproxOfStableDiscs l) ⟨b i, mem_adjoinTuple _ b i⟩ _ rfl e,
            coeff_of_toPowerSeries_eq_C (_root_.Desingularization.SemistableReduction.LocalMonomialization.FrobeniusApproxOfStableDiscs l) ((hA1 l).1.2.2 _ ⟨i, rfl⟩) e, hf]
        · intro f' hf
          rw [Fin.append_right] at hf
          exact hA2.2.2 f' ⟨i, hf.symm⟩
      obtain ⟨A3, hA3⟩ : ∃ A3 : FormalFlow (adjoinTuple (adjoinTuple K₀ T) (Fin.append b u')), A3 = castCoordinate hL A2 := ⟨_, rfl⟩
      have hRA' : ScaledCoeffsInChart A3 C1 (Fin.append (Fin.append T b) u' (z l)) := by
        rw [hA3, hC1, scaledCoeffsInChart_cast_iff]; exact hRA
      have hRB' : ‖Fin.append (Fin.append T b) u' (z l)‖₊ < (axisFlows l).cap →
          HasUnitScaledCoeff A3 C1 (Fin.append (Fin.append T b) u' (z l)) := fun h => by
        rw [hA3, hC1, hasUnitScaledCoeff_cast_iff]; exact hRB h
      have hτ : A3.τ = τ' := by
        refine AlgHom.coe_ringHom_injective (LawPowerSeries.adjoinTuple_ringHom_ext (fun f => ?_) (fun i => ?_))
        · ext e
          have h1 := coeff_castCoordinate hL A2 ⟨(f : Ω), hKK'.trans le_sup_left f.2⟩ (LawPowerSeries.baseInclusion (Fin.append b u') f) (LawPowerSeries.coe_baseInclusion (L := adjoinTuple K₀ T) (Fin.append b u') f).symm e
          rw [← hA3] at h1
          have h2 := hco f ⟨(f : Ω), hKK'.trans le_sup_left f.2⟩ e rfl
          have h3 := hτ'.1 f e
          exact h1.trans (h2.trans h3.symm)
        · have h1 := castCoordinate_toPowerSeries_eq_C hL A2 ⟨Fin.append b u' i, hL.symm.le (mem_adjoinTuple _ _ i)⟩
            (LawPowerSeries.adjoinedElement (Fin.append b u') i) (LawPowerSeries.coe_adjoinedElement (L := adjoinTuple K₀ T) (Fin.append b u') i).symm (hfixu i _ rfl)
          rw [← hA3] at h1
          have h2 := hτ'.2 i (LawPowerSeries.adjoinedElement (Fin.append b u') i) rfl
          rw [AlgHom.coe_toRingHom, AlgHom.coe_toRingHom]
          exact h1.trans h2.symm
      subst hτ
      rw [← hℓ l]
      refine ⟨hRA'.1, hRA'.2, fun hlt => hRB' ?_⟩
      rw [hcl, ← (hA0 l).1] at hlt
      exact_mod_cast hlt

end ChartCast
end Desingularization.SemistableReduction.FormalFlows
