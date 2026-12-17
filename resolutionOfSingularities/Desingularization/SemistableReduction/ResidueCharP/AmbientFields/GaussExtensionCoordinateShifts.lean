import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussExtensionOfFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.GaussExtensionFormalFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtendedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IntegralFlowCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShifts
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart
attribute [local irreducible] castExpansionMap castChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_gaussExtension_valuationChart_of_coordinateShifts [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] (hp1 : normValuation Ω (p : Ω) < 1)
    (hB : IsLargeExtension k Ω) (hInd : Desingularization.SemistableReduction.LevelIdeals.CorankInduction k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtendToGaussExtensions k Ω) (hFlowExtendsToGaussExtension : FlowExtendsToGaussExtension k Ω)
    (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hTorELU : TorusInvariantValuationIsGauss k Ω) (hFramedShiftOfCoordinateShift : ExistsFramedShiftOfCoordinateShift k Ω) :
    ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ →
    AlgebraicIndependent K₀ T → HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀ → IsFull (normValuation Ω) (adjoinParams K₀ T) →
    ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1 →
    ∀ (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a), (∀ t, (FF t).HasGroupLaw) → (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
    ∀ (m : ℕ) (Ax : Fin m → Desingularization.SemistableReduction.LevelSubrings.CoordinateShift (adjoinParams K₀ T)) (γ : ℝ), 1 < γ →
    ∀ A, IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0) →
    ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (ℓ : Fin m → Fin s) (C : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K₀ T) u))
      (FF' : Fin n → ParameterFamily (adjoinParams (adjoinParams K₀ T) u) a) (Tor : Fin s → ParameterFamily (adjoinParams (adjoinParams K₀ T) u) a),
      (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) a).val u c ∧
      C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
      (∀ t, (∀ f ∈ adjoinParams K₀ T, (FF' t).g f = (FF t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ IsStableUnder C a (FF' t).g) ∧
      (∀ i, (Tor i).IsTorusAction (adjoinParams K₀ T) u i ∧ IsStableUnder C a (Tor i).g) ∧
      ∀ l, (c (ℓ l) : ℝ) ≤ (Ax l).cap ∧
        (∀ t, 0 < t → ¬ (Ax l).FixesAtRadius t → (c (ℓ l) : ℝ) < t * γ) ∧
        ∀ τ', (Ax l).IsExtension le_sup_left u τ' →
          (∀ f : adjoinParams (adjoinParams K₀ T) u, (f : Ω) ∈ C.R → ∀ e,
            u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) ∈ C.R) ∧
          (∀ i (f : adjoinParams (adjoinParams K₀ T) u), (f : Ω) = C.x i → ∀ e,
            u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) / C.x i ∈ C.R) ∧
          (∀ f : adjoinParams (adjoinParams K₀ T) u, (f : Ω) = C.x0 → ∀ e,
            u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) / C.x0 ∈ C.R) ∧
          ((c (ℓ l) : ℝ) < (Ax l).cap → ∃ (f : adjoinParams (adjoinParams K₀ T) u) (e : ℕ), 0 < e ∧
            (((f : Ω) ∈ C.R ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u)‖ = 1) ∨
             (∃ i, (f : Ω) = C.x i ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) / C.x i‖ = 1) ∨
             ((f : Ω) = C.x0 ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) / C.x0‖ = 1))) := by
  classical
  intro K₀ j T hEssFiniteType hAI hMonomialLocalUniformization hFull N a hN hGa n FF hGrp hTor m Ax g hg A hA Ψ hΨ
  choose axisFlows hA0 using fun l => hFramedShiftOfCoordinateShift hB (adjoinParams K₀ T) (Ax l)
  have hg0 : (0 : ℝ) ≤ g := by linarith
  obtain ⟨b, r, _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.PurelyInseparableApproximation, Φ', τB, s, u', c', z, C, FF'', hb, hr, hr1, hA1, hΦ', hτB, hEFb, hGaKb, hc, hGu, hDen,
    hSΨ, hSb, hSu, hF1, hF3, hTorS, hAxes⟩ :=
    exists_gaussExtension_valuationChart_of_formalFlows p hp1 hB hInd hAx hFE hFlowExtendsToGaussExtension hDiv hTorELU K₀ j T hEssFiniteType hAI hMonomialLocalUniformization hFull N a hN hGa n FF hGrp hTor m axisFlows ⟨g, hg0⟩
      (show (1 : ℝ≥0) < ⟨g, hg0⟩ from hg) A hA Ψ hΨ
  have hT' : adjoinParams (adjoinParams K₀ T) b = adjoinParams K₀ (Fin.append T b) := adjoinParams_adjoinParams_eq_append K₀ T b
  have hL : adjoinParams (adjoinParams K₀ (Fin.append T b)) u' = adjoinParams (adjoinParams K₀ T) (Fin.append b u') := adjoinParams_adjoinParams_append_assoc K₀ T b u'
  have hKK' : adjoinParams K₀ T ≤ adjoinParams K₀ (Fin.append T b) := le_sup_left.trans hT'.le
  have hbmem : ∀ i, b i ∈ adjoinParams K₀ (Fin.append T b) := fun i => hT'.le (apply_mem_adjoinParams _ b i)
  have hEFK' : Algebra.EssFiniteType k (adjoinParams K₀ (Fin.append T b)) := by rw [← hT']; exact hEFb
  have hGaK' : IsGaussTuple (normValuation Ω) (adjoinParams K₀ (Fin.append T b)).val a 1 := by rw [← hT']; exact hGaKb
  obtain ⟨hE1, -⟩ := hFE hB _ N a hEFK' hGaK'
  obtain ⟨-, -, htor⟩ := hE1 s u' c' (fun i => (hc i).1) hGu
  choose τU hτU using fun i => htor i hN
  have hG2 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) a).val (Fin.append b u') (Fin.append r c') := by
    refine CompatibleFamilies.isGaussTuple_append hb (MonomialElements.isGaussTuple_of_le ?_ hGu)
    refine sup_le (sup_le_sup_right hKK' _) ((adjoin_le_iff).2 ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_adjoinParams_of_mem _ a (hbmem i)
  have hcn : ∀ i, Fin.append r c' i = ‖Fin.append b u' i‖₊ := fun i => (hG2.1 i).symm
  have key : ∀ l, ∃ i : Fin (m + 1 + s), Fin.append (Fin.append T b) u' (z l) = Fin.append b u' i := by
    intro l
    rcases (hAxes l).2.2.1 with ⟨l', hz⟩ | ⟨i, hz⟩
    · exact ⟨Fin.castAdd s (Fin.castAdd 1 l'), by rw [hz]; simp⟩
    · exact ⟨Fin.natAdd (m + 1) i, by rw [hz]; simp⟩
  choose ℓ hℓ using key
  obtain ⟨C1, hC1⟩ : ∃ C1 : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K₀ T) (Fin.append b u')), C1 = castChart hL C := ⟨_, rfl⟩
  obtain ⟨FF1, hFF1⟩ : ∃ FF1 : Fin n → ParameterFamily (adjoinParams (adjoinParams K₀ T) (Fin.append b u')) a,
      ∀ t, FF1 t = CastFamily.castField hL (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))) := ⟨_, fun _ => rfl⟩
  obtain ⟨Tor1, hTa, hTb⟩ : ∃ Tor1 : Fin (m + 1 + s) → ParameterFamily (adjoinParams (adjoinParams K₀ T) (Fin.append b u')) a,
      (∀ i, Tor1 (Fin.castAdd s i) = CastFamily.castField hL (FF'' (Fin.natAdd (n + m) i))) ∧
      (∀ i, Tor1 (Fin.natAdd (m + 1) i) = CastFamily.castField hL (τU i)) :=
    ⟨Fin.append (fun i => CastFamily.castField hL (FF'' (Fin.natAdd (n + m) i))) (fun i => CastFamily.castField hL (τU i)),
      fun i => by simp, fun i => by simp⟩
  refine ⟨m + 1 + s, Fin.append b u', Fin.append r c', ℓ, C1, FF1, Tor1, fun i => ?_, hG2, ?_, ?_, ?_,
    fun t => ?_, fun i => ?_, fun l => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hr i
    · rw [Fin.append_right]; exact hc i
  · rw [hC1, castChart_hasMonomialDenominatorsOver_iff]
    have e : A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (Fin.append b u')) =
        A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range u') := by
      rw [range_append, Algebra.adjoin_union, sup_assoc]
    rw [e]; exact hDen
  · intro ψ hψ; rw [hC1, castChart_isAdaptedMonomial_iff]; exact hSΨ ψ hψ
  · intro i; rw [hC1, castChart_isAdaptedMonomial_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hSb i
    · rw [Fin.append_right]; exact hSu i
  · obtain ⟨h1, h2, h3⟩ := hF1 t
    refine ⟨fun f hf => ?_, fun i => ?_, ?_⟩
    · rw [hFF1, CastFamily.castFamily_aut, h1 f (hKK' hf)]
      exact (hΦ' t).1 f (mem_henselization_of_mem (normValuation Ω) _ (mem_adjoinParams_of_mem _ a hf))
    · rw [hFF1, CastFamily.castFamily_aut]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, h1 _ (hbmem i)]; exact (hΦ' t).2 i
      · rw [Fin.append_right]; exact h2 i
    · rw [hFF1, CastFamily.castFamily_aut, hC1, isStableUnder_castChart_iff]; exact h3
  · rw [hC1, isStableUnder_castChart_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨h1, h2, h3⟩ := hF3 i
      rw [hTa, CastFamily.castFamily_aut]
      refine ⟨isTorusAction_append_castAdd _ (τB i).g (hτB i) (fun f hf => by rw [CastFamily.castFamily_aut]; exact h1 f (hT'.le hf))
        (fun i' => by rw [CastFamily.castFamily_aut]; exact h2 i'), h3⟩
    · rw [hTb, CastFamily.castFamily_aut]
      refine ⟨isTorusAction_append_natAdd _ i ?_, hTorS _ i (hτU i).1⟩
      rw [castField_isTorusAction_iff, hT']; exact (hτU i).1
  · obtain ⟨h1, h2, -, h5⟩ := hAxes l
    have hcl : Fin.append r c' (ℓ l) = ‖Fin.append (Fin.append T b) u' (z l)‖₊ := by rw [hcn, hℓ l]
    refine ⟨?_, fun t ht hnf => ?_, fun τ' hτ' => ?_⟩
    · rw [hcl, ← (hA0 l).1]; exact_mod_cast h1
    · have hnf' : ¬ (axisFlows l).IsContractiveOnDisc ⟨t, ht.le⟩ := fun hf => hnf (by
        intro f e
        have := (isContractiveOnDisc_iff_norm_coeff_mul_pow_le (axisFlows l) ⟨t, ht.le⟩).1 hf f e
        rw [(hA0 l).2.1] at this; exact this)
      have hth : ((axisFlows l).radius : ℝ) ≤ t := by exact_mod_cast radius_le_of_not_isContractiveOnDisc (axisFlows l) hnf'
      have h2' : (‖Fin.append (Fin.append T b) u' (z l)‖₊ : ℝ) < ((axisFlows l).radius : ℝ) * g := by exact_mod_cast h2
      rw [hcl]
      exact h2'.trans_le (mul_le_mul_of_nonneg_right hth hg0)
    · obtain ⟨A2, hA2, -⟩ := hFlowExtendsToGaussExtension hB _ (castExpansionMap hT' (_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.PurelyInseparableApproximation l)) s u' c' (fun i => ⟨(hc i).1, (hc i).2.le⟩)
        (MonomialElements.isGaussTuple_of_le le_sup_left hGu)
      obtain ⟨hRA, hRB⟩ := h5 A2 hA2
      have hco : ∀ (f : adjoinParams K₀ T) (f' : adjoinParams (adjoinParams K₀ (Fin.append T b)) u') e, (f' : Ω) = f →
          A2.coeff e f' = ((PowerSeries.coeff e ((Ax l).τ f) : adjoinParams K₀ T) : Ω) := by
        intro f f' e hf
        rw [coeff_eq_of_isExtendedBy hA2 ⟨(f : Ω), hKK' f.2⟩ f' hf e,
          castExpansionMap_coeff hT' (_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.PurelyInseparableApproximation l) ⟨(f : Ω), (le_sup_left : adjoinParams K₀ T ≤ adjoinParams (adjoinParams K₀ T) b) f.2⟩ _ rfl e,
          coeff_eq_of_isExtendedBy (hA1 l).1 f _ rfl e]
        show ((PowerSeries.coeff e ((axisFlows l).τ f) : adjoinParams K₀ T) : Ω) = _
        rw [(hA0 l).2.1]
      have hfixu : ∀ i (f' : adjoinParams (adjoinParams K₀ (Fin.append T b)) u'), (f' : Ω) = Fin.append b u' i →
          A2.τ f' = PowerSeries.C f' := by
        intro i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · intro f' hf
          rw [Fin.append_left] at hf
          refine toPowerSeries_eq_C_of_coeff A2 fun e => ?_
          rw [coeff_eq_of_isExtendedBy hA2 ⟨b i, hbmem i⟩ f' hf e, castExpansionMap_coeff hT' (_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.PurelyInseparableApproximation l) ⟨b i, apply_mem_adjoinParams _ b i⟩ _ rfl e,
            coeff_eq_ite_of_flow_eq_C (_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.PurelyInseparableApproximation l) ((hA1 l).1.2.2 _ ⟨i, rfl⟩) e, hf]
        · intro f' hf
          rw [Fin.append_right] at hf
          exact hA2.2.2 f' ⟨i, hf.symm⟩
      obtain ⟨A3, hA3⟩ : ∃ A3 : FormalFlow (adjoinParams (adjoinParams K₀ T) (Fin.append b u')), A3 = castExpansionMap hL A2 := ⟨_, rfl⟩
      have hRA' : FlowCoeffsIntegral A3 C1 (Fin.append (Fin.append T b) u' (z l)) := by
        rw [hA3, hC1, flowCoeffsIntegral_castExpansionMap_iff]; exact hRA
      have hRB' : ‖Fin.append (Fin.append T b) u' (z l)‖₊ < (axisFlows l).cap →
          HasUnitFlowCoeff A3 C1 (Fin.append (Fin.append T b) u' (z l)) := fun h => by
        rw [hA3, hC1, hasUnitFlowCoeff_castExpansionMap_iff]; exact hRB h
      have hτ : A3.τ = τ' := by
        refine AlgHom.coe_ringHom_injective (LawPowerSeriesCoefficients.ringHom_ext_adjoinParams (fun f => ?_) (fun i => ?_))
        · ext e
          have h1 := castExpansionMap_coeff hL A2 ⟨(f : Ω), hKK'.trans le_sup_left f.2⟩ (LawPowerSeriesCoefficients.baseInclusion (Fin.append b u') f) (LawPowerSeriesCoefficients.coe_baseInclusion (L := adjoinParams K₀ T) (Fin.append b u') f).symm e
          rw [← hA3] at h1
          have h2 := hco f ⟨(f : Ω), hKK'.trans le_sup_left f.2⟩ e rfl
          have h3 := hτ'.1 f e
          exact h1.trans (h2.trans h3.symm)
        · have h1 := castExpansionMap_toPowerSeries_eq_C hL A2 ⟨Fin.append b u' i, hL.symm.le (apply_mem_adjoinParams _ _ i)⟩
            (LawPowerSeriesCoefficients.adjoinedElem (Fin.append b u') i) (LawPowerSeriesCoefficients.coe_adjoinedElem (L := adjoinParams K₀ T) (Fin.append b u') i).symm (hfixu i _ rfl)
          rw [← hA3] at h1
          have h2 := hτ'.2 i (LawPowerSeriesCoefficients.adjoinedElem (Fin.append b u') i) rfl
          rw [AlgHom.coe_toRingHom, AlgHom.coe_toRingHom]
          exact h1.trans h2.symm
      subst hτ
      rw [← hℓ l]
      refine ⟨hRA'.1, hRA'.2, fun f hf e => coeff_div_complementCoord_mem_ring_of_flowCoeffsIntegral A3 C1 _ hRA' f hf e, fun hlt => ?_⟩
      obtain ⟨f, e, he, hfe⟩ := hRB' (by
        rw [hcl, ← (hA0 l).1] at hlt
        exact_mod_cast hlt)
      exact ⟨f, e, he, hfe.elim Or.inl fun h => Or.inr (Or.inl h)⟩

end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
