import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_gaussExtension_extending_flows_and_families [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : IsLargeExtension k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtendToGaussExtensions k Ω) (hFlowExtendsToGauss : FlowExtendsToGaussExtension k Ω)
    (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hTorELU : TorusInvariantValuationIsGauss k Ω)
    (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (hEssFiniteType : Algebra.EssFiniteType k K₀)
    (hAI : AlgebraicIndependent K₀ T) (hMonomialLocalUnifEverywhere : HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀) (hFull : IsFull (normValuation Ω) (adjoinParams K₀ T))
    (N : ℕ) (a : Fin N → Ω) (hN : 0 < N) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1)
    (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a) (hTor : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i)
    (m : ℕ) (flows : Fin m → FormalFlow (adjoinParams K₀ T)) :
    ∃ (b : Fin (m + 1) → Ω) (r : Fin (m + 1) → ℝ≥0) (A1 : Fin m → FormalFlow (adjoinParams (adjoinParams K₀ T) b))
      (Φ' : Fin n → ParameterFamily (adjoinParams (adjoinParams K₀ T) b) a) (τB : Fin (m + 1) → ParameterFamily (adjoinParams (adjoinParams K₀ T) b) a),
      IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) a).val b r ∧ (∀ i, 0 < r i ∧ r i < 1) ∧
      (∀ l, r (Fin.castAdd 1 l) = (flows l).radius) ∧ r (Fin.natAdd m 0) = 1 / 2 ∧
      (∀ l, (flows l).IsExtendedBy le_sup_left (Set.range b) (A1 l) ∧ (A1 l).radius = (flows l).radius ∧
        (A1 l).Sg = localizationAtCenterSubalgebra (normValuation Ω) ((flows l).Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b))) ∧
      (∀ t, (∀ f ∈ henselization (normValuation Ω) (adjoinParams (adjoinParams K₀ T) a), (Φ' t).g f = (FF t).g f) ∧ (∀ i, (Φ' t).g (b i) = b i) ∧
        ((FF t).HasGroupLaw → (Φ' t).HasGroupLaw)) ∧
      (∀ i, (τB i).IsTorusAction (adjoinParams K₀ T) b i ∧ (τB i).HasGroupLaw) ∧
      IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) b).val a 1 ∧ IsGaussTuple (normValuation Ω) K₀.val (Fin.append T b) (Fin.append (fun i => ‖T i‖₊) r) ∧
      Algebra.EssFiniteType k (adjoinParams (adjoinParams K₀ T) b) ∧ HasMonomialLocalUniformization (normValuation Ω) (adjoinParams (adjoinParams K₀ T) b) ∧ IsFull (normValuation Ω) (adjoinParams (adjoinParams K₀ T) b) ∧
      Algebra.EssFiniteType k (adjoinParams K₀ T) ∧ HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T) := by
  classical
  have hw := isGround_normValuation_of_isLargeExtension hB
  have hE0 : HasMonomialLocalUniformization (normValuation Ω) K₀ := extensionProperty_of_forall hMonomialLocalUnifEverywhere
  have hTorMonomialLocalUnif := hTorELU K₀ j T N a hEssFiniteType hAI hGa (fun i => let ⟨t, ht⟩ := hTor i; ⟨FF t, ht⟩)
  have hT0 : ∀ i, ‖T i‖₊ ≠ 0 := fun i => by simpa using hAI.ne_zero i
  have hTw0 := hasMonomialLocalUniformization_adjoinParams_of_isGaussTuple hw hDiv j K₀ T (fun i => ‖T i‖₊) hT0 hTorMonomialLocalUnif.1 hEssFiniteType hE0
  have hEFK : Algebra.EssFiniteType k (adjoinParams K₀ T) := hTw0.1
  have hEK : HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T) := hTorMonomialLocalUnif.2 hE0
  have htrKa := trdeg_adjoinParams_lt_of_trdeg_lt (trdeg_finite_of_isFull hFull) a
  have hth : ∀ l, 0 < (flows l).radius := fun l => (hAx hB (adjoinParams K₀ T) (flows l)).2.1 hFull hEK
  set r : Fin (m + 1) → ℝ≥0 := Fin.append (fun l => (flows l).radius) (fun _ : Fin 1 => (1 / 2 : ℝ≥0)) with hrdef
  have hr : ∀ i, 0 < r i ∧ r i < 1 := by
    intro i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · rw [hrdef, Fin.append_left]
      exact ⟨hth l, (min_le_left _ _).trans_lt (flows l).cap_lt⟩
    · rw [hrdef, Fin.append_right]
      exact ⟨by norm_num, by norm_num⟩
  obtain ⟨b, hb⟩ := hB.gauss (adjoinParams (adjoinParams K₀ T) a) htrKa (m + 1) r (fun i => (hr i).1)
  have hbK : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val b r := MonomialElements.isGaussTuple_of_le le_sup_left hb
  obtain ⟨hE1, -⟩ := hFE hB (adjoinParams K₀ T) N a hEFK hGa
  obtain ⟨hGaKb, hext, htor⟩ := hE1 (m + 1) b r (fun i => (hr i).1) hb
  choose Φf hΦf using hext
  choose τB hτB using fun i => htor i hN
  choose A1 hA1 using fun l => hFlowExtendsToGauss hB (adjoinParams K₀ T) (flows l) (m + 1) b r (fun i => ⟨(hr i).1, (hr i).2.le⟩) hbK
  have hTw := hasMonomialLocalUniformization_adjoinParams_of_isGaussTuple hw hDiv (m + 1) (adjoinParams K₀ T) b r (fun i => (hr i).1.ne') hbK hEFK hEK
  refine ⟨b, r, A1, fun t => Φf (FF t), τB, hb, hr, fun l => by rw [hrdef, Fin.append_left],
    by rw [hrdef, Fin.append_right], fun l => ⟨(hA1 l).1, (hA1 l).2.1, ?_⟩,
    fun t => ⟨(hΦf (FF t)).1, (hΦf (FF t)).2.1, (hΦf (FF t)).2.2.1⟩, hτB, hGaKb,
    CompatibleFamilies.isGaussTuple_append hTorMonomialLocalUnif.1 hbK, hTw.1, hTw.2.1, hTw.2.2 hFull, hEFK, hEK⟩
  exact SetLike.coe_injective (hA1 l).2.2.2.1

end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
