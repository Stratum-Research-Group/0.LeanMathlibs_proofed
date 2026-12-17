import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.TorusFamilies
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_gaussExtension_extending_flows [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : LargeField k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtendToGaussExtensions k Ω) (hFormalFlowExtendsToGauss : FormalFlowExtendsToGauss k Ω)
    (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (hEssFiniteType : Algebra.EssFiniteType k K₀)
    (hAI : AlgebraicIndependent K₀ T) (hLocalMonomAllEmbeddings : HasLocalMonomializationAtAllEmbeddings (normValuation Ω) K₀) (hFull : IsFullValuation (normValuation Ω) (adjoinTuple K₀ T))
    (N : ℕ) (a : Fin N → Ω) (hN : 0 < N) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1)
    (n : ℕ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a) (hTor : ∀ i, ∃ t, (FF t).IsTorus K₀ T i)
    (m : ℕ) (flows : Fin m → FormalFlow (adjoinTuple K₀ T)) :
    ∃ (b : Fin (m + 1) → Ω) (r : Fin (m + 1) → ℝ≥0) (A1 : Fin m → FormalFlow (adjoinTuple (adjoinTuple K₀ T) b))
      (Φ' : Fin n → IsometricFamily (adjoinTuple (adjoinTuple K₀ T) b) a) (τB : Fin (m + 1) → IsometricFamily (adjoinTuple (adjoinTuple K₀ T) b) a),
      IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val b r ∧ (∀ i, 0 < r i ∧ r i < 1) ∧
      (∀ l, r (Fin.castAdd 1 l) = (flows l).radius) ∧ r (Fin.natAdd m 0) = 1 / 2 ∧
      (∀ l, (flows l).ExtendsTo le_sup_left (Set.range b) (A1 l) ∧ (A1 l).radius = (flows l).radius ∧
        (A1 l).Sg = localizationAtCenterSubalgebra (normValuation Ω) ((flows l).Sg ⊔ Algebra.adjoin k (Set.range b))) ∧
      (∀ t, (∀ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a), (Φ' t).g f = (FF t).g f) ∧ (∀ i, (Φ' t).g (b i) = b i) ∧
        ((FF t).IsGroupLaw → (Φ' t).IsGroupLaw)) ∧
      (∀ i, (τB i).IsTorus (adjoinTuple K₀ T) b i ∧ (τB i).IsGroupLaw) ∧
      IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b).val a 1 ∧ IsGaussTuple (normValuation Ω) K₀.val (Fin.append T b) (Fin.append (fun i => ‖T i‖₊) r) ∧
      Algebra.EssFiniteType k (adjoinTuple (adjoinTuple K₀ T) b) ∧ HasLocalMonomialization (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b) ∧ IsFullValuation (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b) ∧
      Algebra.EssFiniteType k (adjoinTuple K₀ T) ∧ HasLocalMonomialization (normValuation Ω) (adjoinTuple K₀ T) := by
  classical
  have hw := normValuation_algebraMap_eq_one hB
  have hE0 : HasLocalMonomialization (normValuation Ω) K₀ := hasLocalMonomialization_of_allEmbeddings hLocalMonomAllEmbeddings
  have hTorusGauss := torusInvariantGaussAndLocalMonomialization_of_perfectBaseField hw K₀ j T N a hEssFiniteType hAI hGa (fun i => let ⟨t, ht⟩ := hTor i; ⟨FF t, ht⟩)
  have hT0 : ∀ i, ‖T i‖₊ ≠ 0 := fun i => by simpa using hAI.ne_zero i
  have hTw0 := hasLocalMonomialization_adjoinTuple_of_isGaussTuple hw j K₀ T (fun i => ‖T i‖₊) hT0 hTorusGauss.1 hEssFiniteType hE0
  have hEFK : Algebra.EssFiniteType k (adjoinTuple K₀ T) := hTw0.1
  have hEK : HasLocalMonomialization (normValuation Ω) (adjoinTuple K₀ T) := hTorusGauss.2 hE0
  have htrKa := trdeg_adjoinTuple_lt_alephZero (trdeg_lt_alephZero_of_isFullValuation hFull) a
  have hth : ∀ l, 0 < (flows l).radius := fun l => (hAx hB (adjoinTuple K₀ T) (flows l)).2.1 hFull hEK
  set r : Fin (m + 1) → ℝ≥0 := Fin.append (fun l => (flows l).radius) (fun _ : Fin 1 => (1 / 2 : ℝ≥0)) with hrdef
  have hr : ∀ i, 0 < r i ∧ r i < 1 := by
    intro i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · rw [hrdef, Fin.append_left]
      exact ⟨hth l, (min_le_left _ _).trans_lt (flows l).cap_lt⟩
    · rw [hrdef, Fin.append_right]
      exact ⟨by norm_num, by norm_num⟩
  obtain ⟨b, hb⟩ := hB.gauss (adjoinTuple (adjoinTuple K₀ T) a) htrKa (m + 1) r (fun i => (hr i).1)
  have hbK : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val b r := MonomialElements.isGaussTuple_of_le le_sup_left hb
  obtain ⟨hE1, -⟩ := hFE hB (adjoinTuple K₀ T) N a hEFK hGa
  obtain ⟨hGaKb, hext, htor⟩ := hE1 (m + 1) b r (fun i => (hr i).1) hb
  choose Φf hΦf using hext
  choose τB hτB using fun i => htor i hN
  choose A1 hA1 using fun l => hFormalFlowExtendsToGauss hB (adjoinTuple K₀ T) (flows l) (m + 1) b r (fun i => ⟨(hr i).1, (hr i).2.le⟩) hbK
  have hTw := hasLocalMonomialization_adjoinTuple_of_isGaussTuple hw (m + 1) (adjoinTuple K₀ T) b r (fun i => (hr i).1.ne') hbK hEFK hEK
  refine ⟨b, r, A1, fun t => Φf (FF t), τB, hb, hr, fun l => by rw [hrdef, Fin.append_left],
    by rw [hrdef, Fin.append_right], fun l => ⟨(hA1 l).1, (hA1 l).2.1, ?_⟩,
    fun t => ⟨(hΦf (FF t)).1, (hΦf (FF t)).2.1, (hΦf (FF t)).2.2.1⟩, hτB, hGaKb,
    ProductChartPushforward.isGaussTuple_append hTorusGauss.1 hbK, hTw.1, hTw.2.1, hTw.2.2 hFull, hEFK, hEK⟩
  exact SetLike.coe_injective (hA1 l).2.2.2.1

end ChartCast
end Desingularization.SemistableReduction.FormalFlows
