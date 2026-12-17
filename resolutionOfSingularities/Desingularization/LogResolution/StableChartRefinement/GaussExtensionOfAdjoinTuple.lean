import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
import Desingularization.LogResolution.StableChartRefinement.CorankZeroToricRefinement
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_gaussExtension_adjoinTuple [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : IsLargeHahnField k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtend k Ω) (hFormalFlowExtendsToGauss : FlowExtendsToGaussExtension k Ω)
    (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (hEssFiniteType : IsSmallFiniteTypeOverGround κg K₀)
    (hAI : AlgebraicIndependent K₀ T) (hLocalMonomAllEmbeddings : HasLocalMonomializationAtThick κg (normValuation Ω) K₀) (hFull : IsFull (normValuation Ω) (adjoinTuple K₀ T))
    (N : ℕ) (a : Fin N → Ω) (hN : 0 < N) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1)
    (n : ℕ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a) (hTor : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i)
    (m : ℕ) (flows : Fin m → FormalFlow (adjoinTuple K₀ T)) (hFlowsAffine : ∀ l, (flows l).IsAffineOver κg) :
    ∃ (b : Fin (m + 1) → Ω) (r : Fin (m + 1) → ℝ≥0) (A1 : Fin m → FormalFlow (adjoinTuple (adjoinTuple K₀ T) b))
      (Φ' : Fin n → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) b) a) (τB : Fin (m + 1) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) b) a),
      IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val b r ∧ (∀ i, 0 < r i ∧ r i < 1) ∧
      (∀ l, r (Fin.castAdd 1 l) = (flows l).radius) ∧ r (Fin.natAdd m 0) = 1 / 2 ∧
      (∀ l, (flows l).IsExtensionTo le_sup_left (Set.range b) (A1 l) ∧ (A1 l).radius = (flows l).radius ∧
        (A1 l).Sg = centerSubalgebra (normValuation Ω) ((flows l).Sg ⊔ Algebra.adjoin k (Set.range b)) ∧ (A1 l).IsAffineOver κg) ∧
      (∀ t, (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a), (Φ' t).g f = (FF t).g f) ∧ (∀ i, (Φ' t).g (b i) = b i) ∧
        ((FF t).HasGroupLaw → (Φ' t).HasGroupLaw)) ∧
      (∀ i, (τB i).IsTorusAction (adjoinTuple K₀ T) b i ∧ (τB i).HasGroupLaw) ∧
      IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b).val a 1 ∧ IsGaussTuple (normValuation Ω) K₀.val (Fin.append T b) (Fin.append (fun i => ‖T i‖₊) r) ∧
      IsSmallFiniteTypeOverGround κg (adjoinTuple (adjoinTuple K₀ T) b) ∧ HasLocalMonomialization κg (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b) ∧ IsFull (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b) ∧
      IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T) ∧ HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K₀ T) := by
  classical
  have hw := normValuation_algebraMap_eq_one hB
  have hTorusGauss := torusInvariant_isGaussExtension hw κg K₀ j T N a hEssFiniteType hAI hGa (fun i => let ⟨t, ht⟩ := hTor i; ⟨FF t, ht⟩)
  have hT0 : ∀ i, ‖T i‖₊ ≠ 0 := fun i => by simpa using hAI.ne_zero i
  have hF0 : IsFull (normValuation Ω) K₀ := (isFull_iff_isFull_adjoinTuple hEssFiniteType.1 (fun i => pos_iff_ne_zero.2 (hT0 i)) hTorusGauss.1).2 hFull
  have hE0 : HasLocalMonomialization κg (normValuation Ω) K₀ :=
    of_forall_of_full_of_mem (fun c hc => StabilizingChartTheoremCorankZero.mem_of_isAffineModel hEssFiniteType.1.choose_spec (hEssFiniteType.1.choose_spec.1.1 c hc)) hF0 hLocalMonomAllEmbeddings
  have hTw0 := isSmallFiniteTypeOverGround_adjoinTuple_of_isGaussTuple hw j K₀ T (fun i => ‖T i‖₊) hT0 hTorusGauss.1 hEssFiniteType hE0
  have hEFK : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T) := hTw0.1
  have hEK : HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K₀ T) := hTorusGauss.2 hE0
  have htrKa := trdeg_adjoinTuple_lt hEFK.2 a
  have hth : ∀ l, 0 < (flows l).radius := fun l => (hAx κg hB (adjoinTuple K₀ T) (flows l) (hFlowsAffine l) hEFK.2).2.1 hFull hEK
  set r : Fin (m + 1) → ℝ≥0 := Fin.append (fun l => (flows l).radius) (fun _ : Fin 1 => (1 / 2 : ℝ≥0)) with hrdef
  have hr : ∀ i, 0 < r i ∧ r i < 1 := by
    intro i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · rw [hrdef, Fin.append_left]
      exact ⟨hth l, (min_le_left _ _).trans_lt (flows l).cap_lt⟩
    · rw [hrdef, Fin.append_right]
      exact ⟨by norm_num, by norm_num⟩
  obtain ⟨b, hb⟩ := hB.gauss (adjoinTuple (adjoinTuple K₀ T) a) htrKa (m + 1) r (fun i => (hr i).1)
  have hbK : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val b r := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isGaussTuple_mono le_sup_left hb
  obtain ⟨hE1, -⟩ := hFE κg hB (adjoinTuple K₀ T) N a hEFK hGa
  obtain ⟨hGaKb, hext, htor⟩ := hE1 (m + 1) b r (fun i => (hr i).1) hb
  choose Φf hΦf using hext
  choose τB hτB using fun i => htor i hN
  choose A1 hA1 using fun l => hFormalFlowExtendsToGauss κg hB (adjoinTuple K₀ T) (flows l) (m + 1) b r (fun i => ⟨(hr i).1, (hr i).2.le⟩) hbK
  have hTw := isSmallFiniteTypeOverGround_adjoinTuple_of_isGaussTuple hw (m + 1) (adjoinTuple K₀ T) b r (fun i => (hr i).1.ne') hbK hEFK hEK
  refine ⟨b, r, A1, fun t => Φf (FF t), τB, hb, hr, fun l => by rw [hrdef, Fin.append_left],
    by rw [hrdef, Fin.append_right], fun l => ⟨(hA1 l).1, (hA1 l).2.1, ?_, (hA1 l).2.2.2.2.1 κg (hFlowsAffine l)⟩,
    fun t => ⟨(hΦf (FF t)).1, (hΦf (FF t)).2.1, (hΦf (FF t)).2.2.1⟩, hτB, hGaKb,
    PushedFamilies.isGaussTuple_append hTorusGauss.1 hbK, hTw.1, hTw.2.1, hTw.2.2 hFull, hEFK, hEK⟩
  exact SetLike.coe_injective (hA1 l).2.2.2.1

end ChartCast
end Desingularization.LogResolution.PushedBall
