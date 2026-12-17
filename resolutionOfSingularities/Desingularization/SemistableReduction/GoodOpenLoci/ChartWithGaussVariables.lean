import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FormalFlows
import Desingularization.SemistableReduction.StableCharts.CoordinateLineChartConditions
import Desingularization.SemistableReduction.StableCharts.FamilyOfEquality
import Desingularization.SemistableReduction.StableCharts.FlowStabilizationInduction
import Desingularization.SemistableReduction.StableCharts.CorankSupAdjoin
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsChartWithGaussVariables (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ)
    (St : FormalFlowConfiguration K₀ j T N a n) (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra k Ω) (Ψ : Finset Ω)
    (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) : Prop :=
  ∃ (z : Fin St.m → Fin (j + s)) (C : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) u))
    (FF' : Fin n → IsometricFamily (adjoinTuple (adjoinTuple K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val u c ∧
    C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ l (B : Subalgebra k Ω), IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B →
      C.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin k (Set.range u))) ∧
    (∀ t, (∀ f ∈ adjoinTuple K₀ T, (FF' t).g f = (St.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ StableAt C a (FF' t).g) ∧
    (∀ (Φ : IsometricFamily (adjoinTuple (adjoinTuple K₀ T) u) a) i, Φ.IsTorus (adjoinTuple K₀ T) u i → StableAt C a Φ.g) ∧
    ∀ l, ‖Fin.append T u (z l)‖₊ ≤ (St.Ax l).cap ∧ ‖Fin.append T u (z l)‖₊ < (St.Ax l).radius * g ∧
      (St.isPinned l → z l = Fin.castAdd s (St.var l)) ∧
      ((∃ i ∈ St.V, z l = Fin.castAdd s i) ∨ ∃ i, z l = Fin.natAdd j i) ∧
      ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ T) u), (St.Ax l).ExtendsTo le_sup_left (Set.range u) A' →
        ScaledCoeffsInChart A' C (Fin.append T u (z l)) ∧ (‖Fin.append T u (z l)‖₊ < (St.Ax l).cap → HasUnitScaledCoeff A' C (Fin.append T u (z l)))

end

namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem exists_witnessed_output_of_append (hCo : TranslationCoeffsDeterminedByAdjoin (k := k) (Ω := Ω)) (hCtr : LocalizationAtCenterSupAdjoinEq (k := k) (Ω := Ω)) (hTorStab : StableAtOfTorusComposite k Ω)
    (hFamExt : FamiliesExtendToGaussExtensions k Ω) [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FormalFlowConfiguration K₀ j T N a n) (hN : 0 < N) {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    {M : IntermediateField k Ω} (hMa : adjoinTuple (adjoinTuple K₀ T) a ≤ M) (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀])
    (St' : FormalFlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m)
    (hFF : ∀ t, (∀ f ∈ adjoinTuple K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
      (St'.family (Fin.castAdd 2 t)).g u₀ = u₀)
    (hAx : ∀ l, St'.var (ι l) = Fin.castAdd 1 (St.var l) ∧ (St'.isPinned (ι l) ↔ St.isPinned l) ∧
      (St.Ax l).ExtendsTo (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (Set.range ![u₀]) (St'.Ax (ι l)) ∧
      (St'.Ax (ι l)).radius = (St.Ax l).radius ∧
      ((St'.Ax (ι l)).Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) ((St.Ax l).Sg ⊔ Algebra.adjoin k (Set.range ![u₀])))
    (hV : ∀ i ∈ St'.V, (∃ i₀ ∈ St.V, i = Fin.castAdd 1 i₀) ∨ i = Fin.natAdd j 0)
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1)
    (hE' : Algebra.EssFiniteType k (adjoinTuple K₀ (Fin.append T ![u₀])))
    {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω}
    (h : FlowStabilizationConclusion k Ω K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2) St' (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin k {u₀})
      (insert u₀ Ψ)) :
    ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0),
      ExistsChartWithGaussVariables k Ω K₀ j T N a n St M g A Ψ (1 + s) (Fin.append ![u₀] u) (Fin.append ![r₀] c) := by
  obtain ⟨s, u, c, z, C, FF', hc, hG, hDen, hSees, hSu, hAxDen, hFam, hTor, hAxes⟩ := h
  have hF := adjoinTuple_adjoinTuple_append_single K₀ T u₀ u
  have hu : ‖u₀‖₊ = r₀ := by
    have := hGu.1 0
    simpa [normValuation] using this
  refine ⟨s, u, c, ?_⟩
  unfold ExistsChartWithGaussVariables
  refine ⟨fun l => Fin.cast (Nat.add_assoc j 1 s) (z (ι l)),
    chartOfEq hF C, fun t => familyOfEq hF (FF' (Fin.castAdd 2 t)), ?_, isGaussTuple_append_single hMa hGu hG, ?_, ?_, ?_, ?_,
    fun t => familyOfEq_castAdd_fixes_and_stableAt St St' hFF hF C FF' hFam t, ?_, fun l => ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Fin.append_left, Matrix.cons_val_fin_one]; exact ⟨hr0, hr1⟩
    · rw [Fin.append_right]; exact hc i
  · rw [chartOfEq_hasMonomialDenominatorsOver, ← sup_adjoin_append_single]; exact hDen
  · intro ψ hψ; rw [chartOfEq_isAdaptedMonomial]; exact hSees ψ (Finset.mem_insert_of_mem hψ)
  · intro i; rw [chartOfEq_isAdaptedMonomial]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Fin.append_left, Matrix.cons_val_fin_one]; exact hSees u₀ (Finset.mem_insert_self _ _)
    · rw [Fin.append_right]; exact hSu i
  · intro l B hBa hBs
    rw [chartOfEq_hasMonomialDenominatorsOver]
    exact hasMonomialDenominatorsOver_localSubalgebra_append hCtr hB hr1 hu C u (St.Ax l) (St'.Ax (ι l)) (hAx l).2.2.2.2 (hAxDen (ι l)) B hBa hBs
  · exact stableAt_chartOfEq_of_isTorus hTorStab hFamExt hB hN St' hE' ha' (fun i => (hc i).1) (MonomialElements.isGaussTuple_of_le le_sup_right hG) hF C FF'
      hFam hTor
  · exact axisConditions_chartOfEq_of_append_singleton hCo St St' ι l (hAx l).1 (hAx l).2.1 (hAx l).2.2.1 (hAx l).2.2.2.1 hV hF C g (z (ι l))
      (hAxes (ι l))

theorem trdeg_lt_omega_of_essFiniteType {K : Type u} [Field K] [Algebra k K] (hK : Algebra.EssFiniteType k K) :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

theorem inductionDatumCondition_append_and_corank_eq [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    (hS : InductionDatumCondition K₀ T a) (hHasLocalMonomialization : HasLocalMonomialization (normValuation Ω) (adjoinTuple K₀ T))
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω} (hC : AmbientDataCondition K₀ T a M g A Ψ)
    {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀])
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1) :
    InductionDatumCondition K₀ (Fin.append T ![u₀]) a ∧ corank (adjoinTuple K₀ (Fin.append T ![u₀])) = corank (adjoinTuple K₀ T) ∧
      AmbientDataCondition K₀ (Fin.append T ![u₀]) a (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin k {u₀}) Ψ := by
  have hw := AdjoinCorank.normValuation_algebraMap_eq_one_of_largeField hB
  have hL' : adjoinTuple K₀ (Fin.append T ![u₀]) = adjoinTuple K₀ T ⊔ k⟮u₀⟯ := by rw [← adjoinTuple_adjoinTuple, adjoinTuple_single]
  have hLM : adjoinTuple K₀ T ≤ M := le_sup_left.trans hC.1
  have hGL : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val ![u₀] ![r₀] := MonomialElements.isGaussTuple_of_le hLM hGu
  have hG : IsGaussVariable (normValuation Ω) (adjoinTuple K₀ T) u₀ := GaussVariable.isGaussVariable_of_isGaussTuple hr0 hGL
  have hEL : Algebra.EssFiniteType k (adjoinTuple K₀ T) := hS.2.2.2.1.1
  have htr : Transcendental (adjoinTuple K₀ T) u₀ := (Desingularization.SemistableReduction.Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw (adjoinTuple K₀ T) u₀ hEL hG).1
  have hu1 : normValuation Ω u₀ ≤ 1 := by
    have := hGL.1 0
    simp only [Matrix.cons_val_zero] at this
    rw [this]; exact hr1.le
  have hfin : Algebra.trdeg k (adjoinTuple K₀ T) < Cardinal.aleph0 := trdeg_lt_omega_of_essFiniteType hEL
  refine ⟨⟨hS.1, AdjoinCorank.algebraicIndependent_append_single K₀ hS.2.1 htr, hS.2.2.1, ?_, ?_, hS.2.2.2.2.2.1, ha'⟩, ?_, ?_⟩
  · rw [hL']; exact AdjoinCorank.isRankOneFunctionFieldValuation_sup_adjoin hB hS.2.2.2.1 u₀
  · rw [hL']
    exact (Desingularization.SemistableReduction.Charts.TrivialOnBase.localMonomializationGaussExtension_of_isTrivialOnBase hw (adjoinTuple K₀ T) u₀ hEL hG hHasLocalMonomialization).2 hS.2.2.2.2.1
  · rw [hL']; exact AdjoinCorank.corank_sup_adjoin_eq hfin htr (AdjoinCorank.rationalRank_add_residueTrdeg_sup_adjoin hB hEL hG)
  · refine ⟨?_, ?_, hC.2.2.1, ?_, fun ψ hψ => ⟨?_, (hC.2.2.2.2 ψ hψ).2⟩⟩
    · rw [hL']
      refine sup_le (sup_le (hLM.trans le_sup_left) le_sup_right) ?_
      exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple (adjoinTuple K₀ T) a).trans (hC.1.trans le_sup_left)
    · exact (Desingularization.SemistableReduction.Charts.TranscendenceDegreeBounds.trdeg_sup_adjoin_le_add_one M u₀).trans_lt (Cardinal.add_lt_aleph0 hC.2.1 Cardinal.one_lt_aleph0)
    · rw [hL']; exact AdjoinCorank.isAffineModel_sup_adjoin hB hC.2.2.2.1 hu1
    · rw [hL']; exact (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple K₀ T ⊔ k⟮u₀⟯) (hC.2.2.2.2 ψ hψ).1

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
