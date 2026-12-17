import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.CoordinateLineChartConditions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem flowStabilizationConclusion_of_append_singleton (hCo : TranslationCoeffsDeterminedByAdjoin (k := k) (Ω := Ω)) (hCtr : LocalizationAtCenterSupAdjoinEq (k := k) (Ω := Ω)) (hTorStab : StableAtOfTorusComposite k Ω)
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
    FlowStabilizationConclusion k Ω K₀ j T N a n St M g A Ψ := by
  obtain ⟨s, u, c, z, C, FF', hc, hG, hDen, hSees, hSu, hAxDen, hFam, hTor, hAxes⟩ := h
  have hF := adjoinTuple_adjoinTuple_append_single K₀ T u₀ u
  have hu : ‖u₀‖₊ = r₀ := by
    have := hGu.1 0
    simpa [normValuation] using this
  refine ⟨1 + s, Fin.append ![u₀] u, Fin.append ![r₀] c, fun l => Fin.cast (Nat.add_assoc j 1 s) (z (ι l)),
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

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
