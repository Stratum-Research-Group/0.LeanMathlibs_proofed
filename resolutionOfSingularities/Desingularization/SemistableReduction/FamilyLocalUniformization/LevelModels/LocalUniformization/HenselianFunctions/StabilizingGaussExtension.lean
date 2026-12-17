import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.FlowCoefficientBoundsUnderAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasStabilizingGaussExtension_of_append_gaussVariable (hCo : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.ExpansionCoeffUniqueOnAdjoin (k := k) (Ω := Ω)) (hCtr : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.CenterSubalgebraSupAdjoinEq (k := k) (Ω := Ω)) (hTorStab : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StableAtOfTorusComposite k Ω)
    (hFamExt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions k Ω) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ j T N a n) (hN : 0 < N) {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    {M : IntermediateField k Ω} (hMa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a ≤ M) (hGu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) M.val ![u₀] ![r₀])
    (St' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m)
    (hFF : ∀ t, (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
      (St'.family (Fin.castAdd 2 t)).g u₀ = u₀)
    (hAx : ∀ l, St'.var (ι l) = Fin.castAdd 1 (St.var l) ∧ (St'.markedTight (ι l) ↔ St.markedTight l) ∧
      (St.Ax l).IsExtendedBy (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_le_adjoinParams_append K₀ T ![u₀]) (Set.range ![u₀]) (St'.Ax (ι l)) ∧
      (St'.Ax (ι l)).radius = (St.Ax l).radius ∧
      ((St'.Ax (ι l)).Sg : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((St.Ax l).Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![u₀])))
    (hV : ∀ i ∈ St'.V, (∃ i₀ ∈ St.V, i = Fin.castAdd 1 i₀) ∨ i = Fin.natAdd j 0)
    (ha' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])).val a 1)
    (hE' : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])))
    {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {Ψ : Finset Ω}
    (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasStabilizingGaussExtension k Ω K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2) St' (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {u₀})
      (insert u₀ Ψ)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasStabilizingGaussExtension k Ω K₀ j T N a n St M g A Ψ := by
  obtain ⟨s, u, c, z, C, FF', hc, hG, hDen, hSees, hSu, hAxDen, hFam, hTor, hAxes⟩ := h
  have hF := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_append_singleton_assoc K₀ T u₀ u
  have hu : ‖u₀‖₊ = r₀ := by
    have := hGu.1 0
    simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation] using this
  refine ⟨1 + s, Fin.append ![u₀] u, Fin.append ![r₀] c, fun l => Fin.cast (Nat.add_assoc j 1 s) (z (ι l)),
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast hF C, fun t => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast hF (FF' (Fin.castAdd 2 t)), ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isGaussTuple_append_of_isGaussTuple_sup hMa hGu hG, ?_, ?_, ?_, ?_,
    fun t => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_isStableUnder_of_append St St' hFF hF C FF' hFam t, ?_, fun l => ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Fin.append_left, Matrix.cons_val_fin_one]; exact ⟨hr0, hr1⟩
    · rw [Fin.append_right]; exact hc i
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasMonomialDenominatorsOver_chartCast_iff, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.sup_adjoin_singleton_sup_adjoin_eq_append]; exact hDen
  · intro ψ hψ; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isAdaptedMonomial_chartCast_iff]; exact hSees ψ (Finset.mem_insert_of_mem hψ)
  · intro i; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isAdaptedMonomial_chartCast_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Fin.append_left, Matrix.cons_val_fin_one]; exact hSees u₀ (Finset.mem_insert_self _ _)
    · rw [Fin.append_right]; exact hSu i
  · intro l B hBa hBs
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasMonomialDenominatorsOver_chartCast_iff]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasMonomialDenominatorsOver_axisRing_of_append hCtr hB hr1 hu C u (St.Ax l) (St'.Ax (ι l)) (hAx l).2.2.2.2 (hAxDen (ι l)) B hBa hBs
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isStableUnder_chartCast_of_isTorusAction_append hTorStab hFamExt hB hN St' hE' ha' (fun i => (hc i).1) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le le_sup_right hG) hF C FF'
      hFam hTor
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axis_bounds_and_flowCoeffs_of_append hCo St St' ι l (hAx l).1 (hAx l).2.1 (hAx l).2.2.1 (hAx l).2.2.2.1 hV hF C g (z (ι l))
      (hAxes (ι l))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
