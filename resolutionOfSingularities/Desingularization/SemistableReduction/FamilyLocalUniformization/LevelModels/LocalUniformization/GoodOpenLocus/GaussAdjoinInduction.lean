import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.FlowCoefficientBoundsUnderAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyCast
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableInvariants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsStableChartAfterGaussAdjoin (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ)
    (St : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ j T N a n) (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (Ψ : Finset Ω)
    (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) : Prop :=
  ∃ (z : Fin St.m → Fin (j + s)) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u))
    (FF' : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (M ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a).val u c ∧
    C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ l (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) B → ((St.Ax l).Sg : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B →
      C.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range u))) ∧
    (∀ t, (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T, (FF' t).g f = (St.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a (FF' t).g) ∧
    (∀ (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u) a) i, Φ.IsTorusAction (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u i → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a Φ.g) ∧
    ∀ l, ‖Fin.append T u (z l)‖₊ ≤ (St.Ax l).cap ∧ ‖Fin.append T u (z l)‖₊ < (St.Ax l).radius * g ∧
      (St.markedTight l → z l = Fin.castAdd s (St.var l)) ∧
      ((∃ i ∈ St.V, z l = Fin.castAdd s i) ∨ ∃ i, z l = Fin.natAdd j i) ∧
      ∀ A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u), (St.Ax l).IsExtendedBy le_sup_left (Set.range u) A' →
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A' C (Fin.append T u (z l)) ∧ (‖Fin.append T u (z l)‖₊ < (St.Ax l).cap → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A' C (Fin.append T u (z l)))

end

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.exists_inductionOutputWitness_of_append (hCo : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.ExpansionCoeffUniqueOnAdjoin (k := k) (Ω := Ω)) (hCtr : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.CenterSubalgebraSupAdjoinEq (k := k) (Ω := Ω)) (hTorStab : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StableAtOfTorusComposite k Ω)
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
    ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0),
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.ExistsStableChartAfterGaussAdjoin k Ω K₀ j T N a n St M g A Ψ (1 + s) (Fin.append ![u₀] u) (Fin.append ![r₀] c) := by
  obtain ⟨s, u, c, z, C, FF', hc, hG, hDen, hSees, hSu, hAxDen, hFam, hTor, hAxes⟩ := h
  have hF := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_append_singleton_assoc K₀ T u₀ u
  have hu : ‖u₀‖₊ = r₀ := by
    have := hGu.1 0
    simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation] using this
  refine ⟨s, u, c, ?_⟩
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.ExistsStableChartAfterGaussAdjoin
  refine ⟨fun l => Fin.cast (Nat.add_assoc j 1 s) (z (ι l)),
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

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.trdeg_lt_of_essFiniteType {K : Type u} [Field K] [Algebra k K] (hK : Algebra.EssFiniteType k K) :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.inductionHypotheses_append_gaussVariable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    (hS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a) (hMonomialLocalUnif : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T))
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {Ψ : Finset Ω} (hC : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ)
    {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hGu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) M.val ![u₀] ![r₀])
    (ha' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])).val a 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ (Fin.append T ![u₀]) a ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.corank (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.corank (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ (Fin.append T ![u₀]) a (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {u₀}) Ψ := by
  have hw := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.isGround_of_isLargeExtension hB
  have hL' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ⊔ k⟮u₀⟯ := by rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_adjoinParams, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_singleton]
  have hLM : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ M := le_sup_left.trans hC.1
  have hGL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T).val ![u₀] ![r₀] := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le hLM hGu
  have hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsGaussVariable (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u₀ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussVariableOfTuple.isGaussVariable_of_isGaussTuple hr0 hGL
  have hEL : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) := hS.2.2.2.1.1
  have htr : Transcendental (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u₀ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u₀ hEL hG).1
  have hu1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω u₀ ≤ 1 := by
    have := hGL.1 0
    simp only [Matrix.cons_val_zero] at this
    rw [this]; exact hr1.le
  have hfin : Algebra.trdeg k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) < Cardinal.aleph0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.trdeg_lt_of_essFiniteType hEL
  refine ⟨⟨hS.1, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.algebraicIndependent_append_of_transcendental K₀ hS.2.1 htr, hS.2.2.1, ?_, ?_, hS.2.2.2.2.2.1, ha'⟩, ?_, ?_⟩
  · rw [hL']; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.isRankOneValuedFunctionField_sup_adjoin hB hS.2.2.2.1 u₀
  · rw [hL']
    exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.localUniformizationGaussExtension_of_isGround hw hDiv (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) u₀ hEL hG hMonomialLocalUnif).2 hS.2.2.2.2.1
  · rw [hL']; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.corank_sup_adjoin_eq_of_transcendental hfin htr (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.rationalRank_add_residueTrdeg_sup_of_isGaussVariable hB hEL hG)
  · refine ⟨?_, ?_, hC.2.2.1, ?_, fun ψ hψ => ⟨?_, (hC.2.2.2.2 ψ hψ).2⟩⟩
    · rw [hL']
      refine sup_le (sup_le (hLM.trans le_sup_left) le_sup_right) ?_
      exact (le_sup_right : adjoin k (Set.range a) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a).trans (hC.1.trans le_sup_left)
    · exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RankTranscendenceBounds.trdeg_sup_adjoin_le M u₀).trans_lt (Cardinal.add_lt_aleph0 hC.2.1 Cardinal.one_lt_aleph0)
    · rw [hL']; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.isAffineModel_sup_adjoin_of_le_one hB hC.2.2.2.1 hu1
    · rw [hL']; exact (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ⊔ k⟮u₀⟯) (hC.2.2.2.2 ψ hψ).1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
