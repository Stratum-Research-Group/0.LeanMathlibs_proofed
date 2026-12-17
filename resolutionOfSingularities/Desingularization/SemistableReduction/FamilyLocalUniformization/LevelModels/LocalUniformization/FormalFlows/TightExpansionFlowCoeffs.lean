import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.FormalFlows.ChartCast
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace IntegralFlowCoeffs

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flowCoeffsIntegral_of_isExtendedBy_of_tightExpansion (hTA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.RingAlphaBetaOfTightExpansion k Ω) (hCK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.PreservedByToricRefinementChain k Ω) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (K : IntermediateField k Ω) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow K) (N : ℕ) (a : Fin N → Ω) (z : Ω) (jp : Fin N)
    (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a) {s : ℕ} (u : Fin s → Ω) (r : Fin s → ℝ≥0) (C₀ C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K u))
    (Φ' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K u) a) (hch : Relation.ReflTransGen Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsToricRefinement C₀ C)
    (hGa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (hGu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val u r)
    (hAx : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsFlowFamily A z jp Φ) (hz : ‖z‖₊ = A.radius) (hfix : ∃ f : K, (f : Ω) = z ∧ A.τ f = PowerSeries.C f)
    (hzS : C₀.IsAdaptedMonomial z)
    (hW : ∃ (f : K) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : Ω)‖₊ ∧ C₀.IsMonomial (f : Ω) ∧
      C₀.IsMonomial (A.coeff e f))
    (hhens : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a), Φ'.g f = Φ.g f) (hΦu : ∀ i, Φ'.g (u i) = u i)
    (hst : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C₀ a Φ'.g)
    (hden : ∀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K B → (A.Sg : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B →
      C₀.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range u)))
    (hu : ∀ i, C₀.IsAdaptedMonomial (u i)) (hz1 : ‖z‖₊ < 1) :
    ∀ A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K u), A.IsExtendedBy le_sup_left (Set.range u) A' →
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A' C z ∧ (‖z‖₊ < A.cap → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A' C z) := by
  intro A' hA'
  have h1 := hTA hB K A N a z jp Φ u r C₀ Φ' hGa hr hGu hAx hz hfix hzS hW hhens hΦu hst hden hu A' hA'
  have hzR : z ∈ C₀.R := hzS.2.1 hz1.le
  have hz1' : ‖z‖ < 1 := by
    have : (‖z‖₊ : ℝ) < 1 := by exact_mod_cast hz1
    simpa using this
  have h2 := (hCK hB.ground _ C₀ C hch).2.2.2 A' z hzR hz1' h1.1
  exact ⟨h2.1, fun hc => h2.2 (h1.2 hc)⟩

theorem exists_isToricRefinement_flowCoeffsIntegral (hTo : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.ExistsToricRefinementRingAlphaBeta k Ω) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    (F : IntermediateField k Ω) (R₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F) (m : ℕ) (Ax : Fin m → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow F) (zz : Fin m → Ω)
    (Zs : Set Ω) (β : Fin m → Prop)
    (hSg : ∀ i, ((Ax i).Sg : Set Ω) ⊆ R₀.R)
    (hz : ∀ i, R₀.IsAdaptedMonomial (zz i)) (hz0 : ∀ i, zz i ≠ 0) (hz1 : ∀ i, ‖zz i‖₊ < 1)
    (hA₀ : ∀ i, ∃ A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F A₀ ∧ (A₀ : Set Ω) ⊆ (Ax i).Sg ∧ R₀.HasMonomialDenominatorsOver A₀)
    (hfix : ∀ i, ∀ y ∈ Zs, ∃ f : F, (f : Ω) = y ∧ (Ax i).τ f = PowerSeries.C f ∧ y ∈ R₀.R)
    (hM : ∀ i, ∀ zR : R₀.R, (zR : Ω) = zz i →
      (∀ π, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ < 1 →
        ∃ π', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) R₀.R R₀.x π' ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsFlowTranslate k Ω (Ax i) zR c Zs π π') ∧
      (β i → ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧
        ∀ π, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) →
          ¬ ∃ π', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) R₀.R R₀.x π' ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsFlowTranslate k Ω (Ax i) zR c Zs π π')) :
    ∃ C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F, Relation.ReflTransGen Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsToricRefinement R₀ C' ∧
      ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral (Ax i) C' (zz i) ∧ (β i → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff (Ax i) C' (zz i)) := by
  classical
  refine hTo hB F R₀ m Ax zz Zs β hSg (fun i => ⟨(hz i).2.1 (hz1 i).le, hz0 i, ?_, (hz i).1, (hz i).2.2 (hz1 i)⟩) hA₀ hfix
    (fun i zR hzR => (hM i zR hzR).1) (fun i hβ => ?_)
  · have : (‖zz i‖₊ : ℝ) < 1 := by exact_mod_cast hz1 i
    simpa using this
  · obtain ⟨S, hS1, hS⟩ := (hM i ⟨zz i, (hz i).2.1 (hz1 i).le⟩ rfl).2 hβ
    refine ⟨S, hS1, fun zR hzR π hπ c hc hcS => ?_⟩
    have : zR = ⟨zz i, (hz i).2.1 (hz1 i).le⟩ := Subtype.ext hzR
    subst this
    exact hS π hπ c hc hcS

end IntegralFlowCoeffs
end PushedValuationInduction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
