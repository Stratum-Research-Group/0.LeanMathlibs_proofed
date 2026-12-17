import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationPointExtendingQ
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FirstPointsAndBalls
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding ExistsHenselizationPointExtendingQ existsHenselizationPointExtendingQ
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsHenselizationPoint_of_existsProductChart (hP1 : ExistsProductChart k Ω) (hChartPointsExtend : ChartPointsExtendToHenselization k Ω) (hHF : HenselianFunctionValuesMemHenselization k Ω) : ExistsHenselizationPoint (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S₂ hS₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hCS, -, -, hGa, -⟩ := id hH
  have : CompleteSpace Ω := hCS
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨ρ₀, h1, h2, hpt, hval⟩ := SecondChartPoint.exists_secondChart_point_extending_q Z hGK
  obtain ⟨C', hC', -⟩ := hP1 K X.C₂ N a hGK
  have hle : C'.R ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂]; rw [hC'] at hf; exact mem_localHenselization_of_mem _ _ f hf
  have hS₂' : (S₂ : Set Ω) = localHenselization (normValuation Ω) C'.R := by rw [hC', hS₂]
  let π : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := ρ₀.comp (Subalgebra.inclusion hC'.le)
  have hπ : IsCentredPoint C'.R ![] π := ⟨fun f => hpt.1 (Subalgebra.inclusion hC'.le f), fun i => Fin.elim0 i⟩
  obtain ⟨hex, -, hrep⟩ := hChartPointsExtend (adjoinParams K a) C' S₂ hle hS₂'
  obtain ⟨ρ, ⟨hρpt, hρe⟩, -⟩ := hex π hπ
  have key : ∀ (f : S₂) (hf : (f : Ω) ∈ productChartRing X.C₂ a), ρ f = ρ₀ ⟨f, hf⟩ := by
    intro f hf
    have hf' : (f : Ω) ∈ C'.R := by rw [hC']; exact hf
    have e : ρ (Subalgebra.inclusion hle ⟨f, hf'⟩) = ρ₀ (Subalgebra.inclusion hC'.le ⟨f, hf'⟩) := by
      rw [← AlgHom.comp_apply, hρe]; rfl
    have e1 : Subalgebra.inclusion hle ⟨f, hf'⟩ = f := Subtype.ext rfl
    have e2 : Subalgebra.inclusion hC'.le ⟨f, hf'⟩ = ⟨f, hf⟩ := Subtype.ext rfl
    rw [e1, e2] at e; exact e
  have hRa : ∀ c ∈ X.C₂.R, c ∈ productChartRing X.C₂ a := fun c hc => MonomialElements.chart_ring_le_productChartRing X.C₂ a hc
  refine ⟨ρ, ⟨fun f => hρpt.1 f, fun i f hf => ?_⟩, fun f f' hf hff' => ?_, fun i f' hf' => ?_, fun f => ?_⟩
  · have hm : (f : Ω) ∈ productChartRing X.C₂ a := by rw [hf]; exact hRa _ (X.C₂.x_mem i).1
    rw [key f hm]; exact hpt.2 i _ hf
  · have hm : (f' : Ω) ∈ productChartRing X.C₂ a := by rw [← hff']; exact hRa _ hf
    rw [key f' hm]
    have e : (⟨f', hm⟩ : productChartRing X.C₂ a) = Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨f, hf⟩ :=
      Subtype.ext hff'.symm
    rw [e, h1, SecondChartPoint.qOnChartRing_apply]
  · have hm : (f' : Ω) ∈ productChartRing X.C₂ a := by
      rw [hf']
      exact MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
    rw [key f' hm]; exact h2 i _ hf'
  · obtain ⟨F, z₀, -, hF, hFv⟩ := hrep f
    rw [← hFv ρ hρpt, hρe]
    obtain ⟨C'', hC'', -⟩ := hP1 Z.Qb.fieldRange Z.R₁ N a (MonomialElements.isGaussTuple_extensionEmbedding_fieldRange Z)
    have hvals : ∀ z : C'.R, (π : C'.R →+* Ω) z ∈ localHenselization (normValuation Ω) C''.R := fun z => by
      rw [hC'']; exact mem_localHenselization_of_mem _ _ _ (hval _)
    have hI : ∀ z ∈ Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1}, ‖(π : C'.R →+* Ω) z‖ < 1 :=
      fun z hz => (LocalHenselianPoints.isAdmissiblePoint_of_norm_le_one (π : C'.R →+* Ω) (fun f => (hpt.1 (Subalgebra.inclusion hC'.le f)).1)
        (fun f hf => (hpt.1 (Subalgebra.inclusion hC'.le f)).2 hf)).2 z hz
    have := (hHF (adjoinParams Z.Qb.fieldRange a) C'' C'.R _ F z₀ (π : C'.R →+* Ω) hF hvals hI).1
    rwa [hC''] at this

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
