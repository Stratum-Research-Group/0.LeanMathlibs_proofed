import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def FlowExtendsToGaussExtension : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, 0 < r i ∧ r i ≤ 1) → IsGaussTuple (normValuation Ω) L.val b r →
  ∃ A' : FormalFlow (adjoinParams L b), A.IsExtendedBy le_sup_left (Set.range b) A' ∧ A'.radius = A.radius ∧ ((A'.lawc : Ω) = A.lawc) ∧ (A'.Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b)) ∧
    (∀ t, A.IsContractiveOnDisc t → (A'.IsTightAt t ↔ A.IsTightAt t)) ∧ ∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N) (Φ : ParameterFamily L a) (Φ' : ParameterFamily (adjoinParams L b) a),
      IsGaussTuple (normValuation Ω) (adjoinParams L b).val a 1 → IsFlowFamily A z j Φ → (∃ f : L, (f : Ω) = z) → ‖z‖ < 1 → (∀ f ∈ henselization (normValuation Ω) (adjoinParams L a), Φ'.g f = Φ.g f) →
      (∀ i, Φ'.g (b i) = b i) → IsFlowFamily A' z j Φ'

def FlowTransportsAlongEmbedding : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (Q : L →ₐ[k] Ω), (∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) →
  (∀ f' : L, (f' : Ω) ∈ A.Sg → ‖(f' : Ω)‖ < 1 → ‖Q f'‖ < 1) → ‖Q A.lawc‖ ≤ 1 →
  ∃ A' : FormalFlow Q.fieldRange, A.IsTransportAlong Q rfl A' ∧
    (∀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) L B → (A.Sg : Set Ω) = localizationAtCenter (normValuation Ω) B →
      (A'.Sg : Set Ω) = localizationAtCenter (normValuation Ω) ((B.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Q))) ∧ ∀ (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : ParameterFamily L a)
    (Φ₁ : ParameterFamily Q.fieldRange a) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω),
    IsFlowFamily A z' j Φ → (A.Sg : Set Ω) ⊆ S → (∀ f : L, (f : Ω) ∈ A.Sg → Φ.g f ∈ S) → (z' : Ω) ∈ S → ‖(z' : Ω)‖ < 1 →
    (∀ i, a i ∈ S) → (∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
      (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S) →
    (∀ s : S, ‖π s‖ ≤ 1) → (∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1) → (∀ i (s : S), (s : Ω) = a i → π s = a i) →
    (∀ (f : L) (s : S), (f : Ω) = s → π s = Q f) →
    (∀ (f : L) (s : S), (f : Ω) ∈ A.Sg → (s : Ω) = Φ.g f → Φ₁.g (Q f) = π s) →
    (∀ f : Q.fieldRange, (f : Ω) = Q z' → Φ₁.g f = f) →
    IsFlowFamily A' (Q z') j Φ₁

def FlowFamilyIsEntireLetter : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : ParameterFamily L a), IsGaussTuple (normValuation Ω) L.val a 1 → IsFlowFamily A z' j Φ →
  A.IsContractiveOnDisc ‖(z' : Ω)‖₊ → ‖(z' : Ω)‖ < 1 → ¬ A.IsTightAt ‖(z' : Ω)‖₊ → ∃ ℓ : EntireLetter k (restrictValuation (normValuation Ω) L) Ω 1, IsLetterOfFamily Φ j ℓ ∧
    ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : L), (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (ℓ.act P s f)

def StableAtOfTorusComposite : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω → ∀ (L : IntermediateField k Ω) (m : ℕ)
  (b : Fin m → Ω) (N : ℕ) (a : Fin N → Ω) (C : ValuationChart (normValuation Ω) (adjoinParams L b)), 0 < N → IsGaussTuple (normValuation Ω) (adjoinParams L b).val a 1 →
  (∀ i, ∃ Φ : ParameterFamily (adjoinParams L b) a, Φ.IsTorusAction L b i ∧ IsStableUnder C a Φ.g) →
  ∀ g : Ω ≃ₐ[k] Ω, IsNormPreservingTorusAction (L : Set Ω) (Set.range b) a g → (∀ f ∈ henselization (normValuation Ω) (adjoinParams (adjoinParams L b) a), g f ∈ henselization (normValuation Ω) (adjoinParams (adjoinParams L b) a)) →
    IsStableUnder C a g

def ExistsStartingFamilyForHahnGround : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ =>
  ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (jT : ℕ) (T : Fin jT → AbsorbingWords.RealHahnSeriesField κ), Algebra.EssFiniteType gr.Eb K₀ →
  IsGaussTuple (normValuation _) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ →
  ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), K = adjoinParams K₀ T → IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → IsFull (normValuation _) K →
  HasPositiveCorank (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (j₀ : Fin N), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ M : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ), adjoinParams K a ≤ M → Algebra.trdeg gr.Eb M < Cardinal.aleph0 →
  ∃ (u : AbsorbingWords.RealHahnSeriesField κ) (r : ℝ≥0), 0 < r ∧ r < 1 ∧ IsGaussTuple (normValuation _) M.val ![u] ![r] ∧ ∃ Φ : ParameterFamily (adjoinParams K ![u]) a,
    Nonempty (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingFamilyData Φ j₀) ∧ Φ.HasGroupLaw ∧ Φ.ActsTriviallyOnGraded ∧ Φ.g u = u ∧ ∀ i, Φ.g (T i) = T i

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
