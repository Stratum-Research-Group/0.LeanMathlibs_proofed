import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.EqualizerIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.RequiredChartElements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.SupAdjoinComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussExtensionOfFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FieldRangeRestrict
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendentalAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace GaussBaseField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isAdaptedMonomial_cast_iff {L L' : IntermediateField k Ω} (h : L = L') (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (ψ : Ω) :
    (h ▸ C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  subst h
  exact Iff.rfl

theorem isStable_cast_iff {L L' : IntermediateField k Ω} (h : L = L') (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) {N : ℕ} (a : Fin N → Ω)
    (g : Ω ≃ₐ[k] Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable (h ▸ C) a g ↔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable C a g := by
  subst h
  exact Iff.rfl

theorem trdeg_sup_adjoinParams_lt_alephZero {M₀ F L : IntermediateField k Ω} (hM : Algebra.trdeg k M₀ < Cardinal.aleph0)
    (hF : Algebra.EssFiniteType k F) (hL : Algebra.EssFiniteType k L) {N e : ℕ} (a : Fin N → Ω) (x : Fin e → Ω) :
    Algebra.trdeg k (M₀ ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F a) x ⊔ L : IntermediateField k Ω) < Cardinal.aleph0 := by
  have e1 : (M₀ ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F a) x : IntermediateField k Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (M₀ ⊔ F) a) x := by
    simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams, sup_assoc]
  rw [e1]
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.trdeg_sup_finite_of_fg _ L ?_ (IntermediateField.essFiniteType_iff.1 hL)
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.trdeg_adjoinParams_lt_of_trdeg_lt
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.trdeg_sup_finite_of_fg M₀ F hM (IntermediateField.essFiniteType_iff.1 hF)) a) x

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

noncomputable def mkOfChartData (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) {m : ℕ} (bZ : Fin m → Ω) (rZ : Fin m → ℝ≥0) (hr : ∀ i, 0 < rZ i ∧ rZ i < 1)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val bZ rZ)
    (Qb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) bZ →ₐ[k] Ω)
    (hQ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) bZ), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) bZ), (f' : Ω) = bZ i → Qb f' = bZ i)
    (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K A ∧ (X.C₁.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A)
    {L' : IntermediateField k Ω} (hF : L' = Qb.fieldRange) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L')
    (den : C.HasMonomialDenominatorsOver (((A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range bZ))).comap ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) bZ).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Qb)))
    (mono : C.IsMonomial Y.u ∧ ∀ i, C.IsMonomial (bZ i))
    (above : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) bZ, (f : Ω) ∈ X.C₃.R → Qb f ∈ C.R ∧ (‖(f : Ω)‖ < 1 → C.IsGroundMaximalIdealMultiple (Qb f)) ∧
      (X.C₃.IsMonomial (f : Ω) → C.IsMonomial (Qb f)))
    (nu : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) bZ, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → C.IsGroundMaximalIdealMultiple (Qb f)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y where
  m := m
  b := bZ
  r := rZ
  r_mem := hr
  gauss := hG
  Qb := Qb
  Qb_Q := hQ
  Qb_b := hQb
  A₁ := A
  hA₁ := hA
  R₁ := hF ▸ C
  den := by subst hF; exact den
  mono := by subst hF; exact mono
  above := by subst hF; exact above
  nu := by subst hF; exact nu

end GaussBaseField
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
