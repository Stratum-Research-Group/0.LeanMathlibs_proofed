import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ClosureAdjoinParameters
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem exists_bounded_derivation_fieldRange_adjoin (hT : HenselianIsRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hb : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (D₂ : Derivation k (closureAdjoinParameters Y) Ω) (M : ℝ≥0) (hD₂ : ∀ g : closureAdjoinParameters Y, ‖D₂ g‖₊ ≤ M * ‖(g : Ω)‖₊)
    (lb : Fin m → Ω) (hlb : ∀ j, ‖lb j‖₊ ≤ M) :
    ∃ D : Derivation k Qb.fieldRange Ω,
      (∀ (g : Qb.fieldRange) (h : closureAdjoinParameters Y), (g : Ω) = h → (h : Ω) ∈ Y.Q.fieldRange → D g = D₂ h) ∧
      (∀ j (g : Qb.fieldRange), (g : Ω) = b j → D g = lb j * b j) ∧
      ∀ g : Qb.fieldRange, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  have hQE := fieldRange_embedding_le_closureAdjoinParameters hT Y
  let D₃ : Derivation k Y.Q.fieldRange Ω := restrictDerivation hQE D₂
  have hD₃ : ∀ f : Y.Q.fieldRange, ‖D₃ f‖₊ ≤ M * ‖(f : Ω)‖₊ := fun f => hD₂ _
  have hbQ : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val b r := MonomialElements.isGaussTuple_of_le le_sup_right hb
  obtain ⟨D₄, hD4Extends, hx4, hb4⟩ := exists_bounded_derivation_ext_adjoin_of_isGaussTuple hr hbQ D₃ M hD₃ lb hlb
  have hle : Qb.fieldRange ≤ adjoinParams Y.Q.fieldRange b := MonomialElements.fieldRange_le_adjoinParams Qb Y.Q hQ hQb
  refine ⟨restrictDerivation hle D₄, fun g h hgh hh => ?_, fun j g hg => ?_, fun g => ?_⟩
  · rw [restrictDerivation_apply, hD4Extends ⟨h, hh⟩ _ hgh]
    rfl
  · rw [restrictDerivation_apply, hx4 j _ hg]
  · rw [restrictDerivation_apply]
    exact hb4 _

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
