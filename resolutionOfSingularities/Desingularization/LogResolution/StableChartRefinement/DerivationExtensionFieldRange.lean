import Desingularization.LogResolution.StableChartRefinement.ClosureAdjoinParameters
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem exists_derivation_fieldRange_extend_of_isGaussTuple (hT : PresentedFunctionTateExpansion.{u}) (Y : PushedValuation X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (D₂ : Derivation k (closureAdjoinParameters Y) Ω) (M : ℝ≥0) (hD₂ : ∀ g : closureAdjoinParameters Y, ‖D₂ g‖₊ ≤ M * ‖(g : Ω)‖₊)
    (lb : Fin m → Ω) (hlb : ∀ j, ‖lb j‖₊ ≤ M) :
    ∃ D : Derivation k Qb.fieldRange Ω,
      (∀ (g : Qb.fieldRange) (h : closureAdjoinParameters Y), (g : Ω) = h → (h : Ω) ∈ Y.Q.fieldRange → D g = D₂ h) ∧
      (∀ j (g : Qb.fieldRange), (g : Ω) = b j → D g = lb j * b j) ∧
      ∀ g : Qb.fieldRange, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  have hQE := fieldRange_embedding_le_closureAdjoinParameters hT Y
  let D₃ : Derivation k Y.Q.fieldRange Ω := derivationRestrict hQE D₂
  have hD₃ : ∀ f : Y.Q.fieldRange, ‖D₃ f‖₊ ≤ M * ‖(f : Ω)‖₊ := fun f => hD₂ _
  have hbQ : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val b r := LogNormalizer.isGaussTuple_mono le_sup_right hb
  obtain ⟨D₄, hDerivExtends, hx4, hb4⟩ := exists_derivation_adjoinTuple_extend_of_isGaussTuple hr hbQ D₃ M hD₃ lb hlb
  have hle : Qb.fieldRange ≤ adjoinTuple Y.Q.fieldRange b := LogNormalizer.fieldRange_le_adjoinTuple Qb Y.Q hQ hQb
  refine ⟨derivationRestrict hle D₄, fun g h hgh hh => ?_, fun j g hg => ?_, fun g => ?_⟩
  · rw [derivationRestrict_apply, hDerivExtends ⟨h, hh⟩ _ hgh]
    rfl
  · rw [derivationRestrict_apply, hx4 j _ hg]
  · rw [derivationRestrict_apply]
    exact hb4 _

end Desingularization.LogResolution.PushedBall.DerivationExtension
