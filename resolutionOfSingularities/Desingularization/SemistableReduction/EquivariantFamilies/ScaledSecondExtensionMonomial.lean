import Desingularization.SemistableReduction.StableCharts.ResidueIndependenceAndRegularParameters
import Desingularization.SemistableReduction.EquivariantFamilies.ScaledSecondExtension
import Desingularization.SemistableReduction.StableCharts.LogNormalizer
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem apply_eq_scaledSecondExtension {Z : LaterGaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    (h : IsSpecializationMap Z j c ϑ) (b : chartSubring X.C₁) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    ϑ f = SecondExtensionExpansion.scaledSecondExtension Y (polynomialConstants Z j c) b := by
  rw [h.1 (restrictPoint K.val (chartSubring X.C₂)) (fun _ => rfl) b f hf]
  rfl

theorem norm_secondNormalizer_mul_div_parameter_le_one (Y : PushedValuation X) (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∀ i, ‖((X.ν₂ : K) : Ω) * (w i / Y.u)‖ ≤ 1 := fun i => by
  have e : ((X.ν₂ : K) : Ω) * (w i / Y.u) = w i * SecondExtensionExpansion.secondNormalizerRatio Y := by
    simp only [SecondExtensionExpansion.secondNormalizerRatio]; ring
  rw [e, norm_mul]
  exact mul_le_one₀ (hw i) (norm_nonneg _) (SecondExtensionExpansion.norm_secondNormalizerRatio_le_one Y)

theorem norm_scaledSecondExtension_sub_lt_one [CompleteSpace Ω] (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : chartSubring X.C₁) : ‖SecondExtensionExpansion.scaledSecondExtension Y w b - ((b : K) : Ω)‖ < 1 := by
  have hf := (X.h₂ true).hf b (SecondExtensionExpansion.toSecondChart X b) rfl
  have key := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hf _ (PushedEmbedding.isAdmissible_evalPoint_restrictPoint X.C₂ (norm_secondNormalizer_mul_div_parameter_le_one Y w hw))).1
  simpa [SecondExtensionExpansion.scaledSecondExtension, Desingularization.HenselianFunctions.evalPoint, PushedEmbedding.restrictPoint_apply, SecondExtensionExpansion.toSecondChart] using key

theorem exists_scaledSecondExtension_eq_mul_of_isMonomial [CompleteSpace Ω] (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : chartSubring X.C₁) (hb : X.C₁.IsMonomial ((b : K) : Ω)) :
    ∃ y : Ω, ‖y - 1‖ < 1 ∧ SecondExtensionExpansion.scaledSecondExtension Y w b = ((b : K) : Ω) * y := by
  obtain ⟨y, hy, hT⟩ := (X.h₂ true).unit b (SecondExtensionExpansion.toSecondChart X b) rfl hb
  have hadm := PushedEmbedding.isAdmissible_evalPoint_restrictPoint X.C₂ (norm_secondNormalizer_mul_div_parameter_le_one Y w hw)
  refine ⟨y _, by simpa using (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1, ?_⟩
  simp only [SecondExtensionExpansion.scaledSecondExtension]
  rw [hT _ hadm]
  simp [Desingularization.HenselianFunctions.evalPoint, PushedEmbedding.restrictPoint_apply, SecondExtensionExpansion.toSecondChart]

end Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
