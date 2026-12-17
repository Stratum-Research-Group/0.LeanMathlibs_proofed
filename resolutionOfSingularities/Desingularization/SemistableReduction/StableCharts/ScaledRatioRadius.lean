import Desingularization.SemistableReduction.StableCharts.KaehlerCoordinateExpansion
import Desingularization.SemistableReduction.StableCharts.NullSeriesValueProducts
import Desingularization.SemistableReduction.StableCharts.DominantTermNearness
import Desingularization.SemistableReduction.StableCharts.ExtraVariablesGaussTuple
import Desingularization.SemistableReduction.StableCharts.LogNormalizer
import Desingularization.SemistableReduction.StableCharts.ImageOfBase
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

noncomputable def scaledRatio (Y : PushedEmbedding X) : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)

noncomputable def radius (Y : PushedEmbedding X) : ℝ≥0 := Y.ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊

theorem isGaussTuple_parameter_pushVariables (Y : PushedEmbedding X) : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
  have h3 : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append (Fin.append ![Y.u] Y.s') Y.c)
      (Fin.append (Fin.append ![Y.ru] 1) 1) := by
    have := isGaussTuple_comp_injective Y.gauss (Fin.cast_injective (Nat.add_assoc 1 X.e X.e))
    rw [Fin.append_assoc, Fin.append_assoc, ProductChartPushforward.append_one_one]
    exact this
  have h5 : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
    have := isGaussTuple_comp_injective h3 (Fin.castAdd_injective _ X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  exact MonomialElements.isGaussTuple_of_le le_sup_left h5

theorem nnnorm_parameter (Y : PushedEmbedding X) : ‖Y.u‖₊ = Y.ru := (ProductChartPushforward.nnnorm_pushedEmbedding_variables Y).1

theorem nnnorm_fourthNormalizer_lt_parameterNorm (Y : PushedEmbedding X) : ‖((X.ν₄ : K) : Ω)‖₊ < Y.ru := by
  by_contra hcon
  push Not at hcon
  have : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hcon X.ρ.2
  exact absurd (lt_of_lt_of_le Y.ru_gt (this.trans X.ν_le.2.2)) (lt_irrefl _)

theorem radius_pos (Y : PushedEmbedding X) : 0 < radius Y := mul_pos (inv_pos.2 Y.ru_pos) (nnnorm_pos.2 (PushedEmbedding.fourthNormalizer_ne_zero X))

theorem radius_le_one (Y : PushedEmbedding X) : radius Y ≤ 1 := by
  unfold radius
  rw [inv_mul_le_iff₀ Y.ru_pos, mul_one]
  exact (nnnorm_fourthNormalizer_lt_parameterNorm Y).le

theorem isGaussTuple_scaledRatio (Y : PushedEmbedding X) : IsGaussTuple (normValuation Ω) K.val (scaledRatio Y) (fun _ => radius Y) := by
  have h1 := isGaussTuple_sup_adjoin_of_append (isGaussTuple_parameter_pushVariables Y)
  have hu : Y.u ∈ K ⊔ adjoin k (range ![Y.u]) := mem_sup_adjoin_range_self K ![Y.u] 0
  have h2 := ProductChartPushforward.ThetaPushExtension.isGaussTuple_mul h1 (fun _ => (⟨Y.u, hu⟩ : (K ⊔ adjoin k (range ![Y.u]) : IntermediateField k Ω))⁻¹)
  have h3 := MonomialElements.isGaussTuple_of_le le_sup_left h2
  have h4 := ProductChartPushforward.ThetaPushExtension.isGaussTuple_mul h3 (fun _ => (X.ν₄ : K))
  convert h4 using 1
  · funext i; simp [scaledRatio, div_eq_mul_inv]; ring
  · funext i; simp [radius, nnnorm_parameter Y]

theorem norm_scaledRatio (Y : PushedEmbedding X) (i : Fin X.e) : ‖scaledRatio Y i‖ = radius Y := (norm_eq_and_norm_coeff_le_of_isGaussTuple (isGaussTuple_scaledRatio Y)).1 i

theorem norm_scaledRatio_le_one (Y : PushedEmbedding X) (i : Fin X.e) : ‖scaledRatio Y i‖ ≤ 1 := by
  rw [norm_scaledRatio]; exact_mod_cast radius_le_one Y

end Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
