import Desingularization.LogResolution.StableChartRefinement.KaehlerDifferentialCoords
import Desingularization.LogResolution.StableChartRefinement.NullSeriesValueAlgebra
import Desingularization.LogResolution.StableChartRefinement.DominantConstantTerm
import Desingularization.LogResolution.StableChartRefinement.FamilyParamsGaussTuple
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing
import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def scaledParameter (Y : PushedValuation X) : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)

noncomputable def radius (Y : PushedValuation X) : ℝ≥0 := Y.ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊

theorem isGaussTuple_gaussVariable_append_scaledParams (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
  have h3 : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append (Fin.append ![Y.u] Y.s') Y.c)
      (Fin.append (Fin.append ![Y.ru] 1) 1) := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.cast_injective (Nat.add_assoc 1 X.e X.e))
    rw [Fin.append_assoc, Fin.append_assoc, PushedFamilies.append_one_one]
    exact this
  have h5 : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
    have := isGaussTuple_comp_of_injective h3 (Fin.castAdd_injective _ X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  exact LogNormalizer.isGaussTuple_mono le_sup_left h5

theorem nnnorm_gaussVariable (Y : PushedValuation X) : ‖Y.u‖₊ = Y.ru := (PushedFamilies.nnnorm_gaussVariable_scaledParams_familyParams Y).1

theorem nnnorm_fourthScale_lt_gaussRadius (Y : PushedValuation X) : ‖((X.ν₄ : K) : Ω)‖₊ < Y.ru := by
  by_contra hcon
  push Not at hcon
  have : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hcon X.ρ.2
  exact absurd (lt_of_lt_of_le Y.ru_gt (this.trans X.ν_le.2.2)) (lt_irrefl _)

theorem radius_pos (Y : PushedValuation X) : 0 < radius Y := mul_pos (inv_pos.2 Y.ru_pos) (nnnorm_pos.2 (PushedPoint.fourthScale_ne_zero X))

theorem radius_le_one (Y : PushedValuation X) : radius Y ≤ 1 := by
  unfold radius
  rw [inv_mul_le_iff₀ Y.ru_pos, mul_one]
  exact (nnnorm_fourthScale_lt_gaussRadius Y).le

theorem isGaussTuple_scaledParameter (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) K.val (scaledParameter Y) (fun _ => radius Y) := by
  have h1 := isGaussTuple_of_append (isGaussTuple_gaussVariable_append_scaledParams Y)
  have hu : Y.u ∈ K ⊔ adjoin k (range ![Y.u]) := apply_mem_sup_adjoin_range K ![Y.u] 0
  have h2 := PushedFamilies.ThetaPush.isGaussTuple_mul h1 (fun _ => (⟨Y.u, hu⟩ : (K ⊔ adjoin k (range ![Y.u]) : IntermediateField k Ω))⁻¹)
  have h3 := LogNormalizer.isGaussTuple_mono le_sup_left h2
  have h4 := PushedFamilies.ThetaPush.isGaussTuple_mul h3 (fun _ => (X.ν₄ : K))
  convert h4 using 1
  · funext i; simp [scaledParameter, div_eq_mul_inv]; ring
  · funext i; simp [radius, nnnorm_gaussVariable Y]

theorem norm_scaledParameter (Y : PushedValuation X) (i : Fin X.e) : ‖scaledParameter Y i‖ = radius Y := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_scaledParameter Y)).1 i

theorem norm_scaledParameter_le_one (Y : PushedValuation X) (i : Fin X.e) : ‖scaledParameter Y i‖ ≤ 1 := by
  rw [norm_scaledParameter]; exact_mod_cast radius_le_one Y

end Desingularization.LogResolution.PushedBall.DerivationExtension
