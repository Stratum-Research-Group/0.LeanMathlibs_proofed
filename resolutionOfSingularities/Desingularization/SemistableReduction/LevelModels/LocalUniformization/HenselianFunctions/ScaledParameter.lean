import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DerivationCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NullSeriesValueOperations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DominantTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableShiftParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BaseFieldImage
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def scaledParameter (Y : PushedEmbedding X) : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)

noncomputable def radius (Y : PushedEmbedding X) : ℝ≥0 := Y.ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊

theorem isGaussTuple_gaussVariable_shiftParams (Y : PushedEmbedding X) : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
  have h3 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append (Fin.append ![Y.u] Y.s') Y.c)
      (Fin.append (Fin.append ![Y.ru] 1) 1) := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.cast_injective (Nat.add_assoc 1 X.e X.e))
    rw [Fin.append_assoc, Fin.append_assoc, CompatibleFamilies.append_one_one]
    exact this
  have h5 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
    have := isGaussTuple_comp_of_injective h3 (Fin.castAdd_injective _ X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  exact MonomialElements.isGaussTuple_of_le le_sup_left h5

theorem nnnorm_gaussVariable (Y : PushedEmbedding X) : ‖Y.u‖₊ = Y.ru := (CompatibleFamilies.nnnorm_gaussVariable_shiftParams_shiftVar Y).1

theorem nnnorm_fourthScale_lt_radius (Y : PushedEmbedding X) : ‖((X.ν₄ : K) : Ω)‖₊ < Y.ru := by
  by_contra hcon
  push Not at hcon
  have : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hcon X.ρ.2
  exact absurd (lt_of_lt_of_le Y.ru_gt (this.trans X.ν_le.2.2)) (lt_irrefl _)

theorem radius_pos (Y : PushedEmbedding X) : 0 < radius Y := mul_pos (inv_pos.2 Y.ru_pos) (nnnorm_pos.2 (PushedEmbedding.fourthScale_ne_zero X))

theorem radius_le_one (Y : PushedEmbedding X) : radius Y ≤ 1 := by
  unfold radius
  rw [inv_mul_le_iff₀ Y.ru_pos, mul_one]
  exact (nnnorm_fourthScale_lt_radius Y).le

theorem isGaussTuple_scaledParameter (Y : PushedEmbedding X) : IsGaussTuple (normValuation Ω) K.val (scaledParameter Y) (fun _ => radius Y) := by
  have h1 := isGaussTuple_sup_adjoin_of_append (isGaussTuple_gaussVariable_shiftParams Y)
  have hu : Y.u ∈ K ⊔ adjoin k (range ![Y.u]) := mem_sup_adjoin_range_self K ![Y.u] 0
  have h2 := CompatibleFamilies.ThetaPushOnChart.isGaussTuple_mul h1 (fun _ => (⟨Y.u, hu⟩ : (K ⊔ adjoin k (range ![Y.u]) : IntermediateField k Ω))⁻¹)
  have h3 := MonomialElements.isGaussTuple_of_le le_sup_left h2
  have h4 := CompatibleFamilies.ThetaPushOnChart.isGaussTuple_mul h3 (fun _ => (X.ν₄ : K))
  convert h4 using 1
  · funext i; simp [scaledParameter, div_eq_mul_inv]; ring
  · funext i; simp [radius, nnnorm_gaussVariable Y]

theorem norm_scaledParameter (Y : PushedEmbedding X) (i : Fin X.e) : ‖scaledParameter Y i‖ = radius Y := (norm_le_norm_eval₂_of_isGaussTuple (isGaussTuple_scaledParameter Y)).1 i

theorem norm_scaledParameter_le_one (Y : PushedEmbedding X) (i : Fin X.e) : ‖scaledParameter Y i‖ ≤ 1 := by
  rw [norm_scaledParameter]; exact_mod_cast radius_le_one Y

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
