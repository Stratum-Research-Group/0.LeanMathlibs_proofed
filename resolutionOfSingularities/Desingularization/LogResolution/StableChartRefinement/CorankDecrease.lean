import Desingularization.LogResolution.StableChartRefinement.ResidueTranscendenceDegree
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace PushedPoint

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem exists_lt_one_norm_baseEmbedding_sub_le [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (D : PushedPointData X L) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ b : centerSubring X.C₃, ‖D.Q₀ (b : K) - ((b : K) : Ω)‖ ≤ ρ := by
  have hle : X.C₃.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_centerRing X.C₃ hf
  let Q : X.C₃.R →ₐ[k] Ω := D.Q₀.comp (Subalgebra.inclusion hle)
  let bb : X.C₃.R → centerSubring X.C₃ := fun f => ⟨⟨f, hle f.2⟩, f.2⟩
  obtain ⟨θ, hθ, hl⟩ := X.h₄.lnk _ (isAdmissible_evalPoint X.C₄ (norm_fourthScale_mul_tau_le_one D))
  obtain ⟨ρ, hρ, h⟩ := LocalUniformizationCharts.TrivialOnGroundField.uniformlyCloseOfLinked_of_isTrivialOn (isTrivialOn_normValuation_of_isLargeHahnField hB) κg K X.C₃ X.thirdChart_isCenterOfFiniteType Ω (normValuation Ω) X.C₃.R.val Q
    (fun f => ⟨X.C₃.valuation_le_one f.2, fun h => h⟩)
    (fun f => by
      have hc := (norm_baseEmbedding_sub_lt_one_and_le_one D (bb f)).1
      show ‖D.Q₀ (bb f : K) - ((bb f : K) : Ω)‖₊ < 1
      exact_mod_cast hc)
    ⟨θ.toNNReal, Real.toNNReal_lt_one.2 hθ, fun f hf => by
      have h1 := hl (bb f) (liftToFinerChart X (bb f)) (by rw [X.grΘ.1]; exact hf) rfl
      rw [← D.hQ₀] at h1
      have h2 : ‖D.Q₀ (bb f : K) - ((bb f : K) : Ω)‖ ≤ θ := by
        simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToFinerChart] using h1
      show ‖D.Q₀ (bb f : K) - ((bb f : K) : Ω)‖₊ ≤ _
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact h2.trans (Real.le_coe_toNNReal θ)⟩
  exact ⟨ρ, by exact_mod_cast hρ, fun b => by exact_mod_cast h ⟨((b : K) : Ω), b.2⟩⟩

theorem corank_fieldRange_lt [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    corank D.Y.pushedGround D.Y.Q.fieldRange < corank κg K := by
  have hQF := isSmallFiniteTypeOverGround_embedding_fieldRange D hK.1
  have := essFiniteType_adjoinOverGround hK.1
  obtain ⟨m, hm⟩ := Henselization.AbhyankarIndependence.exists_trdeg_eq_nat (adjoinOverGround κg K)
  have hQt : Algebra.trdeg (movedGround κg D.Y.Q) (adjoinOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange)
      = ((m + 1 : ℕ) : Cardinal) := by
    rw [trdeg_adjoinOverGround_embedding_fieldRange D hK, hm]; push_cast; rfl
  have hr1 := rationalRank_embedding_fieldRange_le hB hT hG hL D hK
  have hr2 := add_one_le_rationalRank_embedding_fieldRange hB D hK
  have hs := residueTrdeg_add_one_le_fieldRange hB hT hG hL D hK
  have hab := (abhyankarInequality_of_isTrivialOn (isTrivialOn_of_isSmallFiniteTypeOverGround hQF) _ (essFiniteType_adjoinOverGround hQF) (isTrivialOn_of_isSmallFiniteTypeOverGround hQF)).2.2
  rw [hQt, Nat.cast_le, rationalRank_adjoinOverGround hQF] at hab
  unfold corank
  rw [hQt, hm, Cardinal.toNat_natCast, Cardinal.toNat_natCast, rationalRank_adjoinOverGround hQF, rationalRank_adjoinOverGround hK.1]
  change m + 1 - _ - Desingularization.residueTrdeg (movedGround κg D.Y.Q) (Desingularization.restrict (normValuation Ω) (adjoinOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange)) <
    m - _ - Desingularization.residueTrdeg κg (Desingularization.restrict (normValuation Ω) (adjoinOverGround κg K))
  omega

end PushedPoint

end Desingularization.LogResolution.PushedBall
