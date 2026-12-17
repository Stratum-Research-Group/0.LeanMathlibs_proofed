import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogTranslationCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoordinateChanges
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.UnitParts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem subst_one {σ σ' : Type} {a : σ → MvPowerSeries σ' K} :
    subst a (1 : MvPowerSeries σ K) = 1 := by
  rw [show (1 : MvPowerSeries σ K) = C 1 from (map_one _).symm, subst_C]; simp

theorem exists_subst_eq_of_isLogTranslation (hTP : TaylorMapExistsUnique vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K)
    (hR : IsPoint R) (hπ : π R ⊆ R) (c1 c2 : LogCoordinates R (π R))
    (τ1 : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K)
    (τ2 : K →ₐ[k] MvPowerSeries (Fin c2.r ⊕ Fin c2.c ⊕ Fin c2.d) K)
    (h01 : ∀ f, constantCoeff (τ1 f) = f) (hT1 : IsLogTranslation c1 1 τ1)
    (h02 : ∀ f, constantCoeff (τ2 f) = f) (hT2 : IsLogTranslation c2 1 τ2) :
    ∃ cc : (Fin c2.r ⊕ Fin c2.c ⊕ Fin c2.d) → MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K,
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) cc ∧ ∀ f, τ1 f = subst cc (τ2 f) := by
  have hk := hasCoeffsIn_of_isLogTranslation_one hTP π R hR c1 τ1 h01 hT1
  let cc : (Fin c2.r ⊕ Fin c2.c ⊕ Fin c2.d) → MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K :=
    Sum.elim (fun i => unitPart τ1 c2.e (Pi.single i 1) - 1)
      (Sum.elim (fun i => τ1 (c2.y i) - C (c2.y i)) (fun i => τ1 (c2.W i) - C (c2.W i)))
  have hsubC : ∀ x : K, x ∈ R → HasCoeffsIn (R : Set K) (τ1 x - C x) ∧ constantCoeff (τ1 x - C x) = 0 := by
    intro x hx
    refine ⟨fun d => ?_, by rw [map_sub, h01, constantCoeff_C, sub_self]⟩
    classical
    rw [map_sub, coeff_C]
    split_ifs
    · exact R.sub_mem (hk x hx d) hx
    · rw [sub_zero]; exact hk x hx d
  have hcc : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) cc := by
    rintro (i | i | i)
    · refine ⟨fun d => ?_, ?_⟩
      · show coeff d (unitPart τ1 c2.e (Pi.single i 1) - 1) ∈ (R : Set K)
        rw [map_sub]
        exact R.sub_mem (hasCoeffsIn_unitPart_of_isPoint hTP hTermMemMonomialsAndNonUnitIff hTaylorCoeffSpanOfMemRadical π R hR hπ c1 c2 τ1 h01 hT1 _ d) (hasCoeffsIn_one R d)
      · show constantCoeff (unitPart τ1 c2.e (Pi.single i 1) - 1) = 0
        rw [map_sub, constantCoeff_unitPart τ1 h01, map_one, sub_self]
    · exact hsubC _ (freeParameters_mem c2 i)
    · exact hsubC _ (residueLifts_mem c2 i)
  have ha : HasSubst cc := hasSubst_of_constantCoeff_zero fun s => (hcc s).2
  let Φ : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K :=
    ((substAlgHom ha).restrictScalars k).comp τ2
  have hΦ : ∀ f, Φ f = subst cc (τ2 f) := fun f => by simp [Φ, coe_substAlgHom]
  have hΦ0 : ∀ f, constantCoeff (Φ f) = f := by
    intro f
    have e1 : subst cc (τ2 f) = subst cc (τ2 f - C (constantCoeff (τ2 f))) + C (constantCoeff (τ2 f)) := by
      rw [subst_sub ha, subst_C]; simp
    rw [hΦ, e1, map_add, constantCoeff_subst_eq_zero ha (fun s => (hcc s).2)
      (by rw [map_sub, constantCoeff_C, sub_self]), constantCoeff_C, zero_add, h02]
  have he : ∀ i, τ1 (c2.e i) = Φ (c2.e i) := by
    intro i
    rw [hΦ, hT2.1 i, subst_mul ha, subst_C, subst_add ha, subst_mul ha, subst_C, subst_X ha, subst_one]
    simp only [cc, Sum.elim_inl, unitPart, laurentMonomial_single, map_one, one_mul]
    have hu : C (c2.e i : K) * C ((c2.e i : K)⁻¹) =
        (1 : MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K) := by
      rw [← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one]
    linear_combination (-(τ1 (c2.e i))) * hu
  have hy : ∀ i, τ1 (c2.y i) = Φ (c2.y i) := by
    intro i
    rw [hΦ, hT2.2.1 i, subst_add ha, subst_C, subst_mul ha, subst_C, subst_X ha]
    simp only [cc, Sum.elim_inr, Sum.elim_inl, map_one, one_mul]
    ring
  have hW : ∀ i, τ1 (c2.W i) = Φ (c2.W i) := by
    intro i
    rw [hΦ, hT2.2.2 i, subst_add ha, subst_C, subst_mul ha, subst_C, subst_X ha]
    simp only [cc, Sum.elim_inr, map_one, one_mul]
    ring
  have huniq : τ1 = Φ := (hTP K π R hR c2).2 τ1 Φ h01 hΦ0 he hy hW
  exact ⟨cc, hcc, fun f => (congrArg (fun φ : K →ₐ[k] _ => φ f) huniq).trans (hΦ f)⟩

end TaylorCoordinateChanges
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
