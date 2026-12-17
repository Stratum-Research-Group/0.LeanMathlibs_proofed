import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesFlatten
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def IsIntegralTaylorMap (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (C : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation C 1 τ ∧ ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)

def HasTaylorMap (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Prop :=
  ∃ (C : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K), IsIntegralTaylorMap π R C τ

noncomputable def taylorCoeffIdeal (π I : IdealSheaf vk K) : IdealSheaf vk K := fun R => by
  classical
  exact if h : HasTaylorMap π R then Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R (⇑h.choose_spec.choose) (I R) else (R : Set K)

theorem exists_taylorCoeffIdeal_eq_coeffSpan {π I : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : HasTaylorMap π R) :
    ∃ (C : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K),
      IsIntegralTaylorMap π R C τ ∧ taylorCoeffIdeal π I R = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R τ (I R) := by
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
  simp only [taylorCoeffIdeal, dif_pos h]

def isMultiplicativeCoord {r c d : ℕ} : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) (fun _ => false)

noncomputable def coordinates {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) : Fin C.r ⊕ Fin C.c ⊕ Fin C.d → K :=
  Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)

noncomputable def formalGroupLaw {σ : Type} (ε : σ → Bool) : σ → MvPowerSeries (σ ⊕ σ) K := fun i =>
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then X (Sum.inl i) * X (Sum.inr i) else 0)

theorem constantCoeff_formalGroupLaw {σ : Type} (ε : σ → Bool) (i : σ) : constantCoeff (formalGroupLaw (K := K) ε i) = 0 := by
  simp only [formalGroupLaw]; split_ifs <;> simp

theorem apply_coordinates_of_isLogTranslation {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) {τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K}
    (h : IsLogTranslation c 1 τ) (j : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) :
    τ (coordinates c j) = if isMultiplicativeCoord j then C (coordinates c j) * (1 + X j) else C (coordinates c j) + X j := by
  rcases j with i | i | i
  · simp [coordinates, isMultiplicativeCoord, h.1 i]
  · simp [coordinates, isMultiplicativeCoord, h.2.1 i]
  · simp [coordinates, isMultiplicativeCoord, h.2.2 i]

theorem flatten_C_X {σ σ' : Type} (j : σ) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C (X j : MvPowerSeries σ K) : MvPowerSeries σ' (MvPowerSeries σ K)) = X (Sum.inl j) := by
  classical
  ext d
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.coeff_flatten, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' d).1 = Finsupp.single j 1 ∧ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' d).2 = 0
  · rw [if_pos h2, coeff_X]
    by_cases h1 : (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' d).1 = Finsupp.single j 1
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

end TaylorCoefficientIdeals

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ σ' : Type} [Finite σ] (g : σ → MvPowerSeries σ' K)
    (hg : ∀ i, constantCoeff (g i) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst g F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero hg
  have h := constantCoeff_subst_eq_zero ha hg (f := F - C (constantCoeff F)) (by simp)
  rw [subst_sub ha, subst_C, map_sub, constantCoeff_C] at h
  exact sub_eq_zero.1 h

theorem constantCoeff_flattenMapCoeffsAlgHom {σ σ' : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (F : MvPowerSeries σ' K) : constantCoeff (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom τ F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.coeff_flattenMapCoeffsAlgHom, map_zero]
  simp only [Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply, h0]

theorem flatten_C_mul {σ σ' : Type} (A B : MvPowerSeries σ K) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C (A * B) : MvPowerSeries σ' (MvPowerSeries σ K)) =
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C A : MvPowerSeries σ' (MvPowerSeries σ K)) * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C B) := by
  rw [← Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenRingHom_apply, ← Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenRingHom_apply, ← Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenRingHom_apply, map_mul, map_mul]

theorem flatten_C_add {σ σ' : Type} (A B : MvPowerSeries σ K) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C (A + B) : MvPowerSeries σ' (MvPowerSeries σ K)) =
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C A : MvPowerSeries σ' (MvPowerSeries σ K)) + Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C B) := by
  rw [map_add, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten_add]

theorem flatten_C_one {σ σ' : Type} :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C (1 : MvPowerSeries σ K) : MvPowerSeries σ' (MvPowerSeries σ K)) = 1 := by
  rw [map_one, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten_one]

theorem flattenMapCoeffsAlgHom_apply_eq_subst_formalGroupLaw {σ : Type} [Finite σ] (ε : σ → Bool) (τ : K →ₐ[k] MvPowerSeries σ K) (x : K) (j : σ)
    (hx : τ x = if ε j then C x * (1 + X j) else C x + X j) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom τ (τ x) = subst (formalGroupLaw ε) (τ x) := by
  have ha := hasSubst_of_constantCoeff_zero (constantCoeff_formalGroupLaw (K := K) ε)
  have h1 : subst (formalGroupLaw (K := K) ε) (1 : MvPowerSeries σ K) = 1 := by
    rw [← substAlgHom_apply ha, map_one]
  have hC : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C (τ x) : MvPowerSeries σ (MvPowerSeries σ K)) =
      if ε j then C x * (1 + X (Sum.inl j)) else C x + X (Sum.inl j) := by
    rw [hx]
    cases ε j
    · simp only [Bool.false_eq_true, if_false]
      rw [flatten_C_add, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten_C_C, flatten_C_X]
    · simp only [if_true]
      rw [flatten_C_mul, flatten_C_add, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten_C_C, flatten_C_one, flatten_C_X]
  rw [hx]
  cases he : ε j
  · simp only [Bool.false_eq_true, if_false]
    rw [map_add, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom_C, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom_X, hC, he]
    simp only [Bool.false_eq_true, if_false, subst_add ha, subst_C, subst_X ha, formalGroupLaw, he]
    ring
  · simp only [if_true]
    rw [map_mul, map_add, map_one, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom_C, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom_X, hC, he]
    simp only [if_true, subst_mul ha, subst_add ha, subst_C, subst_X ha, formalGroupLaw, he, h1]
    ring

theorem composeExpansions_eq_subst_formalGroupLaw (hTP : TaylorMapExistsUnique vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hpt : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTranslation c 1 τ) (f : K) : composeExpansions τ τ f = subst (formalGroupLaw isMultiplicativeCoord) (τ f) := by
  have ha := hasSubst_of_constantCoeff_zero (constantCoeff_formalGroupLaw (K := K) (isMultiplicativeCoord (r := c.r) (c := c.c) (d := c.d)))
  let τ1 : K →ₐ[k] MvPowerSeries ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) K :=
    (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom τ).comp τ
  let τ2 : K →ₐ[k] MvPowerSeries ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) K :=
    ((substAlgHom (R := K) ha).restrictScalars k).comp τ
  have e1 : ∀ g, τ1 g = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom τ (τ g) := fun g => rfl
  have e2 : ∀ g, τ2 g = subst (formalGroupLaw isMultiplicativeCoord) (τ g) := fun g => by simp [τ2]
  have hx : ∀ j, τ1 (coordinates c j) = τ2 (coordinates c j) := fun j => by
    rw [e1, e2]; exact flattenMapCoeffsAlgHom_apply_eq_subst_formalGroupLaw isMultiplicativeCoord τ (coordinates c j) j (apply_coordinates_of_isLogTranslation c ht j)
  have key : τ1 = τ2 := (hTP K π R hpt c).2 τ1 τ2
    (fun g => by rw [e1, constantCoeff_flattenMapCoeffsAlgHom τ h0, h0]) (fun g => by rw [e2, constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_formalGroupLaw _), h0])
    (fun i => hx (Sum.inl i)) (fun i => hx (Sum.inr (Sum.inl i))) (fun i => hx (Sum.inr (Sum.inr i)))
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.composeExpansions_eq_flattenMapCoeffsAlgHom, ← e1, key, e2]

end TaylorCoefficientIdeals
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
