import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.Flatten
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace TaylorCoeffSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsIntegralTaylorMap (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (C : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation C 1 τ ∧ ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)

def HasTaylorMap (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K), IsIntegralTaylorMap π R C τ

noncomputable def taylorCoeffSpan (π I : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => by
  classical
  exact if h : HasTaylorMap π R then Desingularization.SemistableReduction.BallFamilies.coeffSpan R (⇑h.choose_spec.choose) (I R) else (R : Set K)

theorem exists_taylorCoeffSpan_eq_coeffSpan {π I : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : HasTaylorMap π R) :
    ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K),
      IsIntegralTaylorMap π R C τ ∧ taylorCoeffSpan π I R = Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ (I R) := by
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
  simp only [taylorCoeffSpan, dif_pos h]

def isMultiplicativeCoord {r c d : ℕ} : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) (fun _ => false)

noncomputable def coords {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) : Fin C.r ⊕ Fin C.c ⊕ Fin C.d → K :=
  Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)

noncomputable def formalGroupLaw {σ : Type} (ε : σ → Bool) : σ → MvPowerSeries (σ ⊕ σ) K := fun i =>
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then X (Sum.inl i) * X (Sum.inr i) else 0)

theorem constantCoeff_formalGroupLaw {σ : Type} (ε : σ → Bool) (i : σ) : constantCoeff (formalGroupLaw (K := K) ε i) = 0 := by
  simp only [formalGroupLaw]; split_ifs <;> simp

theorem apply_coords_of_isLogTranslation {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) {τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K}
    (h : IsLogTranslation c 1 τ) (j : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) :
    τ (coords c j) = if isMultiplicativeCoord j then C (coords c j) * (1 + X j) else C (coords c j) + X j := by
  rcases j with i | i | i
  · simp [coords, isMultiplicativeCoord, h.1 i]
  · simp [coords, isMultiplicativeCoord, h.2.1 i]
  · simp [coords, isMultiplicativeCoord, h.2.2 i]

theorem flatten_C_X {σ σ' : Type} (j : σ) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C (X j : MvPowerSeries σ K) : MvPowerSeries σ' (MvPowerSeries σ K)) = X (Sum.inl j) := by
  classical
  ext d
  rw [Desingularization.SemistableReduction.BallFamilies.FlattenSeries.coeff_flatten, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' d).1 = Finsupp.single j 1 ∧ (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' d).2 = 0
  · rw [if_pos h2, coeff_X]
    by_cases h1 : (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' d).1 = Finsupp.single j 1
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

end TaylorCoeffSpans

namespace TaylorCoeffSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ σ' : Type} [Finite σ] (g : σ → MvPowerSeries σ' K)
    (hg : ∀ i, constantCoeff (g i) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst g F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero hg
  have h := constantCoeff_subst_eq_zero ha hg (f := F - C (constantCoeff F)) (by simp)
  rw [subst_sub ha, subst_C, map_sub, constantCoeff_C] at h
  exact sub_eq_zero.1 h

theorem constantCoeff_flattenMapAlgHom {σ σ' : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (F : MvPowerSeries σ' K) : constantCoeff (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom τ F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.coeff_flattenMapAlgHom, map_zero]
  simp only [Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply, h0]

theorem flatten_C_mul {σ σ' : Type} (A B : MvPowerSeries σ K) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C (A * B) : MvPowerSeries σ' (MvPowerSeries σ K)) =
      Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C A : MvPowerSeries σ' (MvPowerSeries σ K)) * Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C B) := by
  rw [← Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenRingHom_apply, ← Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenRingHom_apply, ← Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenRingHom_apply, map_mul, map_mul]

theorem flatten_C_add {σ σ' : Type} (A B : MvPowerSeries σ K) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C (A + B) : MvPowerSeries σ' (MvPowerSeries σ K)) =
      Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C A : MvPowerSeries σ' (MvPowerSeries σ K)) + Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C B) := by
  rw [map_add, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten_add]

theorem flatten_C_one {σ σ' : Type} :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C (1 : MvPowerSeries σ K) : MvPowerSeries σ' (MvPowerSeries σ K)) = 1 := by
  rw [map_one, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten_one]

theorem flattenMapAlgHom_coord_eq_subst_formalGroupLaw {σ : Type} [Finite σ] (ε : σ → Bool) (τ : K →ₐ[k] MvPowerSeries σ K) (x : K) (j : σ)
    (hx : τ x = if ε j then C x * (1 + X j) else C x + X j) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom τ (τ x) = subst (formalGroupLaw ε) (τ x) := by
  have ha := hasSubst_of_constantCoeff_zero (constantCoeff_formalGroupLaw (K := K) ε)
  have h1 : subst (formalGroupLaw (K := K) ε) (1 : MvPowerSeries σ K) = 1 := by
    rw [← substAlgHom_apply ha, map_one]
  have hC : Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C (τ x) : MvPowerSeries σ (MvPowerSeries σ K)) =
      if ε j then C x * (1 + X (Sum.inl j)) else C x + X (Sum.inl j) := by
    rw [hx]
    cases ε j
    · simp only [Bool.false_eq_true, if_false]
      rw [flatten_C_add, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten_C_C, flatten_C_X]
    · simp only [if_true]
      rw [flatten_C_mul, flatten_C_add, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten_C_C, flatten_C_one, flatten_C_X]
  rw [hx]
  cases he : ε j
  · simp only [Bool.false_eq_true, if_false]
    rw [map_add, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_C, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_X, hC, he]
    simp only [Bool.false_eq_true, if_false, subst_add ha, subst_C, subst_X ha, formalGroupLaw, he]
    ring
  · simp only [if_true]
    rw [map_mul, map_add, map_one, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_C, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_X, hC, he]
    simp only [if_true, subst_mul ha, subst_add ha, subst_C, subst_X ha, formalGroupLaw, he, h1]
    ring

theorem compExpand_eq_subst_formalGroupLaw (hTP : ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTranslation c 1 τ) (f : K) : compExpand τ τ f = subst (formalGroupLaw isMultiplicativeCoord) (τ f) := by
  have ha := hasSubst_of_constantCoeff_zero (constantCoeff_formalGroupLaw (K := K) (isMultiplicativeCoord (r := c.r) (c := c.c) (d := c.d)))
  let τ1 : K →ₐ[k] MvPowerSeries ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) K :=
    (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom τ).comp τ
  let τ2 : K →ₐ[k] MvPowerSeries ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) K :=
    ((substAlgHom (R := K) ha).restrictScalars k).comp τ
  have e1 : ∀ g, τ1 g = Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom τ (τ g) := fun g => rfl
  have e2 : ∀ g, τ2 g = subst (formalGroupLaw isMultiplicativeCoord) (τ g) := fun g => by simp [τ2]
  have hx : ∀ j, τ1 (coords c j) = τ2 (coords c j) := fun j => by
    rw [e1, e2]; exact flattenMapAlgHom_coord_eq_subst_formalGroupLaw isMultiplicativeCoord τ (coords c j) j (apply_coords_of_isLogTranslation c ht j)
  have key : τ1 = τ2 := (hTP K π R hpt c).2 τ1 τ2
    (fun g => by rw [e1, constantCoeff_flattenMapAlgHom τ h0, h0]) (fun g => by rw [e2, constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_formalGroupLaw _), h0])
    (fun i => hx (Sum.inl i)) (fun i => hx (Sum.inr (Sum.inl i))) (fun i => hx (Sum.inr (Sum.inr i)))
  rw [Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom, ← e1, key, e2]

end TaylorCoeffSpans
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
