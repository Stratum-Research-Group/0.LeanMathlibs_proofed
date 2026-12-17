import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenameFinOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem flatten_C_X {A : Type*} [CommRing A] {σ σ' : Type} (j : σ) :
    flatten (C (X j) : MvPowerSeries σ' (MvPowerSeries σ A)) = X (Sum.inl j) := by
  classical
  ext d
  rw [coeff_flatten, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (sumExponentEquiv σ σ' d).1 = Finsupp.single j 1 ∧ (sumExponentEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (sumExponentEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (sumExponentEquiv σ σ' d).2 = 0
  · rw [if_pos h2, coeff_X]
    by_cases h1 : (sumExponentEquiv σ σ' d).1 = Finsupp.single j 1
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

noncomputable def multiplicativeGroupLaw : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) K' :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if (fun _ => true : Fin 1 → Bool) j then C 1 * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem multiplicativeGroupLaw_hasSubst : HasSubst (multiplicativeGroupLaw (K' := K')) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold multiplicativeGroupLaw; simp)

variable {i : K →ₐ[k] K'} {v : Fin s → K'} {b : Fin s} {τ' : PowerSeriesHom vk K' Unit}

section
variable (hi : ∀ f, τ' (i f) = C (i f))
  (hv : ∀ b', τ' (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b'))
include hi hv

theorem compRenameFinOne_map_eq_C (f : K) : compRenameFinOne τ' (i f) = C (i f) := compRenameFinOne_eq_C τ' (hi f)

theorem compRenameFinOne_apply_var (b' : Fin s) : compRenameFinOne τ' (v b') = if b' = b then C (v b') * (1 + X 0) else C (v b') := by
  split_ifs with h
  · exact compRenameFinOne_eq_C_mul_one_add_X τ' (by rw [hv, if_pos h])
  · exact compRenameFinOne_eq_C τ' (by rw [hv, if_neg h])

theorem constantCoeff_compRenameFinOne (hV : IsPurelyTranscendentalBy i v) (f : K') : constantCoeff (compRenameFinOne τ' f) = f := by
  let φ : K' →ₐ[k] K' :=
    { toRingHom := (MvPowerSeries.constantCoeff (σ := Fin 1) (R := K')).comp (compRenameFinOne τ').toRingHom
      commutes' := fun r => by
        change constantCoeff (compRenameFinOne τ' (algebraMap k K' r)) = algebraMap k K' r
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, constantCoeff_C] }
  refine algHom_apply_eq_of_adjoin_eq_top hV.2 φ (AlgHom.id k K') (fun f => ?_) (fun b' => ?_) f
  · change constantCoeff (compRenameFinOne τ' (i f)) = i f
    rw [compRenameFinOne_map_eq_C hi hv, constantCoeff_C]
  · change constantCoeff (compRenameFinOne τ' (v b')) = v b'
    rw [compRenameFinOne_apply_var hi hv]
    split_ifs <;> simp

theorem scalesByUnit_bot_compRenameFinOne (a : Fin s) : ScalesByUnit (⊥ : Subalgebra vk.integer K') (compRenameFinOne τ') (v a) := by
  classical
  have ht := compRenameFinOne_apply_var hi hv a
  split_ifs at ht
  · refine ⟨1 + X 0, fun d => ?_, by simp, ht⟩
    rw [map_add, coeff_one, coeff_X]
    by_cases h0 : d = 0
    · have hne : d ≠ Finsupp.single 0 1 := by rw [h0]; exact (Finsupp.single_ne_zero.2 one_ne_zero).symm
      rw [if_pos h0, if_neg hne, add_zero]; exact Subalgebra.one_mem _
    · rw [if_neg h0, zero_add]
      split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
  · refine ⟨1, fun d => ?_, by simp, by rw [ht, mul_one]⟩
    rw [coeff_one]
    split_ifs <;> simp [Subalgebra.one_mem, Subalgebra.zero_mem]

theorem composeExpansions_compRenameFinOne_eq_subst (hV : IsPurelyTranscendentalBy i v) (f : K') : composeExpansions (compRenameFinOne τ') (compRenameFinOne τ') f = subst multiplicativeGroupLaw (compRenameFinOne τ' f) := by
  classical
  let φ : K' →ₐ[k] MvPowerSeries (Fin 1 ⊕ Fin 1) K' := (mapCoeffsFlattenAlgHom (compRenameFinOne τ')).comp (compRenameFinOne τ')
  let ψ : K' →ₐ[k] MvPowerSeries (Fin 1 ⊕ Fin 1) K' :=
    ((substAlgHom multiplicativeGroupLaw_hasSubst).restrictScalars k).comp (compRenameFinOne τ')
  have hφ : ∀ f, φ f = composeExpansions (compRenameFinOne τ') (compRenameFinOne τ') f := fun f => by
    show mapCoeffsFlattenAlgHom (compRenameFinOne τ') (compRenameFinOne τ' f) = _
    exact (composeExpansions_apply (compRenameFinOne τ') (compRenameFinOne τ') f).symm
  have hψ : ∀ f, ψ f = subst multiplicativeGroupLaw (compRenameFinOne τ' f) := fun f => by simp [ψ]
  have hψC : ∀ x : K', (substAlgHom (multiplicativeGroupLaw_hasSubst (K' := K'))) (C x) = C x := fun x => by
    have e : (C x : MvPowerSeries (Fin 1) K') = algebraMap K' _ x := by
      rw [MvPowerSeries.algebraMap_apply]; simp
    rw [e, AlgHom.commutes, MvPowerSeries.algebraMap_apply]; simp
  have hφC : ∀ x : K', mapCoeffsFlattenAlgHom (compRenameFinOne τ') (C x : MvPowerSeries (Fin 1) K') = flatten (C (compRenameFinOne τ' x)) := fun x =>
    mapCoeffsFlattenAlgHom_C _ x
  rw [← hφ, ← hψ]
  refine algHom_apply_eq_of_adjoin_eq_top hV.2 φ ψ (fun f => ?_) (fun b' => ?_) f
  · change mapCoeffsFlattenAlgHom (compRenameFinOne τ') (compRenameFinOne τ' (i f)) = (substAlgHom multiplicativeGroupLaw_hasSubst) (compRenameFinOne τ' (i f))
    rw [compRenameFinOne_map_eq_C hi hv, hφC, compRenameFinOne_map_eq_C hi hv, flatten_C_C, hψC]
  · change mapCoeffsFlattenAlgHom (compRenameFinOne τ') (compRenameFinOne τ' (v b')) = (substAlgHom multiplicativeGroupLaw_hasSubst) (compRenameFinOne τ' (v b'))
    rw [compRenameFinOne_apply_var hi hv]
    split_ifs with h
    · rw [map_mul, map_add, map_one, mapCoeffsFlattenAlgHom_X, hφC, compRenameFinOne_apply_var hi hv, if_pos h, map_mul, map_add, map_one,
        ← flattenRingHom_apply, map_mul, map_add, map_one, flattenRingHom_apply, flattenRingHom_apply, flatten_C_C, flatten_C_X,
        map_mul, map_add, map_one, hψC, coe_substAlgHom, subst_X multiplicativeGroupLaw_hasSubst]
      unfold multiplicativeGroupLaw
      simp only [if_true, map_one, one_mul]
      ring
    · rw [hφC, compRenameFinOne_apply_var hi hv, if_neg h, flatten_C_C, hψC]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
