import Desingularization.SemistableReduction.PolydiscInvariance.SingleVariableRestriction
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.TorusLaw
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.CarriedDeformationsSeparablyAlgebraic
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem flatten_C_X {A : Type*} [CommRing A] {σ σ' : Type} (j : σ) :
    flatten (C (X j) : MvPowerSeries σ' (MvPowerSeries σ A)) = X (Sum.inl j) := by
  classical
  ext d
  rw [coeff_flatten, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (sumExponentsAddEquiv σ σ' d).1 = Finsupp.single j 1 ∧ (sumExponentsAddEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (sumExponentsAddEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (sumExponentsAddEquiv σ σ' d).2 = 0
  · rw [if_pos h2, coeff_X]
    by_cases h1 : (sumExponentsAddEquiv σ σ' d).1 = Finsupp.single j 1
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

noncomputable def torusLaw : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) K' :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if (fun _ => true : Fin 1 → Bool) j then C 1 * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem hasSubst_torusLaw : HasSubst (torusLaw (K' := K')) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold torusLaw; simp)

variable {i : K →ₐ[k] K'} {v : Fin s → K'} {b : Fin s} {τ' : SeriesAlgHom k K' Unit}

section
variable (hi : ∀ f, τ' (i f) = C (i f))
  (hv : ∀ b', τ' (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b'))
include hi hv

theorem toFinOne_map_eq_C (f : K) : toFinOne τ' (i f) = C (i f) := toFinOne_eq_C_of_eq_C τ' (hi f)

theorem toFinOne_var (b' : Fin s) : toFinOne τ' (v b') = if b' = b then C (v b') * (1 + X 0) else C (v b') := by
  split_ifs with h
  · exact toFinOne_eq_C_mul_one_add_X τ' (by rw [hv, if_pos h])
  · exact toFinOne_eq_C_of_eq_C τ' (by rw [hv, if_neg h])

theorem constantCoeff_toFinOne (hV : IsPureTranscendentalExtension i v) (f : K') : constantCoeff (toFinOne τ' f) = f := by
  let φ : K' →ₐ[k] K' :=
    { toRingHom := (MvPowerSeries.constantCoeff (σ := Fin 1) (R := K')).comp (toFinOne τ').toRingHom
      commutes' := fun r => by
        change constantCoeff (toFinOne τ' (algebraMap k K' r)) = algebraMap k K' r
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, constantCoeff_C] }
  refine algHom_ext_of_adjoin_eq_top hV.2 φ (AlgHom.id k K') (fun f => ?_) (fun b' => ?_) f
  · change constantCoeff (toFinOne τ' (i f)) = i f
    rw [toFinOne_map_eq_C hi hv, constantCoeff_C]
  · change constantCoeff (toFinOne τ' (v b')) = v b'
    rw [toFinOne_var hi hv]
    split_ifs <;> simp

theorem mapsToUnitMultiple_bot_toFinOne (a : Fin s) : MapsToUnitMultiple (⊥ : Subalgebra k K') (toFinOne τ') (v a) := by
  classical
  have ht := toFinOne_var hi hv a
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

theorem compExpand_toFinOne_eq_subst_torusLaw (hV : IsPureTranscendentalExtension i v) (f : K') : compExpand (toFinOne τ') (toFinOne τ') f = subst torusLaw (toFinOne τ' f) := by
  classical
  let φ : K' →ₐ[k] MvPowerSeries (Fin 1 ⊕ Fin 1) K' := (flattenMap (toFinOne τ')).comp (toFinOne τ')
  let ψ : K' →ₐ[k] MvPowerSeries (Fin 1 ⊕ Fin 1) K' :=
    ((substAlgHom hasSubst_torusLaw).restrictScalars k).comp (toFinOne τ')
  have hφ : ∀ f, φ f = compExpand (toFinOne τ') (toFinOne τ') f := fun f => by
    show flattenMap (toFinOne τ') (toFinOne τ' f) = _
    exact (compExpand_eq_flattenMap (toFinOne τ') (toFinOne τ') f).symm
  have hψ : ∀ f, ψ f = subst torusLaw (toFinOne τ' f) := fun f => by simp [ψ]
  have hψC : ∀ x : K', (substAlgHom (hasSubst_torusLaw (K' := K'))) (C x) = C x := fun x => by
    have e : (C x : MvPowerSeries (Fin 1) K') = algebraMap K' _ x := by
      rw [MvPowerSeries.algebraMap_apply]; simp
    rw [e, AlgHom.commutes, MvPowerSeries.algebraMap_apply]; simp
  have hφC : ∀ x : K', flattenMap (toFinOne τ') (C x : MvPowerSeries (Fin 1) K') = flatten (C (toFinOne τ' x)) := fun x =>
    flattenMap_C _ x
  rw [← hφ, ← hψ]
  refine algHom_ext_of_adjoin_eq_top hV.2 φ ψ (fun f => ?_) (fun b' => ?_) f
  · change flattenMap (toFinOne τ') (toFinOne τ' (i f)) = (substAlgHom hasSubst_torusLaw) (toFinOne τ' (i f))
    rw [toFinOne_map_eq_C hi hv, hφC, toFinOne_map_eq_C hi hv, flatten_C_C, hψC]
  · change flattenMap (toFinOne τ') (toFinOne τ' (v b')) = (substAlgHom hasSubst_torusLaw) (toFinOne τ' (v b'))
    rw [toFinOne_var hi hv]
    split_ifs with h
    · rw [map_mul, map_add, map_one, flattenMap_X, hφC, toFinOne_var hi hv, if_pos h, map_mul, map_add, map_one,
        ← flattenRingHom_apply, map_mul, map_add, map_one, flattenRingHom_apply, flattenRingHom_apply, flatten_C_C, flatten_C_X,
        map_mul, map_add, map_one, hψC, coe_substAlgHom, subst_X hasSubst_torusLaw]
      unfold torusLaw
      simp only [if_true, map_one, one_mul]
      ring
    · rw [hφC, toFinOne_var hi hv, if_neg h, flatten_C_C, hψC]

end
end Desingularization.SemistableReduction.CubeTranslations.TorusLaw
