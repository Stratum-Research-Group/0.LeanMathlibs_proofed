import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansion
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries

namespace AdditiveFormalGroupLaw
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem flatten_C_X {A : Type*} [CommRing A] {σ σ' : Type} (j : σ) :
    flatten (C (X j) : MvPowerSeries σ' (MvPowerSeries σ A)) = X (Sum.inl j) := by
  classical
  ext d
  rw [coeff_flatten, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (sumExponentEquiv σ σ' d).1 = Finsupp.single j 1 ∧ (sumExponentEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp
    · rintro ⟨h1, h2⟩
      apply (sumExponentEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp
  by_cases h2 : (sumExponentEquiv σ σ' d).2 = 0
  · rw [if_pos h2, coeff_X]
    by_cases h1 : (sumExponentEquiv σ σ' d).1 = Finsupp.single j 1
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

noncomputable def additiveLaw (K : Type u) [Field K] (N : ℕ) : Fin N → MvPowerSeries (Fin N ⊕ Fin N) K :=
  fun i => X (Sum.inl i) + X (Sum.inr i)

theorem constantCoeff_additiveLaw (N : ℕ) (i : Fin N) : constantCoeff (additiveLaw K N i) = 0 := by
  simp [additiveLaw]

theorem hasSubst_additiveLaw (N : ℕ) : HasSubst (additiveLaw K N) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_additiveLaw N)

noncomputable def substAddAlgHom (k : Type u) [Field k] [Algebra k K] (N : ℕ) :
    MvPowerSeries (Fin N) K →ₐ[k] MvPowerSeries (Fin N ⊕ Fin N) K :=
  (substAlgHom (hasSubst_additiveLaw (K := K) N)).restrictScalars k

theorem substAddAlgHom_apply (N : ℕ) (F : MvPowerSeries (Fin N) K) : substAddAlgHom k N F = subst (additiveLaw K N) F := by
  rw [substAddAlgHom, AlgHom.restrictScalars_apply, coe_substAlgHom]

theorem constantCoeff_subst_additiveLaw (N : ℕ) (F : MvPowerSeries (Fin N) K) :
    constantCoeff (subst (additiveLaw K N) F) = constantCoeff F := by
  have hF : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have h0 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  conv_lhs => rw [hF]
  rw [subst_add (hasSubst_additiveLaw N), subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_additiveLaw N) (constantCoeff_additiveLaw N) h0, add_zero]

end AdditiveFormalGroupLaw

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.AdditiveFormalGroupLaw in
theorem mixedPresentationIsGroupLaw_of_uniqueOnPBasis (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] (hU : RingHomToPowerSeriesUniqueOnPBasis κ) : MixedPresentationIsGroupLaw κ := by
  intro K _ _ r C T p hS hp
  obtain ⟨hT, hε, e, hX, hθ, hω⟩ := hp
  have hfix : p.τ T = MvPowerSeries.C T := by rw [← hT]; exact p.apply_radius
  have key0 : (((mapCoeffsFlatten p.τ).comp p.τ : K →ₐ[(⊥ : Subfield κ)] MvPowerSeries (Fin p.N ⊕ Fin p.N) K) :
      K →+* MvPowerSeries (Fin p.N ⊕ Fin p.N) K) = ((substAddAlgHom (⊥ : Subfield κ) p.N).comp p.τ :
        K →ₐ[(⊥ : Subfield κ)] MvPowerSeries (Fin p.N ⊕ Fin p.N) K) := by
    refine hU K C hS (σ := Fin p.N ⊕ Fin p.N) _ _ (fun f => ?_) (fun f => ?_) (fun a => ?_)
    · change constantCoeff (((mapCoeffsFlatten p.τ).comp p.τ) f) = f
      rw [AlgHom.comp_apply, ← compExpansion_eq_mapCoeffsFlatten]
      exact isConstantCoeffSection_compExpansion (fun g => p.id0 g) (fun g => p.id0 g) f
    · change constantCoeff (((substAddAlgHom (⊥ : Subfield κ) p.N).comp p.τ) f) = f
      rw [AlgHom.comp_apply, substAddAlgHom_apply, constantCoeff_subst_additiveLaw, p.id0]
    · change ((mapCoeffsFlatten p.τ).comp p.τ) (C.allCoords a) = ((substAddAlgHom (⊥ : Subfield κ) p.N).comp p.τ) (C.allCoords a)
      rw [AlgHom.comp_apply, AlgHom.comp_apply, substAddAlgHom_apply]
      rcases a with i | a | b
      · simp only [MixedCoordinates.allCoords, Sum.elim_inl]
        rw [hX, mapCoeffsFlatten_C, hX, flatten_C_C, subst_C]
      · simp only [MixedCoordinates.allCoords, Sum.elim_inr, Sum.elim_inl]
        rw [hθ, map_add, map_mul, mapCoeffsFlatten_C, mapCoeffsFlatten_C, mapCoeffsFlatten_X, hθ, hfix, flatten_C_C,
          subst_add (hasSubst_additiveLaw _), subst_mul (hasSubst_additiveLaw _), subst_C, subst_C,
          subst_X (hasSubst_additiveLaw _)]
        rw [show (MvPowerSeries.C (MvPowerSeries.C (C.θ a) + MvPowerSeries.C T * X (e (Sum.inl a))) :
            MvPowerSeries (Fin p.N) (MvPowerSeries (Fin p.N) K)) =
            MvPowerSeries.C (MvPowerSeries.C (C.θ a)) + MvPowerSeries.C (MvPowerSeries.C T) *
              MvPowerSeries.C (X (e (Sum.inl a))) by rw [map_add, map_mul]]
        rw [← flattenHom_apply, map_add, map_mul, flattenHom_apply, flattenHom_apply, flattenHom_apply,
          flatten_C_C, flatten_C_C, flatten_C_X, additiveLaw]
        ring
      · simp only [MixedCoordinates.allCoords, Sum.elim_inr]
        rw [hω, map_add, mapCoeffsFlatten_C, mapCoeffsFlatten_X, hω,
          subst_add (hasSubst_additiveLaw _), subst_C, subst_X (hasSubst_additiveLaw _)]
        rw [show (MvPowerSeries.C (MvPowerSeries.C (C.ω b) + X (e (Sum.inr b))) :
            MvPowerSeries (Fin p.N) (MvPowerSeries (Fin p.N) K)) =
            MvPowerSeries.C (MvPowerSeries.C (C.ω b)) + MvPowerSeries.C (X (e (Sum.inr b))) by rw [map_add]]
        rw [← flattenHom_apply, map_add, flattenHom_apply, flattenHom_apply, flatten_C_C, flatten_C_X, additiveLaw]
        ring
  have key := AlgHom.coe_ringHom_injective key0
  intro f
  have hlaw : (fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then MvPowerSeries.C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) :
        MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) = additiveLaw K p.N := by
    funext i
    rw [hε i, if_neg Bool.false_ne_true, add_zero]
    rfl
  rw [hlaw, compExpansion_eq_mapCoeffsFlatten, ← substAddAlgHom_apply (k := (⊥ : Subfield κ)), ← AlgHom.comp_apply, key, AlgHom.comp_apply]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
