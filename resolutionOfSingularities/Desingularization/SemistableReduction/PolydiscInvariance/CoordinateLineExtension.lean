import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateIndexLift
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.VarsFactorThroughRatFunc
universe u
variable (k : Type u) [Field k]

theorem coordinateLineExtends : CoordinateLineExtends k := by
  intro K K' _ _ _ _ η η' C C' i s v hr hc hd hV hx hy hW l α α' hα hE
  have hmap : ∀ f, α' (i f) = MvPowerSeries.map (i : K →+* K') (α f) := by
    intro f
    refine MvPowerSeries.ext fun d => ?_
    rw [hE.1, coeff_map]
    rfl
  have ht : ∀ l0, C'.coord (liftCoordinateIndex hr hc hd l0) = i (C.coord l0) := by
    rintro (a | a | a)
    · show C'.x _ = _
      rw [hx]
      simp [LogCoordinateSystem.coord]
    · show C'.y _ = _
      rw [hy]
      simp [LogCoordinateSystem.coord]
    · show C'.W _ = _
      rw [hW]
      simp [LogCoordinateSystem.coord]
  have he : ∀ l0, C'.isMonomialIndex (liftCoordinateIndex hr hc hd l0) = C.isMonomialIndex l0 := by
    rintro (a | a | a) <;> rfl
  refine ⟨ExtendedPresentation.isDeformation_of_extendsFixing hV hα.1 hE, fun j => ?_⟩
  rcases exists_liftCoordinateIndex_or_eq_natAdd hr hc hd j with ⟨l0, rfl⟩ | ⟨b, rfl⟩
  · rw [ht, hmap, hα.2 l0, he]
    by_cases h : l0 = l
    · subst h
      rw [if_pos rfl, if_pos rfl]
      split_ifs <;> simp [map_mul, map_add]
    · have h' : liftCoordinateIndex hr hc hd l0 ≠ liftCoordinateIndex hr hc hd l :=
        fun e => h (liftCoordinateIndex_injective hr hc hd e)
      rw [if_neg h, if_neg h']
      simp
  · have hb : C'.coord (Sum.inl (Fin.cast hr.symm (Fin.natAdd C.r b))) = v b := by
      show C'.x _ = _
      rw [hx]
      simp
    rw [hb, hE.2 b, if_neg (natAdd_ne_liftCoordinateIndex hr hc hd b l)]

end Desingularization.SemistableReduction.CubeTranslations
