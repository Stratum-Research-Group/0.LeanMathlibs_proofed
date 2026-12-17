import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ImageRegularChart
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

namespace ImageDirection
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem transportToImage_eq_of_coordinate [Desingularization.PerfectBaseField k] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (C : LogCoordinateSystem η) (l : C.CoordinateIndex) (α : SeriesAlgHom k K Unit)
    (hax : C.IsCoordinateTranslation l α) (i : C.CoordinateIndex) (f n : L) (hf : (f : Ω) = (imageRegularChart hP hL C).coordinates i)
    (hn : (n : Ω) = (imageRegularChart hP hL C).logParametersOrOne i) :
    transportToImage hL α f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0) := by
  rw [imageRegularChart_coordinates] at hf
  have hf' : (equivImage hL).symm f = C.coord i := equivImage_symm_eq hL hf
  have hfe : f = equivImage hL (C.coord i) := by rw [← hf', AlgEquiv.apply_symm_apply]
  rw [transportToImage_apply, hf', hax.2 i]
  by_cases h : i = l
  · subst h
    simp only [if_true]
    rcases i with i | i | i
    · have hne : n = f := by
        apply Subtype.ext; rw [hn, hf]; rfl
      rw [hne]
      change MvPowerSeries.map _ (MvPowerSeries.C (C.coord (Sum.inl i)) * (1 + X ())) = _
      rw [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X, mul_add, mul_one, hfe]
      rfl
    · have hne : n = 1 := by
        apply Subtype.ext; rw [hn]; rfl
      rw [hne]
      change MvPowerSeries.map _ (MvPowerSeries.C (C.coord (Sum.inr (Sum.inl i))) + X ()) = _
      rw [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hfe, map_one, one_mul]
      rfl
    · have hne : n = 1 := by
        apply Subtype.ext; rw [hn]; rfl
      rw [hne]
      change MvPowerSeries.map _ (MvPowerSeries.C (C.coord (Sum.inr (Sum.inr i))) + X ()) = _
      rw [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hfe, map_one, one_mul]
      rfl
  · simp only [h, if_false, add_zero]
    rw [MvPowerSeries.map_C, hfe]
    rfl

noncomputable def imageDirection [Desingularization.PerfectBaseField k] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (C : LogCoordinateSystem η) (l : C.CoordinateIndex)
    (α : SeriesAlgHom k K Unit) (hax : C.IsCoordinateTranslation l α) (cap : ℝ) (h0 : 0 < cap) (h1 : cap < 1) : CoordinateTranslation L where
  σ := imageRegularChart hP hL C
  l := l
  τ := transportToImage hL α
  id0 := constantCoeff_transportToImage hL α hax.1
  apply_coord := fun i f n hf hn => transportToImage_eq_of_coordinate hP hL C l α hax i f n hf hn
  cap := cap
  cap_pos := h0
  cap_lt := h1

theorem isImageDirection_imageDirection [Desingularization.PerfectBaseField k] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (C : LogCoordinateSystem η) (l : C.CoordinateIndex)
    (α : SeriesAlgHom k K Unit) (hax : C.IsCoordinateTranslation l α) (cap : ℝ) (h0 : 0 < cap) (h1 : cap < 1) :
    IsImageDirection P α (imageDirection hP hL C l α hax cap h0 h1) := by
  intro f z hz n
  change ((PowerSeries.coeff n (transportToImage hL α z) : L) : Ω) = _
  rw [coeff_transportToImage, coe_equivImage_apply, equivImage_symm_eq hL hz]

theorem radiusPow_unit (t : ℝ) (d : Unit →₀ ℕ) : radiusPow (fun _ => t) d = t ^ d () := by
  rw [radiusPow, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

theorem single_unit_apply_eq (d : Unit →₀ ℕ) : Finsupp.single () (d ()) = d := by
  ext; simp

theorem isNormNonincreasing_imageDirection_iff [Desingularization.PerfectBaseField k] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (C : LogCoordinateSystem η) (l : C.CoordinateIndex)
    (α : SeriesAlgHom k K Unit) (hax : C.IsCoordinateTranslation l α) (cap : ℝ) (h0 : 0 < cap) (h1 : cap < 1) (t : ℝ) :
    (imageDirection hP hL C l α hax cap h0 h1).IsNormNonincreasing t ↔ IsInvariantUnderPolydisc η (fun _ => t) α := by
  have hn : ∀ (z : L) (a : ℕ), ‖((PowerSeries.coeff a (transportToImage hL α z) : L) : Ω)‖ =
      η.v (coeff (Finsupp.single () a) (α ((equivImage hL).symm z))) := by
    intro z a; rw [coeff_transportToImage, coe_equivImage_apply, hP.2]
  have hz : ∀ z : L, ‖(z : Ω)‖ = η.v ((equivImage hL).symm z) := by
    intro z; rw [← hP.2, apply_equivImage_symm hL z]
  constructor
  · intro hF f _
    refine ⟨fun d => by rw [hP.1]; exact Algebra.mem_top, fun d => ?_⟩
    have := hF (equivImage hL f) (d ())
    change ‖((PowerSeries.coeff (d ()) (transportToImage hL α (equivImage hL f)) : L) : Ω)‖ * t ^ d () ≤ _ at this
    rw [hn, hz, AlgEquiv.symm_apply_apply, single_unit_apply_eq] at this
    rw [radiusPow_unit]; exact this
  · intro hR z a
    change ‖((PowerSeries.coeff a (transportToImage hL α z) : L) : Ω)‖ * t ^ a ≤ _
    rw [hn, hz]
    have := (hR ((equivImage hL).symm z) (by rw [hP.1]; exact Algebra.mem_top)).2 (Finsupp.single () a)
    rw [radiusPow_unit, Finsupp.single_eq_same] at this
    exact this
end ImageDirection

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsImageDirectionWithSameRadii : ExistsImageDirectionWithSameRadii k := by
  intro K _ _ Ω _ _ _ _ η P L σ l α cap hP hL hax h0 h1
  exact ⟨ImageDirection.imageDirection hP hL σ l α hax cap h0 h1, rfl, ImageDirection.isImageDirection_imageDirection hP hL σ l α hax cap h0 h1,
    fun t _ => ImageDirection.isNormNonincreasing_imageDirection_iff hP hL σ l α hax cap h0 h1 t⟩
end Desingularization.SemistableReduction.CubeTranslations
