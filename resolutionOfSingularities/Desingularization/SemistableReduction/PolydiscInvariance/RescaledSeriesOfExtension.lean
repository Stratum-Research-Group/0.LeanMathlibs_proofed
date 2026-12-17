import Desingularization.SemistableReduction.PolydiscInvariance.MonomialChartPreservation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem translatesCoords_of_extendsFixing {σ ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {q : K → MvPowerSeries σ K} {q' : SeriesAlgHom k K' σ}
    (hq : ExtendsFixing i v q q') {x : σ → K} {ε : σ → Bool} (ht : TranslatesCoords q x ε X 1) :
    TranslatesCoords q' (fun a => i (x a)) ε X 1 := by
  intro a
  rw [extendsFixing_apply_eq_map hq, ht a]
  split_ifs <;> simp [map_mul, map_add]

theorem coeff_rescaleSeries_of_extendsFixing {σ ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : SeriesAlgHom k K' σ}
    (hτ : ExtendsFixing i v τ τ') (h f : K) (d : σ →₀ ℕ) :
    coeff d (rescaleSeries (fun _ => i h) τ' (i f)) = i (coeff d (rescaleSeries (fun _ => h) τ f)) := by
  simp only [rescaleSeries, coeff_rescale_const, hτ.1 f d, map_mul, map_pow]

theorem preservesCoeffs_rescaleSeries_map_of_extendsFixing {σ ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : SeriesAlgHom k K' σ}
    (hτ : ExtendsFixing i v τ τ') {h : K} {R : Subalgebra k K} (hk : PreservesCoeffs (rescaleSeries (fun _ => h) τ) (R : Set K)) :
    PreservesCoeffs (rescaleSeries (fun _ => i h) τ') ((R.map i : Subalgebra k K') : Set K') := by
  intro f hf d
  obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
  rw [coeff_rescaleSeries_of_extendsFixing hτ]
  exact Subalgebra.mem_map.2 ⟨_, hk g hg d, rfl⟩

theorem mapsToUnitMultiple_rescaleSeries_map_of_extendsFixing {σ ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : SeriesAlgHom k K' σ}
    (hτ : ExtendsFixing i v τ τ') {h m : K} {R : Subalgebra k K} (hs : MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => h) τ) m) :
    MapsToUnitMultiple ((R.map i : Subalgebra k K') : Set K') (rescaleSeries (fun _ => i h) τ') (i m) := by
  obtain ⟨U, hU, hU0, he⟩ := hs
  refine ⟨MvPowerSeries.map (i : K →+* K') U, fun d => ?_, ?_, ?_⟩
  · rw [coeff_map]
    exact Subalgebra.mem_map.2 ⟨_, hU d, rfl⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hU0, map_one]
  · ext d
    have h1 : i (coeff d (rescaleSeries (fun _ => h) τ m)) = i (coeff d (C m * U)) := by rw [he]
    rw [coeff_rescaleSeries_of_extendsFixing hτ, h1, coeff_C_mul, coeff_C_mul, map_mul, coeff_map]
    rfl

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
