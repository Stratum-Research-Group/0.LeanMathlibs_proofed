import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTorusExtension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem prod_pow_eq_pow_degree {σ : Type} (d : σ →₀ ℕ) (c : K) : (d.prod fun _ m => c ^ m) = c ^ Finsupp.degree d := by
  classical
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem coeff_rescale_const {σ : Type} (c : K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => c) F) = c ^ Finsupp.degree d * coeff d F := by
  rw [coeff_rescale, prod_pow_eq_pow_degree]

theorem isScaledExtension_apply {σ : Type} {i : K →ₐ[k] K'} {u : K'} {q : SeriesAlgHom k K σ} {ψ : SeriesAlgHom k K' σ} (h : IsScaledExtension i u q ψ) (f : K) :
    ψ (i f) = rescale (fun _ => u) (MvPowerSeries.map (i : K →+* K') (q f)) := by
  ext d
  rw [coeff_rescale_const, coeff_map, h.2.1 f d]
  rfl

theorem rescale_const_X {σ : Type} (c : K) (a : σ) : rescale (fun _ : σ => c) (X a) = C c * X a := by
  classical
  ext d
  rw [coeff_rescale_const, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h
    simp
  · simp

theorem rescale_const_C {σ : Type} (c a : K) : rescale (fun _ : σ => c) (C a) = C a := by
  classical
  ext d
  rw [coeff_rescale_const, coeff_C]
  split_ifs with h
  · subst h
    simp
  · simp

theorem translatesCoords_of_isScaledExtension {σ : Type} {i : K →ₐ[k] K'} {u : K'} {q : SeriesAlgHom k K σ} {ψ : SeriesAlgHom k K' σ} (h : IsScaledExtension i u q ψ)
    {x : σ → K} {ε : σ → Bool} (ht : TranslatesCoords q x ε X 1) : TranslatesCoords ψ (fun a => i (x a)) ε X u := by
  intro a
  rw [isScaledExtension_apply h, ht a]
  split_ifs
  · simp [map_mul, map_add, rescale_const_X, rescale_const_C]
  · simp [map_add, rescale_const_X, rescale_const_C]

theorem isScaledExtension_eq_rescaleSeries {σ : Type} {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u]) {q : SeriesAlgHom k K σ} {ψ : SeriesAlgHom k K' σ}
    (h : IsScaledExtension i u q ψ) {q' : SeriesAlgHom k K' σ} (hq' : ExtendsFixing i ![u] q q') (hWeightedBoundProperties : WeightedBoundProperties k) (hm : IsDeformation q') :
    ∀ f, ψ f = rescaleSeries (fun _ => u) q' f := by
  obtain ⟨τ'', -, he⟩ := hWeightedBoundProperties.exists_deformation_eq_rescale q' (fun _ => u) hm
  have e : ψ = τ'' := by
    refine ExtendedPresentation.algHom_ext_of_adjoin_eq_top _ hV.2 ψ τ'' ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · rw [he, rescaleSeries, isScaledExtension_apply h, extendsFixing_apply_eq_map hq']
    · rw [Fin.fin_one_eq_zero a, he, rescaleSeries, hq'.2 0]
      simp only [Matrix.cons_val_fin_one]
      rw [h.2.2, rescale_const_C]
  intro f
  rw [e, he]

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
