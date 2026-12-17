import Desingularization.SemistableReduction.SeriesFamilies.PowDivVarsImage
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem coeff_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

theorem mapCoeffs_eq_map {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    mapCoeffs i F = MvPowerSeries.map (i : K →+* K') F := by
  ext d; rw [coeff_map, coeff_mapCoeffs]; rfl

theorem constantCoeff_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    constantCoeff (mapCoeffs i F) = i (constantCoeff F) := by
  rw [mapCoeffs_eq_map]; simp

theorem mapCoeffs_C {σ : Type} (i : K →ₐ[k] K') (x : K) : mapCoeffs i (C x : MvPowerSeries σ K) = C (i x) := by
  rw [mapCoeffs_eq_map]; simp

noncomputable def mapSeriesAlgHom {σ : Type} (i : K →ₐ[k] K') (τ : K →ₐ[k] MvPowerSeries σ K) :
    K →ₐ[k] MvPowerSeries σ K' :=
  { (MvPowerSeries.map (i : K →+* K')).comp (τ : K →+* MvPowerSeries σ K) with
    commutes' := fun c => by
      show MvPowerSeries.map (i : K →+* K') (τ (algebraMap k K c)) = _
      rw [τ.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      simp }

theorem mapSeriesAlgHom_apply {σ : Type} (i : K →ₐ[k] K') (τ : K →ₐ[k] MvPowerSeries σ K) (f : K) :
    mapSeriesAlgHom i τ f = mapCoeffs i (τ f) := by
  rw [mapCoeffs_eq_map]; rfl

theorem exists_isDeformation_extending_mapCoeffs (hDeformationExtension : DeformationExtensionProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation k K) :
    ∃ τ' : K' →ₐ[k] MvPowerSeries (Fin p.N) K', IsDeformation τ' ∧ (∀ f, τ' (i f) = mapCoeffs i (p.τ f)) ∧
      ∀ a, τ' (v a) = C (v a) := by
  obtain ⟨τ', h1, h2, h3⟩ := hDeformationExtension.ext i v (mapSeriesAlgHom i p.τ) (fun a => C (v a)) hQ.2.1 hQ.2.2
    (fun f => by rw [mapSeriesAlgHom_apply, constantCoeff_mapCoeffs, p.id0]) (fun a => by simp)
  exact ⟨τ', h1, fun f => by rw [h2, mapSeriesAlgHom_apply], h3⟩

noncomputable def liftPresentation (hDeformationExtension : DeformationExtensionProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) : LocalPresentation k K' where
  N := p.N
  τ := Classical.choose (exists_isDeformation_extending_mapCoeffs hDeformationExtension i v N hQ p)
  id0 := (Classical.choose_spec (exists_isDeformation_extending_mapCoeffs hDeformationExtension i v N hQ p)).1
  T := i p.T
  ε := p.ε
  expand_radius := by rw [(Classical.choose_spec (exists_isDeformation_extending_mapCoeffs hDeformationExtension i v N hQ p)).2.1, p.expand_radius, mapCoeffs_C]

section
variable (hDeformationExtension : DeformationExtensionProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation k K)

theorem liftPresentation_numVars : (liftPresentation hDeformationExtension i v N hQ p).N = p.N := rfl
theorem liftPresentation_radius : (liftPresentation hDeformationExtension i v N hQ p).T = i p.T := rfl
theorem liftPresentation_multiplicative : (liftPresentation hDeformationExtension i v N hQ p).ε = p.ε := rfl
theorem liftPresentation_expand_map (f : K) : (liftPresentation hDeformationExtension i v N hQ p).τ (i f) = mapCoeffs i (p.τ f) :=
  (Classical.choose_spec (exists_isDeformation_extending_mapCoeffs hDeformationExtension i v N hQ p)).2.1 f
theorem liftPresentation_expand_vars (a : ι) : (liftPresentation hDeformationExtension i v N hQ p).τ (v a) = C (v a) :=
  (Classical.choose_spec (exists_isDeformation_extending_mapCoeffs hDeformationExtension i v N hQ p)).2.2 a
theorem isDeformation_liftPresentation_expand : IsDeformation (liftPresentation hDeformationExtension i v N hQ p).τ :=
  (Classical.choose_spec (exists_isDeformation_extending_mapCoeffs hDeformationExtension i v N hQ p)).1

theorem inducesFixing_liftPresentation : InducesFixing i v p (liftPresentation hDeformationExtension i v N hQ p) := by
  refine ⟨⟨rfl, fun a => rfl, ⟨Algebra.mem_top, rfl⟩, fun f d => ⟨Algebra.mem_top, ?_⟩⟩, liftPresentation_expand_vars hDeformationExtension i v N hQ p⟩
  show coeff d ((liftPresentation hDeformationExtension i v N hQ p).τ (i f)) = i (coeff _ (p.τ f))
  rw [liftPresentation_expand_map]
  change i (coeff (d : Fin p.N →₀ ℕ) (p.τ f)) =
    i (coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) (d : Fin p.N →₀ ℕ)) (p.τ f))
  rw [finCongr_refl]
  exact congrArg (fun e : Fin p.N →₀ ℕ => i (coeff e (p.τ f))) (Finsupp.equivMapDomain_refl _).symm
end

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
