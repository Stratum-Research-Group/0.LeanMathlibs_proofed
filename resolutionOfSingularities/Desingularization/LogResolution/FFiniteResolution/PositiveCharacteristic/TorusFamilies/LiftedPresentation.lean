import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeAlgebraAdjoinRange
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem coeff_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

theorem mapCoeffs_eq_map {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    mapCoeffs i F = MvPowerSeries.map (i : K →+* K') F := by
  ext d
  rw [coeff_map, coeff_mapCoeffs]
  rfl

theorem constantCoeff_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    constantCoeff (mapCoeffs i F) = i (constantCoeff F) := by
  rw [mapCoeffs_eq_map]
  simp

theorem mapCoeffs_C {σ : Type} (i : K →ₐ[k] K') (x : K) : mapCoeffs i (C x : MvPowerSeries σ K) = C (i x) := by
  rw [mapCoeffs_eq_map]
  simp

noncomputable def mapSeriesHom {σ : Type} (i : K →ₐ[k] K') (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) :
    K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
  { (MvPowerSeries.map (i : K →+* K')).comp (τ : K →+* MvPowerSeries σ K) with
    commutes' := Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot (k := k) _ }

theorem mapSeriesHom_apply {σ : Type} (i : K →ₐ[k] K') (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (f : K) :
    mapSeriesHom i τ f = mapCoeffs i (τ f) := by
  rw [mapCoeffs_eq_map]
  rfl

theorem exists_isConstantCoeffSection_extension (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation k K) :
    ∃ τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin p.N) K', IsConstantCoeffSection τ' ∧ (∀ f, τ' (i f) = mapCoeffs i (p.τ f)) ∧
      ∀ a, τ' (v a) = C (v a) := by
  obtain ⟨τ', h1, h2, h3⟩ := hPowerSeriesHomExt.ext i v (mapSeriesHom i p.τ) (fun a => C (v a)) hQ.2.1 hQ.2.2
    (fun f => by rw [mapSeriesHom_apply, constantCoeff_mapCoeffs, p.id0]) (fun a => by simp)
  exact ⟨τ', h1, fun f => by rw [h2, mapSeriesHom_apply], h3⟩

noncomputable def liftPres (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) : LocalPresentation k K' where
  N := p.N
  τ := Classical.choose (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)
  id0 := (Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).1
  T := i p.T
  ε := p.ε
  apply_radius := by rw [(Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).2.1, p.apply_radius, mapCoeffs_C]

section
variable (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation k K)

theorem liftPres_numVars : (liftPres hPowerSeriesHomExt i v N hQ p).N = p.N := rfl
theorem liftPres_radius : (liftPres hPowerSeriesHomExt i v N hQ p).T = i p.T := rfl
theorem liftPres_isMultiplicative : (liftPres hPowerSeriesHomExt i v N hQ p).ε = p.ε := rfl
theorem liftPres_expansion_map (f : K) : (liftPres hPowerSeriesHomExt i v N hQ p).τ (i f) = mapCoeffs i (p.τ f) :=
  (Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).2.1 f
theorem liftPres_expansion_var (a : ι) : (liftPres hPowerSeriesHomExt i v N hQ p).τ (v a) = C (v a) :=
  (Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).2.2 a
theorem isConstantCoeffSection_liftPres : IsConstantCoeffSection (liftPres hPowerSeriesHomExt i v N hQ p).τ :=
  (Classical.choose_spec (exists_isConstantCoeffSection_extension hPowerSeriesHomExt i v N hQ p)).1

theorem liftPres_inducesFixingVariables : InducesFixingVariables i v p (liftPres hPowerSeriesHomExt i v N hQ p) := by
  refine ⟨⟨rfl, fun a => rfl, ⟨Algebra.mem_top, rfl⟩, fun f d => ⟨Algebra.mem_top, ?_⟩⟩, liftPres_expansion_var hPowerSeriesHomExt i v N hQ p⟩
  show coeff d ((liftPres hPowerSeriesHomExt i v N hQ p).τ (i f)) = i (coeff _ (p.τ f))
  rw [liftPres_expansion_map]
  change i (coeff (d : Fin p.N →₀ ℕ) (p.τ f)) =
    i (coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) (d : Fin p.N →₀ ℕ)) (p.τ f))
  rw [finCongr_refl]
  exact congrArg (fun e : Fin p.N →₀ ℕ => i (coeff e (p.τ f))) (Finsupp.equivMapDomain_refl _).symm
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
