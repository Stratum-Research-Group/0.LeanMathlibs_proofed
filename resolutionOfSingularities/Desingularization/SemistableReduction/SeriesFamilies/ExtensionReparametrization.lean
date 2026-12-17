import Desingularization.SemistableReduction.SeriesFamilies.CubeChartCoeffPreservation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem isReparametrization_mapCoeffs (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hRR : R.map i ≤ R')
    {n n' : ℕ} (c : Fin n → MvPowerSeries (Fin n') K) (hc : IsReparametrization R c) :
    IsReparametrization R' (fun j => mapCoeffs i (c j)) := by
  obtain ⟨hc1, hN, hdet⟩ := hc
  refine ⟨fun j => ⟨fun d => ?_, ?_⟩, hN, ?_⟩
  · rw [coeff_mapCoeffs]
    exact hRR ⟨_, (hc1 j).1 d, rfl⟩
  · rw [constantCoeff_mapCoeffs, (hc1 j).2, map_zero]
  · have e : Matrix.det (Matrix.of fun j l : Fin n =>
          coeff (Finsupp.single (Fin.cast hN.symm l) 1) (mapCoeffs i (c j))) =
        i (Matrix.det (Matrix.of fun j l : Fin n =>
          coeff (Finsupp.single (Fin.cast hN.symm l) 1) (c j))) := by
      rw [AlgHom.map_det]
      congr 1
    rw [e]
    have hU := isUnitIn_map i hdet
    exact ⟨hRR hU.1, hU.2.1, hRR hU.2.2⟩

theorem extension_eq_subst_mapCoeffs_of_eq_subst (hDeformationExtension : DeformationExtensionProperties k) (i : K →ₐ[k] K') (v : ι → K')
    (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) {n n' : ℕ}
    (τ₁ : K →ₐ[k] MvPowerSeries (Fin n) K) (τ₂ : K →ₐ[k] MvPowerSeries (Fin n') K)
    (τ₁' : K' →ₐ[k] MvPowerSeries (Fin n) K') (τ₂' : K' →ₐ[k] MvPowerSeries (Fin n') K')
    (c : Fin n → MvPowerSeries (Fin n') K) (hc0 : ∀ j, constantCoeff (c j) = 0)
    (hc : ∀ f, τ₂ f = subst c (τ₁ f)) (hi₁ : ∀ f, τ₁' (i f) = mapCoeffs i (τ₁ f)) (hi₂ : ∀ f, τ₂' (i f) = mapCoeffs i (τ₂ f))
    (hv₁ : ∀ a, τ₁' (v a) = C (v a)) (hv₂ : ∀ a, τ₂' (v a) = C (v a)) :
    ∀ f, τ₂' f = subst (fun j => mapCoeffs i (c j)) (τ₁' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n') K') := NoZeroDivisors.to_isDomain _
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hs' : HasSubst (fun j => mapCoeffs i (c j)) :=
    hasSubst_of_constantCoeff_zero (fun j => by rw [constantCoeff_mapCoeffs, hc0, map_zero])
  let ψ : K' →ₐ[k] MvPowerSeries (Fin n') K' := ((substAlgHom hs').restrictScalars k).comp τ₁'
  have hψ : ∀ f, ψ f = subst (fun j => mapCoeffs i (c j)) (τ₁' f) := fun f => by simp [ψ]
  have key := hDeformationExtension.hom_ext (Set.range i ∪ Set.range v) τ₂' ψ hQ2 (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hψ, hi₂, hi₁, hc, mapCoeffs_eq_map, map_subst hs, mapCoeffs_eq_map]
      congr 1
    · rw [hψ, hv₂, hv₁]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]; simp
      rw [e, ← coe_substAlgHom hs', AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      simp)
  intro f
  rw [key, hψ]

theorem isChart_away_and_cubeChart_spec (hB : SubalgebraSpectrumProperties k) (hCubeChartsOverPrincipalChart : CubeChartsOverPrincipalChart k) (i : K →ₐ[k] K') [Fintype ι] (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hI : Desingularization.LogRegularModels.IsCoherentIdeal X π)
    {A₀ : Subalgebra k K} (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀) (hA₀X : Desingularization.LogRegularModels.spec A₀ ⊆ X) {h : K} (hh : h ∈ A₀) (h0 : h ≠ 0)
    {g : K} (hg : g ∈ away A₀ h) (hg0 : g ≠ 0) (hπ : ∀ R ∈ Desingularization.LogRegularModels.spec (away A₀ h), π R = Desingularization.LogRegularModels.spanIn R {g}) :
    Desingularization.LogRegularModels.IsAffineChart (away A₀ h) ∧ Desingularization.LogRegularModels.spec (away A₀ h) = {R ∈ Desingularization.LogRegularModels.spec A₀ | IsUnitIn R h} ∧ Desingularization.LogRegularModels.IsAffineChart (cubeChartOfGenerator i (away A₀ h) g v N) ∧
      Desingularization.LogRegularModels.spec (cubeChartOfGenerator i (away A₀ h) g v N) =
        {R' | R' ∈ cubeExtensionSpace i X π v N ∧ ∃ R ∈ Desingularization.LogRegularModels.spec (away A₀ h), Desingularization.LogRegularModels.Dominates R' (R.map i)} := by
  obtain ⟨hc, hs⟩ := hB.away_chart hA₀ hh h0
  have hsX : Desingularization.LogRegularModels.spec (away A₀ h) ⊆ X := fun R hR =>
    hA₀X (hs ▸ hR : R ∈ {R ∈ Desingularization.LogRegularModels.spec A₀ | IsUnitIn R h}).1
  obtain ⟨h1, h2, -⟩ := hCubeChartsOverPrincipalChart i ι v N X π (away A₀ h) g hQ hX hI hc hsX hg hg0 hπ
  exact ⟨hc, hs, h1, h2⟩

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
