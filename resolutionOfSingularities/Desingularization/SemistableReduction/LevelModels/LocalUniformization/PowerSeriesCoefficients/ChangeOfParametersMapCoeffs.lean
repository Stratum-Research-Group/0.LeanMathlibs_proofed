import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LiftedPresentationOnCubeChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem isChangeOfParameters_mapCoeffs [Fintype ι] (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hRR : R.map (i.restrictScalars vk.integer) ≤ R')
    {n n' : ℕ} (c : Fin n → MvPowerSeries (Fin n') K) (hc : IsChangeOfParameters R c) :
    IsChangeOfParameters R' (fun j => mapCoeffs i (c j)) := by
  obtain ⟨hc1, hN, hdet⟩ := hc
  refine ⟨fun j => ⟨fun d => ?_, ?_, ?_⟩, hN, ?_⟩
  · rw [coeff_mapCoeffs]
    exact hRR ⟨_, (hc1 j).1 d, rfl⟩
  · rw [constantCoeff_mapCoeffs, (hc1 j).2.1, map_zero]
  · obtain ⟨K₀, hK₀, hd⟩ := (hc1 j).2.2
    refine ⟨_, isFieldOfDefinition_cube vk i ι v N hQ K₀ hK₀, fun d => ?_⟩
    rw [coeff_mapCoeffs]
    exact Subfield.subset_closure (Or.inl ⟨_, hd d, rfl⟩)
  · have e : Matrix.det (Matrix.of fun j l : Fin n => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (mapCoeffs i (c j))) =
        i (Matrix.det (Matrix.of fun j l : Fin n => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (c j))) := by
      rw [AlgHom.map_det]
      congr 1
    rw [e]
    have hu := isUnitIn_map i hdet
    exact ⟨hRR hu.1, hu.2.1, hRR hu.2.2⟩

theorem expansion_eq_subst_mapCoeffs_of_extends (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (i : K →ₐ[k] K') (v : ι → K')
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
  have key := hPowerSeriesExtension.hom_ext (Set.range i ∪ Set.range v) τ₂' ψ hQ2 (by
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

theorem isAffineChart_cubeChartOfGenerator_away (hB : SpecLocalizationProperties vk) (hCubeChartsOverPrincipal : CubeChartsOverPrincipalChart vk) (i : K →ₐ[k] K') [Fintype ι] (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) {X : ModelSpace vk K} {π : IdealSheaf vk K} (hX : IsSeparatedVariety X) (hI : IsCoherentIdealSheaf X π)
    {A₀ : Subalgebra vk.integer K} (hA₀ : GlobalPrincipalization.IsAffineChart A₀) (hA₀X : spec A₀ ⊆ X) {h : K} (hh : h ∈ A₀) (h0 : h ≠ 0)
    {g : K} (hg : g ∈ away A₀ h) (hg0 : g ≠ 0) (hπ : ∀ R ∈ spec (away A₀ h), π R = span R {g}) :
    GlobalPrincipalization.IsAffineChart (away A₀ h) ∧ spec (away A₀ h) = {R ∈ spec A₀ | IsUnitIn R h} ∧ GlobalPrincipalization.IsAffineChart (cubeChartOfGenerator i (away A₀ h) g v N) ∧
      spec (cubeChartOfGenerator i (away A₀ h) g v N) =
        {R' | R' ∈ cubeModelSpace i X π v N ∧ ∃ R ∈ spec (away A₀ h), Dominates R' (R.map (i.restrictScalars vk.integer))} := by
  obtain ⟨hc, hs⟩ := hB.away_chart hA₀ hh h0
  have hsX : spec (away A₀ h) ⊆ X := fun R hR => hA₀X (hs ▸ hR : R ∈ {R ∈ spec A₀ | IsUnitIn R h}).1
  obtain ⟨h1, h2, -⟩ := hCubeChartsOverPrincipal i ι v N X π (away A₀ h) g hQ hX hI hc hsX hg hg0 hπ
  exact ⟨hc, hs, h1, h2⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
