import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCoordinatesSpanningAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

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

noncomputable def mapSeriesAlgHom {σ : Type} (i : K →ₐ[k] K') (τ : K →ₐ[k] MvPowerSeries σ K) :
    K →ₐ[k] MvPowerSeries σ K' :=
  { (MvPowerSeries.map (i : K →+* K')).comp (τ : K →+* MvPowerSeries σ K) with
    commutes' := fun c => by
      show MvPowerSeries.map (i : K →+* K') (τ (algebraMap k K c)) = _
      rw [τ.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      simp }

theorem mapSeriesAlgHom_apply {σ : Type} (i : K →ₐ[k] K') (τ : K →ₐ[k] MvPowerSeries σ K) (f : K) :
    mapSeriesAlgHom i τ f = mapCoeffs i (τ f) := by
  rw [mapCoeffs_eq_map]
  rfl

theorem exists_isDeformationMap_extending (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation vk K) :
    ∃ τ' : K' →ₐ[k] MvPowerSeries (Fin p.N) K', IsDeformationMap τ' ∧ (∀ f, τ' (i f) = mapCoeffs i (p.τ f)) ∧
      ∀ a, τ' (v a) = C (v a) := by
  obtain ⟨τ', h1, h2, h3⟩ := hPowerSeriesExtension.ext i v (mapSeriesAlgHom i p.τ) (fun a => C (v a)) hQ.2.1 hQ.2.2
    (fun f => by rw [mapSeriesAlgHom_apply, constantCoeff_mapCoeffs, p.id0]) (fun a => by simp)
  exact ⟨τ', h1, fun f => by rw [h2, mapSeriesAlgHom_apply], h3⟩

theorem mapsFieldOfDefinitionToPowerSeries_of_extends [Fintype ι] (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation vk K)
    (τ' : K' →ₐ[k] MvPowerSeries (Fin p.N) K') (h0 : IsDeformationMap τ') (h1 : ∀ f, τ' (i f) = mapCoeffs i (p.τ f))
    (h2 : ∀ a, τ' (v a) = C (v a)) : MapsFieldOfDefinitionToPowerSeries vk τ' := by
  classical
  obtain ⟨K₀, hK₀, hp⟩ := p.lev
  refine ⟨_, isFieldOfDefinition_cube vk i ι v N hQ K₀ hK₀, fun f hf => ?_⟩
  induction hf using Subfield.closure_induction with
  | mem x hx =>
    intro d
    rcases hx with ⟨g, hg, rfl⟩ | ⟨a, rfl⟩
    · rw [h1, coeff_mapCoeffs]
      exact Subfield.subset_closure (Or.inl ⟨_, hp g hg d, rfl⟩)
    · rw [h2, coeff_C]
      split_ifs
      · exact Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
      · exact Subfield.zero_mem _
  | one =>
    intro d
    rw [map_one, coeff_one]
    split_ifs
    · exact Subfield.one_mem _
    · exact Subfield.zero_mem _
  | add x y _ _ hx hy =>
    intro d
    rw [map_add, map_add]
    exact Subfield.add_mem _ (hx d) (hy d)
  | neg x _ hx =>
    intro d
    rw [map_neg, map_neg]
    exact Subfield.neg_mem _ (hx d)
  | inv x _ hx =>
    by_cases hx0 : x = 0
    · intro d
      rw [hx0, inv_zero, map_zero, map_zero]
      exact Subfield.zero_mem _
    · let F₀ : MvPowerSeries (Fin p.N) (Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v)) :=
        fun d => ⟨coeff d (τ' x), hx d⟩
      have hF : MvPowerSeries.map (Subfield.subtype _) F₀ = τ' x := by
        ext d
        rw [coeff_map]
        rfl
      have hc : constantCoeff F₀ ≠ 0 := by
        intro h
        apply hx0
        rw [← h0 x, ← hF, constantCoeff_map, h, map_zero]
      have e1 : τ' x * MvPowerSeries.map (Subfield.subtype _) F₀⁻¹ = 1 := by
        rw [← hF, ← map_mul, MvPowerSeries.mul_inv_cancel _ hc, map_one]
      have e2 : τ' x * τ' x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have hne : τ' x ≠ 0 := by
        intro h
        rw [h, zero_mul] at e2
        exact zero_ne_one e2
      intro d
      rw [mul_left_cancel₀ hne (e2.trans e1.symm), coeff_map]
      exact (coeff d F₀⁻¹).2
  | mul x y _ _ hx hy =>
    intro d
    rw [map_mul, coeff_mul]
    exact Subfield.sum_mem _ fun q _ => Subfield.mul_mem _ (hx _) (hy _)

noncomputable def liftPresentation [Fintype ι] (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation vk K) : LocalPresentation vk K' where
  N := p.N
  τ := Classical.choose (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)
  id0 := (Classical.choose_spec (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)).1
  T := i p.T
  ε := p.ε
  expansion_radius := by rw [(Classical.choose_spec (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)).2.1, p.expansion_radius, mapCoeffs_C]
  lev := mapsFieldOfDefinitionToPowerSeries_of_extends i v N hQ p _ (Classical.choose_spec (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)).1
    (Classical.choose_spec (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)).2.1 (Classical.choose_spec (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)).2.2

section
variable [Fintype ι] (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (p : LocalPresentation vk K)

theorem liftPresentation_numVars : (liftPresentation hPowerSeriesExtension i v N hQ p).N = p.N := rfl

theorem liftPresentation_radius : (liftPresentation hPowerSeriesExtension i v N hQ p).T = i p.T := rfl

theorem liftPresentation_multiplicativeLaw : (liftPresentation hPowerSeriesExtension i v N hQ p).ε = p.ε := rfl

theorem liftPresentation_expansion_map (f : K) : (liftPresentation hPowerSeriesExtension i v N hQ p).τ (i f) = mapCoeffs i (p.τ f) :=
  (Classical.choose_spec (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)).2.1 f

theorem liftPresentation_expansion_cubeVariable (a : ι) : (liftPresentation hPowerSeriesExtension i v N hQ p).τ (v a) = C (v a) :=
  (Classical.choose_spec (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)).2.2 a

theorem isDeformationMap_liftPresentation_expansion : IsDeformationMap (liftPresentation hPowerSeriesExtension i v N hQ p).τ :=
  (Classical.choose_spec (exists_isDeformationMap_extending hPowerSeriesExtension i v N hQ p)).1

theorem extendsPresentationFixingVars_liftPresentation : ExtendsPresentationFixingVars i v p (liftPresentation hPowerSeriesExtension i v N hQ p) := by
  refine ⟨⟨rfl, fun a => rfl, ⟨Algebra.mem_top, rfl⟩, fun f d => ⟨Algebra.mem_top, ?_⟩⟩, liftPresentation_expansion_cubeVariable hPowerSeriesExtension i v N hQ p⟩
  show coeff d ((liftPresentation hPowerSeriesExtension i v N hQ p).τ (i f)) = i (coeff _ (p.τ f))
  rw [liftPresentation_expansion_map]
  change i (coeff (d : Fin p.N →₀ ℕ) (p.τ f)) =
    i (coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) (d : Fin p.N →₀ ℕ)) (p.τ f))
  rw [finCongr_refl]
  exact congrArg (fun e : Fin p.N →₀ ℕ => i (coeff e (p.τ f))) (Finsupp.equivMapDomain_refl _).symm

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
