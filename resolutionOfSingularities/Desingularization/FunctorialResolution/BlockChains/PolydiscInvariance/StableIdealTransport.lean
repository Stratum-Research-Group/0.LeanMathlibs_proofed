import Desingularization.SemistableReduction.PolydiscInvariance.StableIdealTransport
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeFrameCorrespondence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isStable_mapIdeal (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hDeformationExtensionProperties : BallFamilies.DeformationExtensionProperties k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) {A B B' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K}
    {i' : A.K →ₐ[k] B'.K} {ι ι' : Type} [Fintype ι] [Fintype ι'] {v : ι → B.K} {v' : ι' → B'.K} {N : ι → ℕ}
    (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (κ : B.K ≃ₐ[k] B'.K) (e : ι ≃ ι')
    (hcube' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B' i' v' (fun a => N (e.symm a)))
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) {s : Desingularization.LogRegularModels.IdealSheaf k B.K} (hs : B.IsStable s) :
    B'.IsStable (mapIdeal κ s) := by
  have hF := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.framesCorrespond_of_isCube hL hCubeGradingDetermined hcube κ e hcube' hi hv
  refine ⟨isAdmissibleIdeal_mapIdeal κ hL.base hL.grad hF hs.1, fun m' hm' => ?_⟩
  obtain ⟨mA, m, hm, hP, hQ⟩ := exists_of_forall₂_of_forall₂ hcube.lifts hcube'.lifts m' hm'
  intro R' hR' p' hp' f' hf' d
  obtain ⟨pA, hpA, hind'⟩ := (hQ R' hR').1 p' hp'
  have hR : mapSubalgebra κ.symm R' ∈ B.F.X := by
    have := hR'; rw [hF.X] at this; exact this
  have hcom : (mapSubalgebra κ.symm R').comap i = R'.comap i' := by
    ext x; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, mem_mapSubalgebra]; simp [hi]
  obtain ⟨p, hp, hind⟩ := (hP _ hR).2 pA (by rw [hcom]; exact hpA)
  have stab := hs.2 m hm _ hR p hp
  have hf'' : κ.symm f' ∈ s (mapSubalgebra κ.symm R') := (mem_mapIdeal κ).1 hf'
  obtain ⟨h, hc⟩ := exists_numVars_eq_coeff_expand_apply hDeformationExtensionProperties κ e hcube.gen hi hv hind hind'
  have hx := stab _ hf'' (Finsupp.equivMapDomain (finCongr h) d)
  rw [← AlgEquiv.apply_symm_apply κ f', hc]
  have e1 : R' = mapSubalgebra κ (mapSubalgebra κ.symm R') := (mapSubalgebra_mapSubalgebra_symm κ R').symm
  rw [e1, mapIdeal_mapSubalgebra, apply_mem_integralClosureIdeal_mapSubalgebra_iff κ hL.icl]
  exact hx

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
