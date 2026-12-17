import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MapIntegralClosureIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_mapIdeal (hL : BallAppending.CommutativeAlgebraHypotheses k) (hPowerSeriesHomExtensionLaws : BallFamilies.PowerSeriesHomExtensionLaws k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) {A B B' : LocalizedFrame k} {i : A.K →ₐ[k] B.K}
    {i' : A.K →ₐ[k] B'.K} {ι ι' : Type} [Fintype ι] [Fintype ι'] {v : ι → B.K} {v' : ι' → B'.K} {N : ι → ℕ}
    (hcube : IsCube A B i v N) (κ : B.K ≃ₐ[k] B'.K) (e : ι ≃ ι')
    (hcube' : IsCube A B' i' v' (fun a => N (e.symm a)))
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) {s : IdealSheaf k B.K} (hs : B.IsStable s) :
    B'.IsStable (mapIdeal κ s) := by
  have hF := framesCorrespond_of_isCube hL hCubeGradingCharacterization hcube κ e hcube' hi hv
  refine ⟨isAdmissibleIdeal_mapIdeal κ hL.base hL.grad hF hs.1, fun m' hm' => ?_⟩
  obtain ⟨mA, m, hm, hP, hQ⟩ := exists_of_forall₂_of_forall₂ hcube.lifts hcube'.lifts m' hm'
  intro R' hR' p' hp' f' hf' d
  obtain ⟨pA, hpA, hind'⟩ := (hQ R' hR').1 p' hp'
  have hR : mapSubalgebra κ.symm R' ∈ B.F.X := by
    have hX := hR'
    rw [hF.X] at hX
    exact hX
  have hcom : (mapSubalgebra κ.symm R').comap i = R'.comap i' := by
    ext x
    rw [Subalgebra.mem_comap, Subalgebra.mem_comap, mem_mapSubalgebra]
    simp [hi]
  obtain ⟨p, hp, hind⟩ := (hP _ hR).2 pA (by rw [hcom]; exact hpA)
  have stab := hs.2 m hm _ hR p hp
  have hf'' : κ.symm f' ∈ s (mapSubalgebra κ.symm R') := (mem_mapIdeal κ).1 hf'
  obtain ⟨h, hc⟩ := exists_numVars_eq_coeff_expansion_map hPowerSeriesHomExtensionLaws κ e hcube.gen hi hv hind hind'
  have hx := stab _ hf'' (Finsupp.equivMapDomain (finCongr h) d)
  rw [← AlgEquiv.apply_symm_apply κ f', hc]
  have e1 : R' = mapSubalgebra κ (mapSubalgebra κ.symm R') := (mapSubalgebra_mapSubalgebra_symm κ R').symm
  rw [e1, mapIdeal_mapSubalgebra, mem_integralClosureIdeal_mapSubalgebra_iff κ hL.icl]
  exact hx

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
