import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IntegralClosureIdealMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isStableIdeal_mapIdeal (hL : CubeTowers.AlgebraicLemmas vk) (hPowerSeriesExtension : BallFamilies.PowerSeriesExtensionProperties vk) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk) {A B B' : LocalizedFrame vk} {i : A.K →ₐ[k] B.K}
    {i' : A.K →ₐ[k] B'.K} {ι ι' : Type} [Fintype ι] [Fintype ι'] {v : ι → B.K} {v' : ι' → B'.K} {N : ι → ℕ}
    (hcube : IsCube A B i v N) (κ : B.K ≃ₐ[k] B'.K) (e : ι ≃ ι')
    (hcube' : IsCube A B' i' v' (fun a => N (e.symm a)))
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) {s : IdealSheaf vk B.K} (hs : B.IsStableIdeal s) :
    B'.IsStableIdeal (mapIdeal κ s) := by
  have hF := framesCorrespond_of_isCube hL hCubeGradingDetermined hcube κ e hcube' hi hv
  refine ⟨isAdmissibleIdeal_mapIdeal κ hL.base hL.grad hF hs.1, fun m' hm' => ?_⟩
  obtain ⟨mA, m, hm, hP, hQ⟩ := exists_of_forall₂_of_forall₂ hcube.lifts hcube'.lifts m' hm'
  intro R' hR' p' hp' f' hf' d
  obtain ⟨pA, hpA, hind'⟩ := (hQ R' hR').1 p' hp'
  have hR : mapSubalgebra κ.symm R' ∈ B.F.X := by
    have := hR'
    rw [hF.X] at this
    exact this
  have hcom : (mapSubalgebra κ.symm R').comap (i.restrictScalars vk.integer) =
      R'.comap (i'.restrictScalars vk.integer) := by
    ext x
    rw [Subalgebra.mem_comap, Subalgebra.mem_comap, mem_mapSubalgebra]
    simp [hi]
  obtain ⟨p, hp, hind⟩ := (hP _ hR).2 pA (by rw [hcom]; exact hpA)
  have stab := hs.2 m hm _ hR p hp
  have hf'' : κ.symm f' ∈ s (mapSubalgebra κ.symm R') := (mem_mapIdeal_apply κ).1 hf'
  obtain ⟨h, hc⟩ := coeff_expansion_apply_of_extendsPresentationFixingVars hPowerSeriesExtension κ e hcube.gen hi hv hind hind'
  have hx := stab _ hf'' (Finsupp.equivMapDomain (finCongr h) d)
  rw [← AlgEquiv.apply_symm_apply κ f', hc]
  have e1 : R' = mapSubalgebra κ (mapSubalgebra κ.symm R') := (mapSubalgebra_mapSubalgebra_symm κ R').symm
  rw [e1, mapIdeal_apply_mapSubalgebra, mem_integralClosureIdeal_mapSubalgebra_iff κ hL.icl]
  exact hx

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
