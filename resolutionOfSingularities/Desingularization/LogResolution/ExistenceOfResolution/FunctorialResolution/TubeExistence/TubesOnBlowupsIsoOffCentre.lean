import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.CentresOffIsoLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsoOffCentreCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.TiltPointsOfColours
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ValuationCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesOnBlowupsIsoOffCentre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tube_exists_on_blowup_of_isIso_off_centre (p : ℕ) [Fact p.Prime] (hIso : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsIsoOffCentre.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverTower.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb hH y hy
  obtain ⟨hT, -, -, hWI, hN, hL, -, -, hSnc, -⟩ := hH
  obtain ⟨O, _, _, _, Vp, hAC, hF1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.existsUncountablePerfectValuation.{u} p
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨G, hG, hi⟩ := hT.1 tb.Vb (tb.colour χ.C L) Jb hSnc
  obtain ⟨-, -, hprop, hred, hdense, -⟩ := hi Θ.m
  let R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) :=
    { X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb
      s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.Vb.s
      reduced := hred
      separated := by have := hprop; have := tb.Vb.separated; infer_instance
      lft := by have := hprop; have := tb.Vb.lft; infer_instance
      qc := by have := hprop; have := tb.Vb.qc; infer_instance }
  let Z : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb).base ⁻¹' ⋃ n, tb.colour χ.C L n
  have hZc : IsClosed Z :=
    (isClosed_iUnion_of_finite fun n => (hSnc.1.1 n).1).preimage (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb).continuous
  have hZn : IsNowhereDense Z := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isNowhereDense_of_inter_dense_eq_empty Z _ hZc hdense ?_
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxZ, hxG⟩
    have hxG' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb).base x ∈ (G : Set tb.Vb.X) := hxG
    rw [hG] at hxG'
    exact hxG' hxZ
  obtain ⟨ρ', hcl, hgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_spec_point_closed_to_generic_off Vp hF1 R y Z hZc hZn
  let f : Spec (CommRingCat.of O) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S := ρ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom
  let τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O := (Spec.preimage f).hom
  have hpt : tb.point τb = ρ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point
    rw [show CommRingCat.ofHom τb = Spec.preimage f from rfl, Spec.map_preimage]
    simp [f]
  obtain ⟨M, hM⟩ := Ideal.exists_maximal O
  let x0 : Spec (CommRingCat.of O) := (⟨M, hM.isPrime⟩ : PrimeSpectrum O)
  have hx0 : IsClosed ({x0} : Set (Spec (CommRingCat.of O))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hM
  have hcl' : (tb.point τb).base x0 ∈ ⋃ n, tb.colour χ.C L n := by
    rw [hpt, Scheme.Hom.comp_apply, hcl x0 hx0]; exact hy
  have hgen' : (tb.point τb).base (genericPoint (Spec (CommRingCat.of O))) ∉ ⋃ n, tb.colour χ.C L n := by
    rw [hpt, Scheme.Hom.comp_apply]; exact hgen
  have hτ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isTiltPt_of_colour Vp hL tb τb x0 hx0 hcl' hgen'
  obtain ⟨j, hj, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint Vp χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) hτ
  obtain ⟨w, hwχ, hcen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_centre_of_isIso_off_centre hIso X K hWI.2.1 W ν hN χ L γ hL Vp j hj
  exact ⟨w, hwχ, O, inferInstance, inferInstance, inferInstance, Vp, hAC, hF1, j, τb, hj, hc, hcen,
    ρ', hpt.symm, hcl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesOnBlowupsIsoOffCentre
