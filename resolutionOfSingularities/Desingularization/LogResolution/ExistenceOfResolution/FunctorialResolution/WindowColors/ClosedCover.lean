import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.BoundarySubsets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.GenericTiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ClosedCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.valuation_lt_one_of_mem_ne_top (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (M : Ideal O) (hM : M ≠ ⊤) (a : O) (ha : a ∈ M) : Vp.v a < 1 := by
  by_contra h
  have hdvd : a ∣ 1 := Vp.dvd_of_le 1 a (by rw [map_one]; exact not_lt.1 h)
  exact hM (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_of_dvd_one hdvd))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.closed_point_unique (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x x' : Spec (CommRingCat.of O)) (hx : IsClosed ({x} : Set (Spec (CommRingCat.of O))))
    (hx' : IsClosed ({x'} : Set (Spec (CommRingCat.of O)))) : x' = x := by
  have hM : (show PrimeSpectrum O from x).asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hx
  have hM' : (show PrimeSpectrum O from x').asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hx'
  have hle : (show PrimeSpectrum O from x').asIdeal ≤ (show PrimeSpectrum O from x).asIdeal := fun a ha =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_maximal_of_valuation_lt_one Vp _ hM a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.valuation_lt_one_of_mem_ne_top Vp _ hM'.ne_top a ha)
  exact PrimeSpectrum.ext (hM'.eq_of_le hM.ne_top hle)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.window_colors_cover (hCE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.UntiltCentersExist.{u} p) {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants)
    (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (hAdm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J) (hWI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowIdeal T Θ X J K)
    (W : Scheme.{u}) (ν : W ⟶ X.V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) :
    ((X.π.comap ν).support : Set W) ⊆ ⋃ m : Fin Θ.s', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour T Θ X J ν m := by
  intro w hw
  have hz : ν.base w ∈ (X.π.support : Set X.V) := by
    have hw' := hw
    rw [Scheme.IdealSheafData.support_comap] at hw'
    exact hw'
  obtain ⟨-, -, hA⟩ := hAdm
  obtain ⟨χ, L, γ, hL, hoi, hzr, tb, Jb, hTI, hSnc, -, hUn, hEmp, -, -⟩ := hA _ hz
  obtain ⟨O, _, _, _, Vp, hAC, hSF, j, hj, hcen⟩ := hCE s X K hWI.2.1 W ν hN χ L γ hL hoi w hw hzr
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨τb, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.exists_corresponding_tilt_point Vp hAC χ j hj
  have hτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) := hc.1
  obtain ⟨ρ', hρ', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.tower_lift_unique p s T hT tb.Vb (tb.colour χ.C L) Jb hSnc O Vp (tb.point τb)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_generic_off_color hL tb Vp τb hτ) Θ.m
  obtain ⟨M, hM⟩ := Ideal.exists_maximal O
  let x : Spec (CommRingCat.of O) := (⟨M, hM.isPrime⟩ : PrimeSpectrum O)
  have hx : IsClosed ({x} : Set (Spec (CommRingCat.of O))) := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hM
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.closed_point_mem_color hL tb Vp τb hτ x hx
  have hpre : ρ'.base x ∈ (T tb.Vb (tb.colour χ.C L) Jb).p Θ.m ⁻¹' (⋃ n, tb.colour χ.C L n) := by
    show ((T tb.Vb (tb.colour χ.C L) Jb).p Θ.m).base (ρ'.base x) ∈ ⋃ n, tb.colour χ.C L n
    rw [← Scheme.Hom.comp_apply, hρ']
    exact hmem
  rw [← hUn, Set.mem_iUnion] at hpre
  obtain ⟨m, hm⟩ := hpre
  have hms : m < Θ.s' := by
    by_contra h
    rw [hEmp m (not_lt.1 h)] at hm
    exact hm
  refine Set.mem_iUnion.2 ⟨⟨m, hms⟩, ?_⟩
  refine ⟨O, inferInstance, inferInstance, inferInstance, Vp, hAC, hSF, χ, L, γ, hL, tb, Jb, hTI, j, τb, hj, hc, hcen,
    ρ', hρ', fun x' hx' => ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.closed_point_unique Vp x x' hx hx']
  exact hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.window_colors_closed_cover_of (hCl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.WindowColorsClosed.{u} p) (hCE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.UntiltCentersExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowColorsClosedCover.{u} p := by
  intro s T hT Θ X J K hJ hA hWI W ν hN
  exact ⟨hCl s T hT Θ X J K hJ hA hWI W ν hN,
    Set.Subset.antisymm (Set.iUnion_subset fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.windowColor_subset_boundary T Θ X J ν m)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.window_colors_cover hCE T hT Θ X J K hA hWI W ν hN)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ClosedCover
