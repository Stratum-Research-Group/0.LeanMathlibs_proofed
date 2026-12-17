import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.TowerDivisorComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.UnitGeneralization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.PartialRegularSystem
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.UnitsOrNormalCrossings
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.unit_or_snc_at_descent_points (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartNormalCrossingsAtPoints.{u} p := by
  intro hR Tr κ δ E X hX z
  obtain ⟨hTr, -, ⟨hD, -⟩, -⟩ := hX
  obtain ⟨-, hOK, hr0, hExpo, hRun, -, hcomp, -⟩ := hD
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D = (X.D.U.Ifff.subschemeι ≫ X.D.U.secondTowerToBase).appTop X.D.Er.boundaryFunction := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, ← hcomp, hr0, map_mul, map_pow]
  have hsupp : ∀ y : X.D.U.Ifff.subscheme,
      X.D.U.Ifff.subschemeι.base y ∈ ((X.D.U.T2.level κ.L').2.π.support : Set _) ↔
        ¬ IsUnit (X.D.U.Ifff.subscheme.presheaf.germ ⊤ y trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D)) := by
    intro y
    rw [hT, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.mem_support_comap_span_iff, Scheme.IdealSheafData.comap_comp, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.divisor_eq_comap_after_upgrade_run Tr κ X.D.Er X.D.U hRun,
      Scheme.IdealSheafData.support_comap]
    rfl
  by_cases hz : X.D.U.Ifff.subschemeι.base z ∈ ((X.D.U.T2.level κ.L').2.π.support : Set _)
  · right
    obtain ⟨hreg, m, x, hspan, hdim, ⟨σ, hσ, hcolz⟩, -, hsup⟩ :=
      (hR Tr hTr κ X.D.Er X.D.U hOK hr0 hExpo hRun).2.2 z hz
    have := hreg
    classical
    have hrsp := _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal x hspan hdim
    refine ⟨m, x, Finset.univ.image σ, hspan.symm, hdim, ?_, ?_⟩
    · intro i hi
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨hmem, hli⟩ := hrsp
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.prime_of_toCotangent_ne_zero (x (σ n)) (hmem _) (hli.ne_zero _)
    · intro P hP hTP
      obtain ⟨y', h, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.exists_generization_isUnit_iff X.D.U.Ifff.subscheme z P (hP := hP)
      have hnu : ¬ IsUnit (X.D.U.Ifff.subscheme.presheaf.germ ⊤ y' trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D)) := by
        have e1 : X.D.U.Ifff.subscheme.presheaf.stalkSpecializes h
            (X.D.U.Ifff.subscheme.presheaf.germ ⊤ z trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D)) =
            X.D.U.Ifff.subscheme.presheaf.germ ⊤ y' trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D) := by
          rw [← CategoryTheory.comp_apply]
          erw [TopCat.Presheaf.germ_stalkSpecializes]
        rw [← e1, hu, not_not]
        exact hTP
      have hy' : y' ∈ (((X.D.U.T2.level κ.L').2.π.comap X.D.U.Ifff.subschemeι).support : Set _) := by
        rw [Scheme.IdealSheafData.support_comap]
        exact (hsupp y').2 hnu
      obtain ⟨n, hn⟩ := hsup y' h hy'
      have hcl : IsClosed (X.D.U.Ifff.subschemeι.base ⁻¹' (X.D.U.T2.level κ.L').2.B n) :=
        ((X.D.U.T2.level κ.L').2.crs.2.2.2.2.2.2.2.2.1 n).preimage X.D.U.Ifff.subschemeι.continuous
      have hzn : z ∈ X.D.U.Ifff.subschemeι.base ⁻¹' (X.D.U.T2.level κ.L').2.B n := h.mem_closed hcl hn
      refine ⟨σ ⟨n, hzn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      by_contra hxP
      exact ((hcolz ⟨n, hzn⟩ y' h).1 hn) ((hu _).2 hxP)
  · left
    by_contra hnu
    exact hz ((hsupp z).2 hnu)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGoodPoints.UnitsOrNormalCrossings
