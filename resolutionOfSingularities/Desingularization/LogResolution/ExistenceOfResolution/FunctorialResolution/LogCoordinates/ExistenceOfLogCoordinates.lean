import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ExtensionOfLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ExistenceOfLogCoordinates
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.formallySmooth_of_smooth {R A : CommRingCat.{u}} (f : R ⟶ A) (h : Smooth (Spec.map f)) :
    f.hom.FormallySmooth :=
  RingHom.Smooth.formallySmooth ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.log_coordinates (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.CoordinateChartsExist.{u} p := by
  intro s X X' f hf χ L γ hχ χ' L' γ' hχ' Φ φq φb hφq hφb hc hsm hcol O _ _ _ Vp hAC hSF j' hj'
  have hsm' : φb.FormallySmooth := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.formallySmooth_of_smooth (CommRingCat.ofHom φb) hsm
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isLocalRing Vp
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.charP_residueField (p := p) (O := O)
  let r : χ'.S →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp ((WittVector.constantCoeff : WittVector p O →+* O).comp j')
  have hr : r (p : χ'.S) = 0 := by simp [r]
  have hunit : ∀ x, r x ≠ 0 → IsUnit (j' x) := by
    intro x hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
    have := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hx
    simpa [WittVector.constantCoeff_apply] using this
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_log_coordinates_extension p χ.C χ'.C Φ φb hφb hsm' r hr j' hunit

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ExistenceOfLogCoordinates
