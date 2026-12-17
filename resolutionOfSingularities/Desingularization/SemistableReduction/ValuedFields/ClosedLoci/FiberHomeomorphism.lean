import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LeibnizTranslation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

universe u

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

lemma hasBoundedCoeffs_jacobian {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {F : Fin j → GlobalFrames.series j P}
    (hF : ∀ x, IsBounded (F x)) : IsBounded (GlobalFrames.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (boundedSubring (Fin j) P) :=
    Matrix.of fun x b => ⟨pairing b (F x), hasBoundedCoeffs_partialDeriv b (hF x)⟩
  have h1 : GlobalFrames.jacobian F = (boundedSubring (Fin j) P).subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h1]
  exact (M.det).2

theorem exists_homeomorph_fiber {k : Type u} [Field k] {p : ℕ} (hV : fiberVolume k p) (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) :
    fiberHom k := by
  intro L P _ _ _ _ _ m B y η Ψ hP hsep hF
  have : CompleteSpace P := isComplete_of_sphericallyComplete hP.sph
  have hC : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian fun a => Ψ (y a)) := by
    refine ⟨by rw [constantCoeff_jacobian]; exact hF.et, fun I => ?_⟩
    rw [constantCoeff_jacobian]
    exact coeff_le_of_points hP (hasBoundedCoeffs_jacobian fun x => hasBoundedCoeffs_of_center hF.ctr _)
      (fun a ha => (exists_point hV hL hP hsep hF a ha).1) I
  refine ⟨hC, fun a ha => ?_⟩
  apply (exists_point hV hL hP hsep hF a ha).2
  rw [norm_eval_const hC ha, constantCoeff_jacobian]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism
