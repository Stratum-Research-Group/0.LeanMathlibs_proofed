import Desingularization.LogResolution.IsometricExtensions.TaylorMapPartialDerivative
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

universe u

namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

lemma hasBoundedCoeffs_jacobian {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (boundedSubring (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), hasBoundedCoeffs_formalPartialDeriv b (hF x)⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (boundedSubring (Fin j) P).subtype M.det := by
    rw [RingHom.map_det]; rfl
  rw [h1]; exact (M.det).2

theorem fiberSystemHomogeneous_of_baseChangeAndVolume {k : Type u} [Field k] {p : ℕ} (hV : FiberSystemBaseChangeAndVolume k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) :
    FiberSystemHomogeneous k := by
  intro L P _ _ _ _ _ m B y η Ψ hP hsep hF hSm
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hC : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Ψ (y a)) := by
    refine ⟨by rw [constantCoeff_jacobian]; exact hF.et, fun I => ?_⟩
    rw [constantCoeff_jacobian]
    exact norm_coeff_le_of_norm_evalTsum_le hP (hasBoundedCoeffs_jacobian fun x => hasBoundedCoeffs_of_isContractingPolydisc hF.ctr _)
      (fun a ha => (norm_jacobian_le_and_exists_recentered_isFiberSystem hV hL hP hsep hF hSm a ha).1) I
  refine ⟨hC, fun a ha => ?_⟩
  apply (norm_jacobian_le_and_exists_recentered_isFiberSystem hV hL hP hsep hF hSm a ha).2
  rw [norm_evalTsum_of_hasConstantNorm hC ha, constantCoeff_jacobian]

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem
