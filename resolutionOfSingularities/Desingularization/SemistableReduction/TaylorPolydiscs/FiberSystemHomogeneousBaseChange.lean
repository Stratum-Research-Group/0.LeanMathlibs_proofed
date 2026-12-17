import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorMapPartialDerivative
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity

universe u

namespace Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity

lemma isBounded_jacobian {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (boundedSubring (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), isBdd_pd b (hF x)⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (boundedSubring (Fin j) P).subtype M.det := by
    rw [RingHom.map_det]; rfl
  rw [h1]; exact (M.det).2

theorem fiberSystemHomogeneous_of_baseChangeVolume {k : Type u} [Field k] {p : ℕ} (hV : UniversalPolydiscFiberBaseChangeAndVolume k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) :
    UniversalPolydiscFiberIsHomogeneous k := by
  intro L P _ _ _ _ _ m B y η Ψ hP hsep hF
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hC : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Ψ (y a)) := by
    refine ⟨by rw [constantCoeff_jac_eq_jacobianAtOrigin]; exact hF.et, fun I => ?_⟩
    rw [constantCoeff_jac_eq_jacobianAtOrigin]
    exact norm_coeff_le_of_norm_evalAt_le hP (isBounded_jacobian fun x => hasBoundedCoeffs_of_isContractivePolydiscMap hF.ctr _)
      (fun a ha => (norm_jacobian_le_and_exists_recentered_isFiberSystem hV hL hP hsep hF a ha).1) I
  refine ⟨hC, fun a ha => ?_⟩
  apply (norm_jacobian_le_and_exists_recentered_isFiberSystem hV hL hP hsep hF a ha).2
  rw [norm_evalAt_eq_norm_constantCoeff hC ha, constantCoeff_jac_eq_jacobianAtOrigin]

end Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity
