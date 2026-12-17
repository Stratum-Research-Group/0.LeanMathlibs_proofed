import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.PerfectFieldFoundations
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem smooth_locally_etale_over_affineSpace : SmoothLocallyEtaleOverAffineSpace.{u} := by
  intro k A _ _ _ _ _ 𝔭 _
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf, H⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k 𝔭
  obtain ⟨n, φ, hφC, hφ⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (f := algebraMap k (Localization.Away f)) (by simpa [RingHom.isStandardSmooth_algebraMap])
  refine ⟨f, n, { φ with commutes' := fun r => by simpa using congrArg (· r) hφC }, hf, ?_⟩
  exact hφ

end Desingularization.SemistableReduction.LevelIdeals
