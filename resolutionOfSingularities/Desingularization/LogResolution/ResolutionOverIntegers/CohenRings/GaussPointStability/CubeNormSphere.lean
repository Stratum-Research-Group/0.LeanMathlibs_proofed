import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubfieldRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceStableIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem exists_cubeNormSphere_log_idealNorm_eq [FaithfulSMul k K] (hCL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.ExistsCubeLiftWithNorm k) (i : ℕ)
    (hcube : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame (T.X' i).F 1 (T.μ i) (T.X' (i+1)).F) (w : CubeNormSphere T i) (ψ : ℝ) (h1 : -1 ≤ ψ)
    (h2 : ψ ≤ 0) : ∃ u : CubeNormSphere T (i+1), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1 ∧
      Real.log (idealNorm (T.X' (i+1)).F.X (cubeVariableIdeal T i) u.1) = ψ ∧ u.1.v (T.μ i) = Real.exp ψ := by
  have : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.faithfulSMul_of_isScalarTower (K := K)
  have : FaithfulSMul k (T.Kf (i+1)) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨w', hw'L, hres, hμ⟩ := hCL (T.Kf i) (T.Kf (i+1)) i (T.X' i).F 1 (T.μ i) (T.X' (i+1)).F one_pos hcube
    w.1 w.2 (Real.exp ψ) (by simpa using Real.exp_le_exp.2 h1) (by simpa using Real.exp_le_exp.2 h2)
  refine ⟨⟨w', hw'L⟩, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.restrictToSubfield_eq_of_restrictsTo w' w.1 hres, ?_, hμ⟩
  have hn : idealNorm (T.X' (i+1)).F.X (cubeVariableIdeal T i) w' = w'.v (T.μ i) :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.idealNorm_spanIn_singleton_of_mem_tube (T.X' (i+1)).F (T.μ i) w' hw'L.1 (by rw [hμ]; exact Real.exp_pos ψ)
  rw [hn, hμ, Real.log_exp]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
