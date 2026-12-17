import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SideLeafGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.RegularInvariantOpen
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.LevelIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def levelIdeal {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ} (a b : StableRationalIdeal V t B T i) :
    IdealSheaf k (T.Kf (i+1)) :=
  idealAdd (idealMul (idealPow (cubeVariableIdeal T i) (a.D * b.D)) (pullToExtension (T.X' i).F.X (idealPow b.J a.D))) (pullToExtension (T.X' i).F.X (idealPow a.J b.D))

theorem isStable_levelIdeal {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} (hG : BaseGermAxioms V t B T)
    {i : ℕ} (a b : StableRationalIdeal V t B T i) : IsStableOnCube V t B T (i+1) (levelIdeal a b) :=
  hG.stab_add _ _ _ (hG.stab_mul _ _ _ (hG.stab_pow _ _ _ (hG.stab_mu i))
    (hG.stab_pull i _ (hG.stab_pow i _ _ b.hJ))) (hG.stab_pull i _ (hG.stab_pow i _ _ a.hJ))

theorem levelIdeal_eq_pullback_of_dominates [FaithfulSMul k K] {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}
    (hV : VarietyProperties k) (hI : IdealSheafProperties k) {i : ℕ} (a b : StableRationalIdeal V t B T i) {S R₀ : Subalgebra k (T.Kf (i+1))}
    (hR₀ : R₀ ∈ (T.X' (i+1)).F.X) (hS : IsLocalSubalgebra S) (hSd : Dominates S R₀) (hlS : IsLocalSubalgebra (comapBase (K := T.Kf i) S))
    (hl₀ : IsLocalSubalgebra (comapBase (K := T.Kf i) R₀)) {R₁ : Subalgebra k (T.Kf i)} (hR₁ : R₁ ∈ (T.X' i).F.X)
    (hd : Dominates (comapBase (K := T.Kf i) R₀) R₁) :
    Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i) S = pullback (T.X' (i+1)).F.X (levelIdeal a b) S := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+1)
  rw [hI.pull_at (T.X' (i+1)).F.var hR₀ hS hSd]
  show spanIn S _ = spanIn S (spanIn R₀ (spanIn R₀ {f | ∃ x ∈ idealPow (cubeVariableIdeal T i) (a.D * b.D) R₀,
    ∃ y ∈ pullToExtension (T.X' i).F.X (idealPow b.J a.D) R₀, f = x * y} ∪ pullToExtension (T.X' i).F.X (idealPow a.J b.D) R₀))
  have e : idealPow (cubeVariableIdeal T i) (a.D * b.D) R₀ = spanIn R₀ {T.μ i ^ (a.D * b.D)} := span_pow_eq_spanIn_pow_of_eq_spanIn_singleton rfl _
  rw [e, spanIn_spanIn_mul_union_eq hSd.1, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullToExtension_eq_spanIn_of_dominates hV (T.X' i).F.var hSd hlS hl₀ hR₁ hd,
    ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullToExtension_eq_spanIn_of_dominates hV (T.X' i).F.var hSd hlS hl₀ hR₁ hd]
  rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal
