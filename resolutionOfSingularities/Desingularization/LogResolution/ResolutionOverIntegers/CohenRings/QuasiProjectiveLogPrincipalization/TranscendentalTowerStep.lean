import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.UntiltIdealNormPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Set
open Classical
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.faithfulSMul_field {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {F₀ : EquivariantBoundaryVariety k K 0}
    (T : CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower F₀) (i : ℕ) : FaithfulSMul k (T.Kf i) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf i)]
  exact (algebraMap K (T.Kf i)).injective.comp (FaithfulSMul.algebraMap_injective k K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.transcendental_cubeVariable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {F₀ : EquivariantBoundaryVariety k K 0} (T : CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower F₀) (i : ℕ) :
    Transcendental (T.Kf i) (T.μ i) := (T.isCubeOf i).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.adjoin_cubeVariable_eq_top {k K : Type u} [CommRing k] [Field K] [Algebra k K] {F₀ : EquivariantBoundaryVariety k K 0} (T : CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower F₀) (i : ℕ) :
    IntermediateField.adjoin (T.Kf i) {T.μ i} = ⊤ := (T.isCubeOf i).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.boundaryIdeal_succ_eq_pullToExtension {k K : Type u} [CommRing k] [Field K] [Algebra k K] {F₀ : EquivariantBoundaryVariety k K 0} (T : CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower F₀) (i : ℕ) :
    ∀ R' ∈ (T.X' (i+1)).F.X, (T.X' (i+1)).F.π R' = pullToExtension (T.X' i).F.X (T.X' i).F.π R' := (T.isCubeOf i).2.2.2.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.IsTranscendentalTowerStep {k K : Type u} [CommRing k] [Field K] [Algebra k K] {F₀ : EquivariantBoundaryVariety k K 0} (T : CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower F₀) (i : ℕ) : Prop :=
  Transcendental (T.Kf i) (T.μ i) ∧ IntermediateField.adjoin (T.Kf i) {T.μ i} = ⊤ ∧
    ∀ R' ∈ (T.X' (i+1)).F.X, (T.X' (i+1)).F.π R' = pullToExtension (T.X' i).F.X (T.X' i).F.π R'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isTranscendentalTowerStep {k K : Type u} [CommRing k] [Field K] [Algebra k K] {F₀ : EquivariantBoundaryVariety k K 0} (T : CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower F₀) (i : ℕ) :
    IsTranscendentalTowerStep T i := ⟨transcendental_cubeVariable T i, adjoin_cubeVariable_eq_top T i, boundaryIdeal_succ_eq_pullToExtension T i⟩

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N? : Option ℕ} {l : ℕ} (X' : FrameOverBase F₀ l K')
variable {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isAdmissibleIdeal_of_isStableOn {J : IdealSheaf k K'} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t N? X' X'.F.X X'.F.X J) : X'.F.IsAdmissibleIdeal X'.F.X J :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isStableOn_unitIdeal (hi : IdealSheafProperties k) (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hp : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t N? X' X'.F.X X'.F.X unitIdeal := by
  refine ⟨isCoherentIdeal_unitIdeal hi X'.F, (hi.ops_inv X'.F.idl X'.F.πinv X'.F.πinv).2.2.2.2, ?_, ?_⟩
  · intro R _ f hf
    have hfR : f ∈ R := EmptyNormSphere.pullback_subset (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms.subset_of_isCoherentIdeal X'.F X'.F.idl) R hf
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
  · intro P hP Q hm
    rw [(untiltIdealNorm_unitIdeal_and_idealPow hi ht hp hCy X'.F.var X'.F.idl Q hm.2.1.2.2.1).1, (untiltIdealNorm_unitIdeal_and_idealPow hi ht hp hCy X'.F.var X'.F.idl P hP.2.2.1).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isStableOn_idealPow (hi : IdealSheafProperties k) (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hp : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) {a : IdealSheaf k K'}
    (ha : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t N? X' X'.F.X X'.F.X a) (n : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t N? X' X'.F.X X'.F.X (idealPow a n) := by
  refine ⟨(hi.ops ha.1 ha.1).2.2.1 n, (hi.ops_inv ha.1 ha.2.1 ha.2.1).2.2.1 n,
    (hi.ops_cos (isOpenSubspace_self X'.F.var) ha.1 ha.1 ha.2.2.1).2.2.2.1 n, ?_⟩
  intro P hP Q hm
  rw [(untiltIdealNorm_unitIdeal_and_idealPow hi ht hp hCy X'.F.var ha.1 Q hm.2.1.2.2.1).2 n, (untiltIdealNorm_unitIdeal_and_idealPow hi ht hp hCy X'.F.var ha.1 P hP.2.2.1).2 n,
    ha.2.2.2 P hP Q hm]
end

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)

variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.stableClosedUnderMulAddIntegralClosure_of_frobeniusLiftBase (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableClosedUnderMulAddIntegralClosure k :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.stableClosedUnderMulAddIntegralClosure_of_invariant k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureInvariant k hB hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (fun _ t' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isStableOnCube_idealMul_and_idealAdd (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) (hV : UntiltFieldIsValued V)
    (hAC : MonicPolynomialsHaveRoots V) (hBp : B.F.p = p) (i : ℕ) (a b : IdealSheaf k (T.Kf i))
    (ha : IsStableOnCube V t B T i a) (hb : IsStableOnCube V t B T i b) : IsStableOnCube V t B T i (idealMul a b) ∧ IsStableOnCube V t B T i (idealAdd a b) := by
  haveI := faithfulSMul_field T i
  have h := stableClosedUnderMulAddIntegralClosure_of_frobeniusLiftBase hB hFN K (T.Kf i) p O V m t hAC hV B.F (some B.N) i (T.X' i) hBp ⟨B.N_pos, B.snc⟩ _ _ a b
    (((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hB hFN).self _).1) (isOpenSubspace_self (T.X' i).F.var) ha hb
  exact ⟨h.1, h.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isStableOnCube_unitIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) (hV : UntiltFieldIsValued V) (i : ℕ) : IsStableOnCube V t B T i unitIdeal := by
  haveI := faithfulSMul_field T i
  exact isStableOn_unitIdeal (T.X' i) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB) hV

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isStableOnCube_idealPow (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) (hV : UntiltFieldIsValued V) (i : ℕ) (a : IdealSheaf k (T.Kf i)) (n : ℕ)
    (ha : IsStableOnCube V t B T i a) : IsStableOnCube V t B T i (idealPow a n) := by
  haveI := faithfulSMul_field T i
  exact isStableOn_idealPow (T.X' i) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB) hV ha n
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
