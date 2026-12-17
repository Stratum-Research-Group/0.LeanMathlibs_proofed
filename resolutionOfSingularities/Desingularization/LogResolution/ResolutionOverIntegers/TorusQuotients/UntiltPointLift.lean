import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StructureOfStrictNormalCrossings
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem bddAbove_toFun_boundaryIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) (w : LocalSeminorm k K) :
    BddAbove {t | ∃ R ∈ F.X, w.IsCentredAt R ∧ ∃ f ∈ F.π R, t = w.v f} := by
  refine ⟨1, ?_⟩
  rintro t ⟨R, hR, hc, f, hf, rfl⟩
  exact (hc.2 f (LiftedSeminorms.subset_of_isCoherentIdeal F.var F.idl hR hf)).1

theorem toFun_le_idealNorm {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.IsCentredAt R)
    {f : K} (hf : f ∈ F.π R) : w.v f ≤ idealNorm F.X F.π w :=
  le_csSup (bddAbove_toFun_boundaryIdeal F w) ⟨R, hR, hc, f, hf, rfl⟩

theorem one_not_mem_boundaryIdeal_of_idealNorm_lt_one {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ F.X)
    (hc : w.IsCentredAt R) (hlt : idealNorm F.X F.π w < 1) : (1 : K) ∉ F.π R := fun h1 => by
  have := toFun_le_idealNorm F hR hc h1
  rw [w.one] at this
  linarith

theorem isOpenSubspace_self {j : ℕ} (F : EquivariantBoundaryVariety k K j) : IsOpenSubspace F.X F.X :=
  ⟨subset_rfl, fun _ hR => LiftedSeminorms.exists_isNormalAffineChart_of_mem F.var hR⟩

theorem isCosupportedIn_pullback_boundaryIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) : IsCosupportedIn F.X F.π (pullback F.X F.π) := by
  intro R hR f hf
  rw [StrictNormalCrossingsStructure.pullback_space_eq F F.idl hR] at hf
  exact ⟨LiftedSeminorms.subset_of_isCoherentIdeal F.var F.idl hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem toFun_generator_pos_of_isCentredAt (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} (hw : w ∈ F.tube F.X)
    {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.IsCentredAt R) {m : K} (hmR : m ∈ R)
    (hm : F.π R = spanIn R {m}) : 0 < w.v m := by
  have hpos := hM.pos (hM.self F).1 (isOpenSubspace_self F) F.idl (isCosupportedIn_pullback_boundaryIdeal F) hw
  rcases (w.nonneg m).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨R', ⟨-, -⟩, huniq⟩ := hM.centre (hM.self F).1 hw
  have hle : idealNorm F.X F.π w ≤ 0 := by
    refine csSup_le ⟨w.v 0, R, hR, hc, 0, ?_, rfl⟩ ?_
    · rw [hm]; exact Submodule.zero_mem _
    rintro t ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    have e : R₁ = R := (huniq R₁ ⟨hR₁, hc₁⟩).trans (huniq R ⟨hR, hc⟩).symm
    subst e
    rw [hm] at hf
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rw [show r • m = (r : K) * m from rfl, w.mul _ (hc.1 r.2) _ (hc.1 hmR), ← h, mul_zero]
  linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift
