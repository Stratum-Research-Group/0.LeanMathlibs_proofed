import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.IdealSheafComap
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def invertibleBoundaryVarietyOfSncBase {k K : Type u} [CommRing k] [Field K] [Algebra k K] {m : ℕ} {t : Fin m → k} {p : ℕ} (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    [h : Fact (BoundaryContainsParameters B.F t)] (hp : B.F.p = p) : InvertibleBoundaryVariety k K 0 p t := ⟨B.F, hp, h.out, fun R hR => (B.snc R hR).2⟩

section
variable {k K : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isPrincipalAt_or_isSncAt_pullback_of_liesOver {X V : PointSpace k K} {π : IdealSheaf k K} (hπ : ∀ R ∈ X, IsPrincipalAt π R) (hX : IsNormalVariety X) (hV : IsNormalVariety V)
    (hO : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V X) : ∀ R ∈ V, IsPrincipalAt (pullback X π) R ∨ IsSncAt (pullback X π) R := by
  intro R hR
  obtain ⟨R0, h0, hd⟩ := hO R hR
  obtain ⟨g, hg⟩ := hπ R0 h0
  obtain ⟨A, -, hRA, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties k).pt hV hR
  have hloc : IsLocalSubalgebra R := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k).spec_iff.1 hRA).1
  refine Or.inl ⟨g, ?_⟩
  rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties k).pull_at hX h0 hloc hd, hg]
  refine Set.Subset.antisymm (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset fun f hf => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_le hd.1 hf) ?_
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.subset_span rfl))

theorem isPrincipalAt_or_isSncAt_pullback_of_isGoodOverBase {X V : PointSpace k K} {π : IdealSheaf k K} (hπ : ∀ R ∈ X, IsPrincipalAt π R) (hG : IsGoodOverBase X π V) :
    ∀ R ∈ V, IsPrincipalAt (pullback X π) R ∨ IsSncAt (pullback X π) R := isPrincipalAt_or_isSncAt_pullback_of_liesOver hπ hG.1 hG.2.2.1 hG.2.2.2.1

theorem isPrincipalAt_boundaryIdeal_of_frameOverBase {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase B.F l K') : ∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k) (fun R hR => (B.snc R hR).2) X'
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
