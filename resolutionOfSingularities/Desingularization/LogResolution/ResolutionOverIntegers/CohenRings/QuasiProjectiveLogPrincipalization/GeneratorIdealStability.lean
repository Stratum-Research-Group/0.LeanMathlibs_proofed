import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MonomialAtCoordinate
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogCoordSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LastCoordinateStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
open Classical
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.untiltIdealNorm_eq_seminorm_of_eq_spanIn (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k tb) (hp : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) {W : PointSpace k K'} (hW : IsNormalVariety W) {J : IdealSheaf k K'}
    (P : UntiltPoint V k K' tb) {R : Subalgebra k K'} (hR : R ∈ W) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {g : K'} (hgR : g ∈ R)
    (hJ : J R = spanIn R {g}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P = P.seminorm g := by
  obtain ⟨w, hw⟩ := ht K' p O V hCy P
  have hcw : w.IsCentredAt R := (MoveCenter.isCenter_iff_isCenteredAt hw R).1 hc
  rw [MoveCenter.untiltIdealNorm_eq_idealNorm hw]
  obtain ⟨⟨g', hg', e⟩, -⟩ := hp.norm hW hR hcw (Set.finite_singleton g) (Set.singleton_nonempty g)
    (by rintro _ rfl; exact hgR) hJ
  rw [Set.mem_singleton_iff.1 hg'] at e
  rw [e, hw.2]
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.generatorIdealIsStable : GeneratorIdealIsStable k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T hV _ i
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have := faithfulSMul_field T i
  have := faithfulSMul_field T (i+1)
  have hCy : UntiltFieldIsValued V := hV.2.2.1
  set F' := (T.X' (i+1)).F with hF'
  have hμR : ∀ R ∈ F'.X, T.μ i ∈ R := fun R hR => generator_mem_of_mem_cube (T.isCube i ▸ hR)
  have hμ0 : T.μ i ≠ 0 := fun h => (transcendental_cubeVariable T i) (h ▸ isAlgebraic_zero)
  have hμA : ∀ A, spec A ⊆ F'.X → T.μ i ∈ A := fun A hA => mem_of_forall_mem_spec (fun R hR => hμR R (hA hR))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ hA
    refine ⟨{T.μ i}, Set.finite_singleton _, ?_, ⟨T.μ i, rfl, hμ0⟩, fun R _ => rfl⟩
    rintro _ rfl; exact hμA A hA
  · intro A _ _ hA
    refine ⟨{T.μ i}, ?_, ?_, fun R _ => rfl⟩
    · rintro _ rfl; exact hμA A hA
    · rintro _ rfl
      have := (T.X' (i+1)).degv (Fin.last i)
      rw [T.v_last] at this
      exact ⟨_, this⟩
  · intro R hR f hf
    rw [(HasBoundaryVarietyAxioms.idls (k := k)).pull_self F'.var F'.idl hR] at hf
    obtain ⟨γ, -, -, hγ, hπγ⟩ := exists_coordIdeal_eq_spanIn_radicalIn T (i+1) (Fin.last i) R hR
    obtain ⟨hfR, n, hn⟩ := hπγ hf
    refine ⟨hfR, n, ?_⟩
    have e : coordIdeal T (i+1) (Fin.last i) = cubeVariableIdeal T i := by simp only [coordIdeal, Fin.lastCases_last]
    rw [e] at hγ
    rw [← hγ] at hn
    exact Submodule.subset_span hn
  · intro P hP Q hm
    obtain ⟨RP, hRP, hcP⟩ := hP.2.2.1
    obtain ⟨RQ, hRQ, hcQ⟩ := hm.2.1.2.2.1
    rw [untiltIdealNorm_eq_seminorm_of_eq_spanIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb) (HasBoundaryVarietyAxioms.valuation_point (k := k)) hCy F'.var Q hRQ hcQ (hμR RQ hRQ) rfl,
      untiltIdealNorm_eq_seminorm_of_eq_spanIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb) (HasBoundaryVarietyAxioms.valuation_point (k := k)) hCy F'.var P hRP hcP (hμR RP hRP) rfl]
    obtain ⟨vb, c, hPt, hQt, hc⟩ := hm.2.2.2 (Fin.last i)
    rw [T.v_last] at hPt hQt
    simp only [if_true] at hc
    rw [LogCoordinateSeminorm.seminorm_eq_v_of_isTiltAt hCy hPt, LogCoordinateSeminorm.seminorm_eq_v_of_isTiltAt hCy hQt, map_mul]
    have h1 : V.v c = 1 := by
      have e : c = 1 + (c - 1) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc), map_one]
    rw [h1, mul_one]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
