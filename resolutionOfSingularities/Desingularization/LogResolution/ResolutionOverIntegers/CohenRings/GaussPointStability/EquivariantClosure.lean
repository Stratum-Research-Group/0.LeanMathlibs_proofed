import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IntegralClosureIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace MoveCenter
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.isCenter_iff_isCenteredAt {P : UntiltPoint V k K t} {w : LocalSeminorm k K} (h : P.LiesOver w) (R : Subalgebra k K) :
    IsCenter P R ↔ w.IsCentredAt R := by
  unfold IsCenter LocalSeminorm.IsCentredAt
  rw [h.1]; simp only [h.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.untiltIdealNorm_eq_idealNorm {P : UntiltPoint V k K t} {w : LocalSeminorm k K} (h : P.LiesOver w) (W : PointSpace k K) (J : IdealSheaf k K) :
    untiltIdealNorm W J P = idealNorm W J w := by
  unfold untiltIdealNorm idealNorm
  congr 1; ext t
  simp only [isCenter_iff_isCenteredAt h, h.2]

end
end MoveCenter

section
variable (k : Type u) [CommRing k]
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IntegralClosureIdealNorm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.stableClosedUnderMulAddIntegralClosure_of_invariant [IsLocalRing k] (hi : IdealSheafProperties k) (hc : IntegralClosureProperties k) (hci : IntegralClosureInvariant k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hv : VarietyProperties k)
    (ht : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) : StableClosedUnderMulAddIntegralClosure k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V mt t _ hCy F₀ N? l X' _ _ W U J J' hW _ hJ hJ'
  have hWv : IsNormalVariety W := (hm.var hW).1
  have hWo : IsOpenSubspace W W := isOpenSubspace_self hv hWv
  obtain ⟨hIm, hIa, -, -, -⟩ := hi.ops hJ.1 hJ'.1
  obtain ⟨hVm, hVa, -, -, -⟩ := hi.ops_inv hJ.1 hJ.2.1 hJ'.2.1
  obtain ⟨hCm, hCa, -, -, -, -⟩ := hi.ops_cos hWo hJ.1 hJ'.1 hJ.2.2.1
  have key : ∀ P Q : UntiltPoint V k K' t, untiltIdealNorm W J Q = untiltIdealNorm W J P → untiltIdealNorm W J' Q = untiltIdealNorm W J' P →
      untiltIdealNorm W (idealMul J J') Q = untiltIdealNorm W (idealMul J J') P ∧ untiltIdealNorm W (idealAdd J J') Q = untiltIdealNorm W (idealAdd J J') P ∧
      untiltIdealNorm W (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.integralClosureIdeal J) Q = untiltIdealNorm W (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.integralClosureIdeal J) P := by
    intro P Q h1 h2
    obtain ⟨wP, hP⟩ := ht mt t K' p O V hCy P
    obtain ⟨wQ, hQ⟩ := ht mt t K' p O V hCy Q
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.untiltIdealNorm_eq_idealNorm hP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.untiltIdealNorm_eq_idealNorm hQ] at h1 h2 ⊢
    obtain ⟨a1, a2, a3⟩ := idealNorm_mul_add_integralClosureIdeal hp wP hWv hJ.1 hJ'.1
    obtain ⟨b1, b2, b3⟩ := idealNorm_mul_add_integralClosureIdeal hp wQ hWv hJ.1 hJ'.1
    rw [a1, a2, a3, b1, b2, b3, h1, h2]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨hIm, hVm, hCm hJ'.2.2.1, fun P hP Q hQ => (key P Q (hJ.2.2.2 P hP Q hQ) (hJ'.2.2.2 P hP Q hQ)).1⟩,
    ⟨hIa, hVa, hCa, fun P hP Q hQ => (key P Q (hJ.2.2.2 P hP Q hQ) (hJ'.2.2.2 P hP Q hQ)).2.1⟩,
    ⟨hc.idl hJ.1, hci hJ.1 hJ.2.1, isCosupportedIn_integralClosureIdeal hc hJ.2.2.1,
      fun P hP Q hQ => (key P Q (hJ.2.2.2 P hP Q hQ) (hJ'.2.2.2 P hP Q hQ)).2.2⟩⟩
end

section
variable (k : Type u) [CommRing k]
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IntegralClosureIdealNorm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.monomialIdealStableOnEquivariant_of_extendByClosure [IsLocalRing k] (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (ht : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (h4 : ExtendByClosureMonomial k) (hcu : ExtendByClosureIsQIdeal k) :
    MonomialIdealStableOnEquivariant k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V mt t _ hCy F₀ N? l X' _ _ W U hW hU _ hEq
  have hWv : IsNormalVariety W := (hm.var hW).1
  have hHomogeneousCosupp : ∀ m, IsCoherentIdeal U m → X'.F.G.IsHomogeneousIdeal U m → IsCosupportedIn U m (pullback X'.F.X X'.F.π) →
      (∀ R ∈ U, IsMonomialIdealAt (pullback X'.F.X X'.F.π) m R) → IsStableOn V t N? X' U U m := by
    intro m hmI hmV hmC hmM
    refine ⟨hmI, hmV, hmC, fun P hP Q hQ => ?_⟩
    obtain ⟨R, hR, ⟨hcP, hcQ, -⟩, hmono⟩ := hEq.2 P hP Q hQ
    obtain ⟨wP, hwP⟩ := ht mt t K' p O V hCy P
    obtain ⟨wQ, hwQ⟩ := ht mt t K' p O V hCy Q
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.untiltIdealNorm_eq_idealNorm hwP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.untiltIdealNorm_eq_idealNorm hwQ]
    refine idealNorm_eq_of_isMonomialIdealAt hi hp hWv hU hmI hmM hR ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.isCenter_iff_isCenteredAt hwP R).1 hcP) ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.isCenter_iff_isCenteredAt hwQ R).1 hcQ) ?_
    intro g hg; rw [hwP.2, hwQ.2]; exact hmono g hg
  refine ⟨hHomogeneousCosupp, ?_⟩
  intro U₀ m hU₀ hne hInv₀ hsnc hmI hmV hmC hmM
  have hU₀W : IsOpenSubspace U₀ W := ⟨hU₀.1.trans hU.1, hU₀.2⟩
  obtain ⟨⟨hI, hV, hC⟩, -⟩ := hcu K' l X'.F W U₀ m hW hU₀W hne hInv₀ ⟨hmI, hmV, hmC⟩
  refine hHomogeneousCosupp _ (fun A hA hAs => hI A hA (hAs.trans hU.1)) (fun A hA hAi hAs => hV A hA hAi (hAs.trans hU.1))
    (fun R hR => hC R (hU.1 hR)) ?_
  exact h4 K' l X'.F W U U₀ m hW hU hU₀ hne (fun R hR => (hsnc R hR).1) hmI hmM
end

namespace MoveCenter
section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.isCenter_of_dominates {P : UntiltPoint V k K t} {R R' : Subalgebra k K} (hc : IsCenter P R') (hd : Dominates R' R) :
    IsCenter P R := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    exact ((hc.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro hnU
    exact (hc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnU⟩).2
end
end MoveCenter

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
