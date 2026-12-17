import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.untiltNorm_zero (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : untiltNorm V ξ 0 = 0 := by
  unfold untiltNorm
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨0, ?_, map_zero _⟩) bot_le
  show (0 : WittVector p O) ∈ Ideal.span _
  exact Submodule.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.chartDistance_self (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j = 0 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.untiltNorm_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.near_self (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    (j : S →+* WittVector p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span 0 (by rw [map_zero]; exact zero_lt_one) fun s => by
    rw [sub_self]
    exact Ideal.zero_mem _
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.coordinate_mem_support_seminorm_le_one [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') {P : UntiltPoint V k K' t}
    (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X) (i : Fin l) : X'.v i ∈ P.R ∧ P.seminorm (X'.v i) ≤ 1 := by
  obtain ⟨R, hR, hc⟩ := hP.2.2.1
  obtain ⟨I, -, -, -, hopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hdom⟩ := hopen.1 hR
  obtain ⟨A, -, -, hR₁A⟩ := hR₁
  have h1 : X'.v i ∈ R₁ := (hB.spec_iff.1 hR₁A).2.1 (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  have h2 : X'.v i ∈ R := hdom.1 h1
  exact ⟨hc.1 h2, (hc.2 _ h2).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.exists_isTiltAt (hCy : UntiltFieldIsValued V) (hSh : SharpSurjective V) {P : UntiltPoint V k K' t} {x : K'} (hx : x ∈ P.R)
    (h1 : P.seminorm x ≤ 1) : ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt P x c := by
  have hv : P.seminorm x = (untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩) : ℝ) := by simp [UntiltPoint.seminorm, hx]
  rw [hv] at h1
  obtain ⟨y, hy⟩ := ((hCy P.ξ P.dist).2.2.2.2.2.2 (P.η ⟨x, hx⟩)).1 (by exact_mod_cast h1)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := hSh P.ξ P.dist a
  refine ⟨c, hx, ?_⟩
  rw [← hy, Ideal.Quotient.eq.2 hc]
end

section
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.isMove_refl [IsLocalRing k] (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hIP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k) (hOL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k)
    (hSh : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
      SharpSurjectiveOfAlgClosed V)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.ExistsChartLiftOfUntiltPoint k) : GaussPoint.OpenMoveRefl k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBaseWellBehaved hac hCy F₀ N l X' hb _ P hP
  have hp : F₀.p = p := F₀.pe
  obtain ⟨w', hw'⟩ := hT mt t K' p O V hCy P
  have ht : w' ∈ X'.F.tube X'.F.X := (GaussPoint.mem_boundaryTube_of_mem_untiltTube hw' hP).1
  obtain ⟨-, w, hres, htw, -⟩ := (X'.tube w').1 ht
  have hlt : idealNorm F₀.X F₀.π w < 1 := by
    rw [← idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL X' ht hres, ← GaussPoint.untiltIdealNorm_eq_idealNorm hw']
    exact hP.2.2.2
  obtain ⟨c, j, τ, hl⟩ := hZ K K' p O V κ red eB mt sB t φB hBaseWellBehaved hac hCy F₀ hb.2 P w (hres.1.trans (by rw [hw'.1]))
    (fun f => by rw [hres.2 f, hw'.2]) htw hlt
  have hpos : 0 < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hw']
    exact hM.pos (hM.self X'.F).1 (GaussPointExistence.isOpenSubspace_self X'.F.var) X'.F.idl (hM.self X'.F).2.2.2 ht
  refine ⟨hP, hP, ⟨c, j, j, τ, τ, hl, hl, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.near_self V j, ?_⟩, fun i => ?_⟩
  · simp only [↓reduceIte]
    have h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j = 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.chartDistance_self V c.C j
    rw [h0]
    exact Real.toNNReal_pos.2 (pow_pos hpos N)
  · obtain ⟨h1, h2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.coordinate_mem_support_seminorm_le_one hB X' hP i
    obtain ⟨vb, hvb⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.exists_isTiltAt hCy (hSh p O V hac) h1 h2
    exact ⟨vb, 1, hvb, by rwa [mul_one], by simp⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity
