import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenBallMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.untiltIdealNorm_nonneg (W : PointSpace k K') (J : IdealSheaf k K') (P : UntiltPoint V k K' t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P := by
  apply Real.sSup_nonneg
  rintro r' ⟨R, -, -, f, -, rfl⟩
  unfold UntiltPoint.seminorm
  split <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.idealNorm_boundaryIdeal_eq_seminorm_monomial [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) {F₀ : EquivariantBoundaryVariety k K 0} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X)
    {P : UntiltPoint V k K' t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) {w : LocalSeminorm k K} (hwR : w.R = comapBase P.R)
    (hwv : ∀ f : K, w.v f = P.seminorm (algebraMap K K' f)) :
    idealNorm F₀.X F₀.π w = P.seminorm (algebraMap K K' ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) := by
  have hAw : c.A ≤ w.R := fun a ha => by
    rw [hwR]
    exact (hl.1 a ha).1
  have hv1 : ∀ f ∈ c.A, w.v f ≤ 1 := fun a ha => by
    rw [hwv]
    exact (hl.1 a ha).2
  obtain ⟨R, hR, hcen⟩ := hPt.cen_ex hAw hv1
  have hAR : c.A ≤ R := (hB.spec_iff.1 hR).2.1
  have hπ₀ : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ R := hAR (∏ i, c.xA i ^ c.C.α i : c.A).2
  obtain ⟨⟨g, hg, hgeq⟩, -⟩ := hPt.norm (J := F₀.π) F₀.var (c.sub hR) hcen (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 hπ₀) (c.pi R hR)
  rw [Set.mem_singleton_iff] at hg
  subst hg
  rw [hgeq, hwv]
end


section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.untiltIdealNorm_boundaryIdeal_eq_seminorm_monomial [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hIP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k) (hOL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k)
    (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) {P : UntiltPoint V k K' t}
    (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X) {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P = P.seminorm (algebraMap K K' ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) := by
  obtain ⟨w', hw'⟩ := hT m t K' p O V hCy P
  have ht : w' ∈ X'.F.tube X'.F.X := (GaussPoint.mem_boundaryTube_of_mem_untiltTube hw' hP).1
  obtain ⟨-, w, hres, -, -⟩ := (X'.tube w').1 ht
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hw', idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL X' ht hres]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.idealNorm_boundaryIdeal_eq_seminorm_monomial hB hPt c hl (hres.1.trans (by rw [hw'.1])) fun f => ?_
  rw [hres.2 f, hw'.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.boundaryIdealStable [IsLocalRing k] (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hIP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k)
    (hOL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k) (hMonomialNormConstOnOpenBall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.MonomialNormConstOnOpenBall k) : GaussPoint.BoundaryIdealStable k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBaseWellBehaved _ hCy F₀ N l X' _ _
  have _ : F₀.p = p := F₀.pe
  refine ⟨X'.F.idl, X'.F.πinv, (hM.self X'.F).2.2.2, ?_⟩
  intro P hP Q hQ
  obtain ⟨-, hQt, hball, -⟩ := hQ
  obtain ⟨c, j, j', τ, τ', hl, hl', hsc, hd⟩ := hball
  simp only [↓reduceIte] at hd
  have hr : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P ^ N) ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact pow_le_one₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.untiltIdealNorm_nonneg _ _ _) hP.2.2.2.le
  have hd1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 := by exact_mod_cast hd.trans_le hr
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.untiltIdealNorm_boundaryIdeal_eq_seminorm_monomial hB hPt hT hIP hOL hCy X' c hQt hl',
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.untiltIdealNorm_boundaryIdeal_eq_seminorm_monomial hB hPt hT hIP hOL hCy X' c hP hl]
  exact hMonomialNormConstOnOpenBall K K' p O V mt t hCy F₀.π F₀.X c P Q j j' τ τ' hl hl' hsc hd1
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity
