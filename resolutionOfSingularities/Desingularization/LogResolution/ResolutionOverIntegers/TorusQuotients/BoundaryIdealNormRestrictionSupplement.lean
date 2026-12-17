import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.MonomialNormConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestrictionSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.untiltIdealNorm_nonneg (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm W J P := by
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  split <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_seminorm_of_isLiftOf (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X)
    {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) {w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K} (hwR : w.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase P.R)
    (hwv : ∀ f : K, w.v f = P.seminorm (algebraMap K K' f)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π w = P.seminorm (algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K)) := by
  have hAw : c.A ≤ w.R := fun a ha => by
    rw [hwR]
    exact (hl.1 a ha).1
  have hv1 : ∀ f ∈ c.A, w.v f ≤ 1 := fun a ha => by
    rw [hwv]
    exact (hl.1 a ha).2
  obtain ⟨R, hR, hcen⟩ := hPt.cen_ex hAw hv1
  have hAR : c.A ≤ R := (hB.spec_iff.1 hR).2.1
  have hπ₀ : ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ R := hAR (c.σ _).2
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
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.untiltIdealNorm_boundaryIdeal_eq_seminorm_of_isLiftOf (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsSeminormPointUnder k) (hIP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k) (hOL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k)
    (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := V) X'.F X'.F.X) {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P = P.seminorm (algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K)) := by
  obtain ⟨w', hw'⟩ := hT K' p O V hCy P
  have ht : w' ∈ X'.F.tube X'.F.X := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.mem_boundaryTube_of_mem_untiltTube hw' hP).1
  obtain ⟨-, w, hres, -, -⟩ := (X'.tube w').1 ht
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm hw', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL X' ht hres]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_seminorm_of_isLiftOf hB hPt c hl (hres.1.trans (by rw [hw'.1])) fun f => ?_
  rw [hres.2 f, hw'.2]
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestrictionSupplement
