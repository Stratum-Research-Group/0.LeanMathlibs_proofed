import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SncLocusInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_of_mul {R : Subalgebra k K} {T x : K} (hT : T ∈ R) (hx : x ∈ R) (h : IsUnitIn R (T * x)) : IsUnitIn R T := by
  have hT0 : T ≠ 0 := by rintro rfl; exact h.2.1 (zero_mul x)
  have hx0 : x ≠ 0 := by rintro rfl; exact h.2.1 (mul_zero T)
  refine ⟨hT, hT0, ?_⟩
  have : T⁻¹ = x * (T * x)⁻¹ := by field_simp
  rw [this]; exact R.mul_mem hx h.2.2

end

variable (k : Type u) [Field k]

theorem radiusUnitLocus_isOpenIn_and_descends (hChF : ChainProperties k) (hBase : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j}
    {W V : BirationalSpace k K} (c : PresentationChain F V) (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hVi : F.G.IsCoveredByGradedCharts V)
    (hVvar : IsNormalSeparatedVariety V) (m : PresentationFamily V) (hm : m ∈ c.M) :
    IsOpenIn {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} V ∧
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} →
      z ∈ {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} := by
  refine ⟨⟨fun S hS => hS.1, fun S hS => ?_⟩, fun z hz p hp ξ hg hξ => ?_⟩
  · obtain ⟨hSV, q, hq, hU⟩ := hS
    obtain ⟨i, rfl, hSA⟩ := (hChF.at_iff m hVvar hSV).mp hq
    have hch := m.chart i
    have hTA : (m.p i).T ∈ m.A i := hch.2.2.1.1
    obtain ⟨hB, hspec⟩ := hBase.away_chart hch.1 hTA hU.2.1
    refine ⟨_, hB, ?_, ?_⟩
    · rw [hspec]; exact ⟨hSA, hU⟩
    · rw [hspec]
      rintro S' ⟨hS'A, hU'⟩
      have hS'V : S' ∈ V := hch.2.1 hS'A
      exact ⟨hS'V, m.p i, (hChF.at_iff m hVvar hS'V).mpr ⟨i, rfl, hS'A⟩, hU'⟩
  · obtain ⟨hξV, q', hq', hU'⟩ := hξ
    obtain ⟨q, hq⟩ := hChF.at_ne m hVvar hz
    obtain ⟨i, rfl, hzA⟩ := (hChF.at_iff m hVvar hz).mp hq
    obtain ⟨i', rfl, -⟩ := (hChF.at_iff m hVvar hξV).mp hq'
    have hTT : (m.p i').T = (m.p i).T := (hChF.T_eq m i' i).1
    rw [hTT] at hU'
    have hTz : (m.p i).T ∈ z := (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hz (Or.inr ⟨m, hm, hq⟩)).2.1
    obtain ⟨d, hd⟩ := (hg.2 _ hTz).mp hU'
    have hT0 : (m.p i).T ≠ 0 := hU'.2.1
    have hMono : (m.p i).T ∈ monomials (pullback F.X F.π) z := by
      rcases c.rad m hm i with h0 | h
      · exact absurd h0 hT0
      · exact h z hzA
    obtain ⟨u, hu, -, hτ⟩ := ((hChF.pi c hW hVW hVi).2 z hz p hp).2 _ hMono
    rw [hτ, MvPowerSeries.coeff_C_mul] at hd
    exact ⟨hz, m.p i, hq, isUnitIn_of_mul hTz (hu d) hd⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
