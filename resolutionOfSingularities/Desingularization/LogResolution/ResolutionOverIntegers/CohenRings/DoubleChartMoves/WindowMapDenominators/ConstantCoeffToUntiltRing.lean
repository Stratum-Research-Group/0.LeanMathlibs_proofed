import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.UntiltNormOfConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace UntiltNorm
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.constantCoeffToUntiltRing {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) (ξ : WittVector p O)
    (hΦ : MvPowerSeries.constantCoeff Φ ∈ Ideal.span {ξ}) :
    (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}) →+* UntiltRing Vp ξ :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp MvPowerSeries.constantCoeff) (by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ hΦ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.constantCoeffToUntiltRing_mk {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) (ξ : WittVector p O)
    (hΦ : MvPowerSeries.constantCoeff Φ ∈ Ideal.span {ξ}) (g : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffToUntiltRing Vp Φ ξ hΦ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff g) := rfl

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tt} {l : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.baseChartAdjoinVariables_le_support (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {P₁ : UntiltPoint Vp k K' tt} {j₁ : D.c.S →+* WittVector p O}
    {τ₁ : Fin D.c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P₁ j₁ τ₁) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB ≤ P₁.R := by
  refine Algebra.adjoin_le ?_
  rintro t (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨a, ha⟩)
    obtain ⟨a', e, -⟩ := D.hΦ ⟨a, ha⟩ s hs
    rw [← show (a' : K') = algebraMap K K' a from e]; exact (hL.1 _ a'.2).1
  · obtain ⟨a', e, -⟩ := D.hv i
    rw [← e]; exact (hL.1 _ a'.2).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.eval_baseChartAdjoinVariables_eq_constantCoeff (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {P₁ : UntiltPoint Vp k K' tt}
    {j₁ : D.c.S →+* WittVector p O} {τ₁ : Fin D.c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P₁ j₁ τ₁)
    {Φ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)}
    (hΦ : MvPowerSeries.constantCoeff Φ ∈ Ideal.span {P₁.ξ})
    {ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)}
    (hcc : ∀ s, MvPowerSeries.constantCoeff (ιB s) = j₁ (D.B.L.Φ s))
    (ι0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB →+* (MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {Φ}))
    (h1 : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
      ∃ hs : algebraMap K K' (a : K) ∈ baseChartAdjoinVariables X' D.cB, ι0 ⟨_, hs⟩ = Ideal.Quotient.mk _ (ιB sB))
    (h2 : ∀ a, ∃ ha : X'.v a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB, ι0 ⟨_, ha⟩ = Ideal.Quotient.mk _
      (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))))
    (y : K') (hy : y ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) (g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O))
    (hg : Ideal.Quotient.mk _ g = ι0 ⟨y, hy⟩) :
    P₁.η ⟨y, baseChartAdjoinVariables_le_support D hL hy⟩ =
      algebraMap (UntiltRing Vp P₁.ξ) (UntiltField Vp P₁.ξ) (Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff g)) := by
  set φ₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB →+* UntiltField Vp P₁.ξ :=
    P₁.η.comp (Subalgebra.inclusion (baseChartAdjoinVariables_le_support D hL)).toRingHom with hφ₁
  set φ₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB →+* UntiltField Vp P₁.ξ :=
    (algebraMap (UntiltRing Vp P₁.ξ) (UntiltField Vp P₁.ξ)).comp ((constantCoeffToUntiltRing Vp Φ P₁.ξ hΦ).comp ι0) with hφ₂
  have key : φ₁ = φ₂ := by
    refine adjoin_ringHom_ext (T := (algebraMap K K' '' (D.cB.A : Set K)) ∪ Set.range X'.v)
      (fun c => Or.inl ⟨algebraMap k K c, D.cB.A.algebraMap_mem c,
        (IsScalarTower.algebraMap_apply k K K' c).symm⟩) rfl φ₁ φ₂ ?_
    rintro t ht (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨a, ha⟩)
      obtain ⟨hs', e1⟩ := h1 ⟨a, ha⟩ s hs
      obtain ⟨a', ea, hι⟩ := D.hΦ ⟨a, ha⟩ s hs
      obtain ⟨hR, e2⟩ := hL.2.2 a' _ hι.symm
      have E2 : (Subalgebra.inclusion (baseChartAdjoinVariables_le_support D hL) ⟨_, hs'⟩ : P₁.R) = ⟨_, hR⟩ := Subtype.ext ea.symm
      have k1 : φ₁ ⟨_, hs'⟩ = φ₂ ⟨_, hs'⟩ := by
        show P₁.η (Subalgebra.inclusion (baseChartAdjoinVariables_le_support D hL) ⟨_, hs'⟩) = algebraMap _ _ (constantCoeffToUntiltRing Vp Φ P₁.ξ hΦ (ι0 ⟨_, hs'⟩))
        rw [E2, ← e2, e1, constantCoeffToUntiltRing_mk, hcc]
      exact k1
    · obtain ⟨ha', e1⟩ := h2 i
      obtain ⟨a', ea, hι⟩ := D.hv i
      obtain ⟨hR, e2⟩ := hL.2.2 a' _ hι.symm
      have E2 : (Subalgebra.inclusion (baseChartAdjoinVariables_le_support D hL) ⟨_, ha'⟩ : P₁.R) = ⟨_, hR⟩ :=
        Subtype.ext ea.symm
      have k1 : φ₁ ⟨_, ha'⟩ = φ₂ ⟨_, ha'⟩ := by
        show P₁.η (Subalgebra.inclusion (baseChartAdjoinVariables_le_support D hL) ⟨_, ha'⟩) = algebraMap _ _ (constantCoeffToUntiltRing Vp Φ P₁.ξ hΦ (ι0 ⟨_, ha'⟩))
        rw [E2, ← e2, e1, constantCoeffToUntiltRing_mk]
        simp
      exact k1
  have := congrArg (fun f : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB →+* UntiltField Vp P₁.ξ => f ⟨y, hy⟩) key
  simp only [hφ₁, hφ₂, RingHom.comp_apply] at this
  rw [← hg, constantCoeffToUntiltRing_mk] at this
  exact this

end

end UntiltNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
