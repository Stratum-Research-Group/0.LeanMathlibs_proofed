import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

theorem dim_eq_add_trdeg_of_boundaryIdeal {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (hZR : ChartDistance.ChartDimAddPDegreeEqOnCenter Λ) {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    (c : ZariskiChart p π U) {R : Subalgebra Λ K} (hR : R ∈ spec c.A) (h1 : (1 : K) ∉ π R) (hp : (p : K) ∈ π R)
    (ht : ∀ i, algebraMap Λ K (t i) ∈ π R) : c.n = m + 1 + (Algebra.trdeg Λ K).toNat + e := by
  have hp0 : (p : K) ≠ 0 := fun h =>
    hB.p_ne_zero (FaithfulSMul.algebraMap_injective Λ K (by rw [map_natCast, h, map_zero]))
  refine LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique (hZR p κ red e m s t φ hB K hp0 π U c R hR h1)
    (LogPrincipalizationOfFrames.dimAddPDegreeEq_of_isChartPoint_over_closedPoint hB K R ⟨c.A, c.chart, hR⟩ fun x hx hu => h1 ?_)
  rw [c.pi R hR] at hp ht ⊢
  have hm : algebraMap Λ K x ∈ Submodule.span R {(((∏ i, c.xA i ^ c.C.α i : c.A)) : K)} := by
    clear hu
    rw [hB.maxl] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, rfl⟩
      · rw [map_natCast]
        exact hp
      · exact ht i
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add y z _ _ a b =>
      rw [map_add]
      exact Submodule.add_mem _ a b
    | smul a y _ h =>
      rw [smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ (⟨_, R.algebraMap_mem a⟩ : R) h
  have := Submodule.smul_mem _ (⟨_, hu.2.2⟩ : R) hm
  rwa [Subalgebra.smul_def, smul_eq_mul, show ((⟨_, hu.2.2⟩ : R) : K) * algebraMap Λ K x = 1 from
    inv_mul_cancel₀ hu.2.1] at this
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
