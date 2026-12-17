import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GluingMatrix
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem extendWeight_nsmul (jj r m : ℕ) (w : Fin jj → ℤ) : extendWeight jj r (m • w) = m • extendWeight jj r w := by
  funext t
  simp only [extendWeight, Pi.smul_apply]
  split_ifs <;> simp

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem map_gluingMatrix_mem_span_uniformizer (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {wa : Fin (l + TD.r) → ℤ} (K : ℕ)
    (s : Finset (TransitionWitness L₁ L₂ wa)) (c : TransitionWitness L₁ L₂ wa → TD.AAb) (T : ℕ)
    (hT : ∀ W ∈ s, W.n' + ∑ a, TD.α a ≤ T) (φ' : L₂.doubleChart.D.Rb →+* O)
    (hDL : IsDVRLike Vp φ' L₂.doubleChart.D.πRb (∑ a, TD.α a)) (x : L₂.doubleChart.D.Rb) (hx : (x : TD.Kb) = L₁.doubleChart.hb)
    (hv : Vp.v (φ' x) ≠ 1) (i : Fin L₂.tauData.cB.n) (k : Fin L₁.tauData.cB.n) :
    φ' (gluingMatrix L₁ L₂ K s c T i k) ∈ Ideal.span {φ' L₂.doubleChart.D.πRb} := by
  have hxi : x = tiltChartAlgebraInclusion L₂.doubleChart L₁.doubleChart.hb := Subtype.ext hx
  have hM : φ' x ^ (∑ a, TD.α a) ∈ Ideal.span {φ' L₂.doubleChart.D.πRb} := by
    rcases hDL x with h1 | h2
    · exact absurd h1 hv
    · exact mem_span_singleton_of_v_le Vp (by rw [map_pow]; exact h2)
  simp only [gluingMatrix]
  rw [map_mul]
  refine Ideal.mul_mem_left _ _ ?_
  rw [map_sum]
  refine Ideal.sum_mem _ (fun W hW => ?_)
  rw [map_mul]
  refine Ideal.mul_mem_left _ _ ?_
  have he : W.n * W.m + T - W.n' = (W.n * W.m + T - W.n' - ∑ a, TD.α a) + ∑ a, TD.α a := by
    have := hT W hW; omega
  rw [he, pow_add, map_mul, map_pow, map_pow, ← hxi]
  exact Ideal.mul_mem_left _ _ (by rw [← map_pow]; rwa [map_pow])

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem coe_gluingMatrix (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {wa : Fin (l + TD.r) → ℤ} (K : ℕ)
    (s : Finset (TransitionWitness L₁ L₂ wa)) (c : TransitionWitness L₁ L₂ wa → TD.AAb) (T : ℕ) (i : Fin L₂.tauData.cB.n) (k : Fin L₁.tauData.cB.n) :
    ((gluingMatrix L₁ L₂ K s c T i k : L₂.doubleChart.D.Rb) : TD.Kb) = (L₂.doubleChart.hb : TD.Kb)⁻¹ ^ K * ∑ W ∈ s, (c W : TD.Kb) *
      (W.B : TD.Kb) ^ (∑ a, TD.α a) * (W.matrixLift i k : TD.Kb) * (L₁.doubleChart.hb : TD.Kb) ^ (W.n * W.m + T - W.n') := by
  simp only [gluingMatrix, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_tiltChartAlgebraInclusion, denominatorInv]
  push_cast
  rfl

theorem coe_gluingMatrix_mem_piece (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {wa wb : Fin (l + TD.r) → ℤ}
    (hwa : (L₁.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc wa) (hwb : (L₂.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc wb) (K : ℕ)
    (s : Finset (TransitionWitness L₁ L₂ wa)) (c : TransitionWitness L₁ L₂ wa → TD.AAb)
    (hc : ∀ W, (c W : TD.Kb) ∈ TD.T.Fb.G.pc (K • (wa + wb) - (W.m + ∑ i, TD.α i) • W.denominatorLiftWeight))
    (T : ℕ) (hT : ∀ W ∈ s, W.n' ≤ T) (i : Fin L₂.tauData.cB.n) (k : Fin L₁.tauData.cB.n) :
    ((gluingMatrix L₁ L₂ K s c T i k : L₂.doubleChart.D.Rb) : TD.Kb) ∈ TD.T.Fb.G.pc ((T + K) • wa) := by
  rw [coe_gluingMatrix]
  have hinvw : (L₂.doubleChart.hb : TD.Kb)⁻¹ ^ K ∈ TD.T.Fb.G.pc (K • (-wb)) :=
    pow_mem_piece _ (TD.T.Fb.G.inv _ _ hwb) K
  have hsum : ∑ W ∈ s, (c W : TD.Kb) * (W.B : TD.Kb) ^ (∑ a, TD.α a) * (W.matrixLift i k : TD.Kb) *
      (L₁.doubleChart.hb : TD.Kb) ^ (W.n * W.m + T - W.n') ∈ TD.T.Fb.G.pc (K • wb + (T + K) • wa) := by
    refine Submodule.sum_mem _ (fun W hW => ?_)
    have h1 := TD.T.Fb.G.mul _ _ _ _ (TD.T.Fb.G.mul _ _ _ _ (TD.T.Fb.G.mul _ _ _ _ (hc W)
      (pow_mem_piece _ W.hBw (∑ a, TD.α a))) (W.hNBw i k)) (pow_mem_piece _ hwa (W.n * W.m + T - W.n'))
    convert h1 using 2
    have he : ((W.n * W.m + T - W.n' : ℕ) : ℤ) + W.n' = W.n * W.m + T := by
      have := hT W hW
      rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    rw [extendWeight_nsmul]
    unfold TransitionWitness.denominatorLiftWeight
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination (-(wa t)) * he
  have h2 := TD.T.Fb.G.mul _ _ _ _ hinvw hsum
  convert h2 using 2
  funext t
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices
