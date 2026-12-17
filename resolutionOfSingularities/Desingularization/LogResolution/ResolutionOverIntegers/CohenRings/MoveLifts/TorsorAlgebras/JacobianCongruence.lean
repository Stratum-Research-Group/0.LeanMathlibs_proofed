import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TransitionWitness
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

noncomputable def denominatorInv (CD : TiltChart TD ek) : CD.D.Rb :=
  ⟨(CD.hb : TD.Kb)⁻¹, by rw [(isLocalizedDoubleChart CD).tiltAffineRing_eq_away]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.inv_mem_adjoinInverse _ _⟩

theorem tiltDenominatorInv_mul (CD : TiltChart TD ek) : denominatorInv CD * tiltChartAlgebraInclusion CD CD.hb = 1 :=
  Subtype.ext (by simp only [Subalgebra.coe_mul, coe_tiltChartAlgebraInclusion]; exact inv_mul_cancel₀ CD.hb_ne)

theorem sub_mem_span_tiltUniformizer_of_numerator (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O) (j : L.tauData.c.S →+* WittVector p O)
    (τ : Fin L.tauData.c.n → O) (hU : L.LiesUnder φ j τ) (s : L.tauData.c.S) (n : ℕ) (B : TD.AAb)
    (hq : L.residueMapOnChartRing s * Ideal.Quotient.mk _ (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb) ^ n = Ideal.Quotient.mk _ (tiltChartAlgebraInclusion L.doubleChart B)) :
    φ (tiltChartAlgebraInclusion L.doubleChart B) - WittVector.constantCoeff (j s) * φ (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb) ^ n ∈ Ideal.span {φ L.doubleChart.D.πRb} := by
  have hmk : Ideal.Quotient.mk (Ideal.span {L.doubleChart.D.πRb}) (tiltChartAlgebraInclusion L.doubleChart B * denominatorInv L.doubleChart ^ n) = L.residueMapOnChartRing s := by
    rw [map_mul, map_pow, ← hq, mul_assoc, ← mul_pow, ← map_mul, mul_comm (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb), tiltDenominatorInv_mul, map_one,
      one_pow, mul_one]
  have h := Ideal.mul_mem_right (φ (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb) ^ n) _ (hU.2 s _ hmk)
  have e : (φ (tiltChartAlgebraInclusion L.doubleChart B * denominatorInv L.doubleChart ^ n) - WittVector.constantCoeff (j s)) * φ (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb) ^ n =
      φ (tiltChartAlgebraInclusion L.doubleChart B) - WittVector.constantCoeff (j s) * φ (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb) ^ n := by
    have h1 : φ (denominatorInv L.doubleChart) * φ (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb) = 1 := by rw [← map_mul, tiltDenominatorInv_mul, map_one]
    rw [map_mul, map_pow]
    have h2 : (φ (denominatorInv L.doubleChart) * φ (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb)) ^ n = 1 := by rw [h1, one_pow]
    linear_combination φ (tiltChartAlgebraInclusion L.doubleChart B) * h2
  rw [← e]; exact h

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem isClose_of_jacobian_congruence (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {d : L₁.tauData.c.S}
    {Jn : Matrix (Fin L₂.tauData.cB.n) (Fin L₁.tauData.cB.n) L₁.tauData.c.S} {m : ℕ} (hJ : IsBaseTransitionMatrix L₁.tauData L₂.tauData d Jn m)
    (hAC : MonicPolynomialsHaveRoots Vp) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : L₁.tauData.c.S →+* WittVector p O) (τ : Fin L₁.tauData.c.n → O)
    (j' : L₂.tauData.c.S →+* WittVector p O) (τ' : Fin L₂.tauData.c.n → O)
    (hL1 : IsChartLift L₁.tauData.c (AlgHom.id Λ KV) P j τ) (hL2 : IsChartLift L₂.tauData.c (AlgHom.id Λ KV) P j' τ')
    (hu : IsUnit (WittVector.constantCoeff (j d))) (β : Fin L₁.tauData.cB.n → O) (β' : Fin L₂.tauData.cB.n → O)
    (hc : ∀ i, WittVector.constantCoeff (j d) ^ m * β' i - ∑ k, WittVector.constantCoeff (j (Jn i k)) * β k ∈
      Ideal.span {∏ i, τ i ^ L₁.tauData.c.C.α i}) :
    BaseMovesClose L₁.tauData L₂.tauData j j' β β' (Vp.v (∏ i, τ i ^ L₁.tauData.c.C.α i)) := by
  have hu' : IsUnit (j d) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
    simpa [WittVector.constantCoeff_apply] using hu
  intro jb jb' h1 h2 h3 h4 Q τb j'' τ'' h5 h6
  exact hJ hAC P j τ j' τ' hL1 hL2 hu' β β' hc jb jb' h1 h2 h3 h4 Q τb j'' τ'' h5 h6

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices
