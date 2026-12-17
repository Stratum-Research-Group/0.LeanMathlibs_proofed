import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.JacobianCongruence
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

noncomputable def gluingMatrix (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {wa : Fin (l + TD.r) → ℤ} (K : ℕ)
    (s : Finset (TransitionWitness L₁ L₂ wa)) (c : TransitionWitness L₁ L₂ wa → TD.AAb) (T : ℕ) :
    Matrix (Fin L₂.tauData.cB.n) (Fin L₁.tauData.cB.n) L₂.doubleChart.D.Rb :=
  fun i k => denominatorInv L₂.doubleChart ^ K * ∑ W ∈ s, tiltChartAlgebraInclusion L₂.doubleChart (c W) * tiltChartAlgebraInclusion L₂.doubleChart W.B ^ (∑ a, TD.α a) *
    tiltChartAlgebraInclusion L₂.doubleChart (W.matrixLift i k) * tiltChartAlgebraInclusion L₂.doubleChart L₁.doubleChart.hb ^ (W.n * W.m + T - W.n')

theorem sum_map_gluingMatrix_mul (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {wa : Fin (l + TD.r) → ℤ} (K : ℕ)
    (s : Finset (TransitionWitness L₁ L₂ wa)) (c : TransitionWitness L₁ L₂ wa → TD.AAb) (T : ℕ) (φ' : L₂.doubleChart.D.Rb →+* O)
    (β : Fin L₁.tauData.cB.n → O) (i : Fin L₂.tauData.cB.n) :
    ∑ k, φ' (gluingMatrix L₁ L₂ K s c T i k) * β k = φ' (denominatorInv L₂.doubleChart) ^ K * ∑ W ∈ s, φ' (tiltChartAlgebraInclusion L₂.doubleChart (c W)) *
      φ' (tiltChartAlgebraInclusion L₂.doubleChart W.B) ^ (∑ a, TD.α a) * (∑ k, φ' (tiltChartAlgebraInclusion L₂.doubleChart (W.matrixLift i k)) * β k) *
      φ' (tiltChartAlgebraInclusion L₂.doubleChart L₁.doubleChart.hb) ^ (W.n * W.m + T - W.n') := by
  simp only [gluingMatrix, map_mul, map_pow, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun W _ => Finset.sum_congr rfl (fun k _ => by ring))

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

def UniqueCloseMatrixModMonomial (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Prop :=
  ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j₁ : L₁.tauData.c.S →+* WittVector p O) (τ₁ : Fin L₁.tauData.c.n → O)
    (j₂ : L₂.tauData.c.S →+* WittVector p O) (τ₂ : Fin L₂.tauData.c.n → O) (β : Fin L₁.tauData.cB.n → O)
    (β' β'' : Fin L₂.tauData.cB.n → O),
    P ∈ untiltTube X'.F V → IsChartLift L₁.tauData.c (AlgHom.id Λ KV) P j₁ τ₁ → IsChartLift L₂.tauData.c (AlgHom.id Λ KV) P j₂ τ₂ →
    BaseMovesClose L₁.tauData L₂.tauData j₁ j₂ β β' (Vp.v (∏ i, τ₁ i ^ L₁.tauData.c.C.α i)) →
    BaseMovesClose L₁.tauData L₂.tauData j₁ j₂ β β'' (Vp.v (∏ i, τ₁ i ^ L₁.tauData.c.C.α i)) →
    ∀ i, β' i - β'' i ∈ Ideal.span {∏ i, τ₁ i ^ L₁.tauData.c.C.α i}

theorem tiltChartAlgebraInclusion_tiltChartMonomial (CD : TiltChart TD ek) : tiltChartAlgebraInclusion CD (tiltChartMonomial TD) = CD.D.πRb :=
  Subtype.ext (by rw [coe_tiltChartAlgebraInclusion, coe_tiltChartMonomial, LocalizedDoubleChart.coe_tiltBoundary_eq_monomial CD.mem])

set_option maxHeartbeats 1600000 in
theorem gluingMatrix_close_of_power_eq (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {wa : Fin (l + TD.r) → ℤ} (K : ℕ) (s : Finset (TransitionWitness L₁ L₂ wa))
    (c₀ : TD.AAb) (c : TransitionWitness L₁ L₂ wa → TD.AAb)
    (hpart : (L₁.doubleChart.hb * L₂.doubleChart.hb) ^ K = c₀ * tiltChartMonomial TD + ∑ W ∈ s, c W * W.B ^ (W.m + ∑ a, TD.α a))
    (T : ℕ) (hT : ∀ W ∈ s, W.n' ≤ T) (hAC : MonicPolynomialsHaveRoots Vp) (hMI : UniqueCloseMatrixModMonomial L₁ L₂)
    (φ' : L₂.doubleChart.D.Rb →+* O) (hπ1 : Vp.v (φ' L₂.doubleChart.D.πRb) < 1)
    (hDL : IsDVRLike Vp φ' L₂.doubleChart.D.πRb (∑ a, TD.α a)) (x : L₂.doubleChart.D.Rb) (hx : (x : TD.Kb) = L₁.doubleChart.hb)
    (φ : L₁.doubleChart.D.Rb →+* O) (hAg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AgreeOnTiltChart L₁ L₂ φ φ') (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : L₁.tauData.c.S →+* WittVector p O)
    (τ : Fin L₁.tauData.c.n → O) (j' : L₂.tauData.c.S →+* WittVector p O) (τ' : Fin L₂.tauData.c.n → O)
    (hP : P ∈ untiltTube X'.F V) (hL1 : IsChartLift L₁.tauData.c (AlgHom.id Λ KV) P j τ)
    (hL2 : IsChartLift L₂.tauData.c (AlgHom.id Λ KV) P j' τ') (hU1 : L₁.LiesUnder φ j τ) (β : Fin L₁.tauData.cB.n → O) :
    BaseMovesClose L₁.tauData L₂.tauData j j' (fun k => φ' x ^ (T + K) * β k)
      (fun i => ∑ k, φ' (gluingMatrix L₁ L₂ K s c T i k) * β k) (Vp.v (∏ i, τ i ^ L₁.tauData.c.C.α i)) := by
  classical
  have hAgx : ∀ y : TD.AAb, φ (tiltChartAlgebraInclusion L₁.doubleChart y) = φ' (tiltChartAlgebraInclusion L₂.doubleChart y) := fun y => hAg y _ _ rfl rfl
  have hπeq : φ L₁.doubleChart.D.πRb = φ' L₂.doubleChart.D.πRb := by
    rw [← tiltChartAlgebraInclusion_tiltChartMonomial L₁.doubleChart, ← tiltChartAlgebraInclusion_tiltChartMonomial L₂.doubleChart]; exact hAgx _
  have hspan : Ideal.span {∏ i, τ i ^ L₁.tauData.c.C.α i} = Ideal.span {φ' L₂.doubleChart.D.πRb} := by
    rw [← hπeq]; exact span_singleton_eq_of_v_eq Vp hU1.1.symm
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = φ' L₂.doubleChart.D.πRb := ⟨_, rfl⟩
  rw [← hϖ] at hspan hπ1
  have hmk : ∀ a b : O, a - b ∈ Ideal.span {ϖ} →
      Ideal.Quotient.mk (Ideal.span {ϖ}) a = Ideal.Quotient.mk (Ideal.span {ϖ}) b :=
    fun a b h => Ideal.Quotient.eq.2 h
  obtain ⟨ε, hε⟩ : ∃ ε, ε = φ (tiltChartAlgebraInclusion L₁.doubleChart L₁.doubleChart.hb) := ⟨_, rfl⟩
  have hxε : φ' x = ε := by
    rw [hε, (show x = tiltChartAlgebraInclusion L₂.doubleChart L₁.doubleChart.hb from Subtype.ext hx), hAgx]
  have hε' : φ' (tiltChartAlgebraInclusion L₂.doubleChart L₁.doubleChart.hb) = ε := by rw [hε, hAgx]
  obtain ⟨η, hη⟩ : ∃ η, η = φ' (tiltChartAlgebraInclusion L₂.doubleChart L₂.doubleChart.hb) := ⟨_, rfl⟩
  have hη1 : φ' (denominatorInv L₂.doubleChart) * η = 1 := by rw [hη, ← map_mul, tiltDenominatorInv_mul, map_one]
  have hcu : ∀ W : TransitionWitness L₁ L₂ wa, φ' (tiltChartAlgebraInclusion L₂.doubleChart W.B) - WittVector.constantCoeff (j W.d) * ε ^ W.n ∈
      Ideal.span {ϖ} := fun W => by
    have h := sub_mem_span_tiltUniformizer_of_numerator L₁ φ j τ hU1 W.d W.n W.B W.hBq
    rwa [hπeq, hAgx, ← hε, ← hϖ] at h
  have hcN : ∀ (W : TransitionWitness L₁ L₂ wa) i k, φ' (tiltChartAlgebraInclusion L₂.doubleChart (W.matrixLift i k)) -
      WittVector.constantCoeff (j (W.Jn i k)) * ε ^ W.n' ∈ Ideal.span {ϖ} := fun W i k => by
    have h := sub_mem_span_tiltUniformizer_of_numerator L₁ φ j τ hU1 (W.Jn i k) W.n' (W.matrixLift i k) (W.hNBq i k)
    rwa [hπeq, hAgx, ← hε, ← hϖ] at h
  set mk := Ideal.Quotient.mk (Ideal.span {ϖ}) with hmkdef
  have hu : ∀ W : TransitionWitness L₁ L₂ wa, mk (φ' (tiltChartAlgebraInclusion L₂.doubleChart W.B)) = mk (WittVector.constantCoeff (j W.d)) * mk ε ^ W.n :=
    fun W => by rw [← map_pow, ← map_mul]; exact hmk _ _ (hcu W)
  have hN : ∀ (W : TransitionWitness L₁ L₂ wa) i, mk (∑ k, φ' (tiltChartAlgebraInclusion L₂.doubleChart (W.matrixLift i k)) * β k) =
      mk ε ^ W.n' * mk (∑ k, WittVector.constantCoeff (j (W.Jn i k)) * β k) := fun W i => by
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, map_mul, hmk _ _ (hcN W i k), map_mul, map_pow]; ring
  set U := s.filter (fun W => IsUnit (WittVector.constantCoeff (j W.d))) with hUdef
  have hnon : ∀ W ∈ s, W ∉ U → mk (φ' (tiltChartAlgebraInclusion L₂.doubleChart W.B)) ^ (∑ a, TD.α a) = 0 := fun W hW hWU => by
    have hδ : ¬ IsUnit (WittVector.constantCoeff (j W.d)) := fun h => hWU (Finset.mem_filter.2 ⟨hW, h⟩)
    have hlt : Vp.v (φ' (tiltChartAlgebraInclusion L₂.doubleChart W.B)) < 1 :=
      v_lt_one_of_sub_mem_span Vp (fun h => hδ (isUnit_of_mul_isUnit_left h)) hπ1 (hcu W)
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    rcases hDL (tiltChartAlgebraInclusion L₂.doubleChart W.B) with h1 | h2
    · exact absurd h1 (ne_of_lt hlt)
    · exact mem_span_singleton_of_v_le Vp (by rw [map_pow, hϖ]; exact h2)
  have hpart' : (mk ε * mk η) ^ K = ∑ W ∈ s, mk (φ' (tiltChartAlgebraInclusion L₂.doubleChart (c W))) *
      mk (φ' (tiltChartAlgebraInclusion L₂.doubleChart W.B)) ^ (W.m + ∑ a, TD.α a) := by
    have h := congrArg (fun y => mk (φ' (tiltChartAlgebraInclusion L₂.doubleChart y))) hpart
    simp only [map_add, map_mul, map_pow, map_sum, tiltChartAlgebraInclusion_tiltChartMonomial L₂.doubleChart] at h
    rw [← hϖ, hε', ← hη] at h
    have h0 : mk ϖ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [h0, mul_zero, zero_add] at h
    first | exact h | (rw [mul_pow]; exact h) | simpa [mul_pow] using h
  have hex : ∃ W₀ ∈ s, IsUnit (WittVector.constantCoeff (j W₀.d)) := by
    by_contra hne
    push_neg at hne
    have h0 : (mk ε * mk η) ^ K = 0 := by
      rw [hpart']
      refine Finset.sum_eq_zero (fun W hW => ?_)
      have hWU : W ∉ U := fun h => hne W hW (Finset.mem_filter.1 h).2
      rw [pow_add, hnon W hW hWU, mul_zero, mul_zero]
    have hunit : IsUnit (ε * η) := by
      refine IsUnit.mul (isUnit_iff_exists_inv'.2 ⟨φ (denominatorInv L₁.doubleChart), ?_⟩) (isUnit_iff_exists_inv'.2 ⟨_, hη1⟩)
      rw [hε, ← map_mul, tiltDenominatorInv_mul, map_one]
    rw [← map_mul, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have := isUnit_of_dvd_unit h0 (hunit.pow K)
    exact absurd (v_eq_one_of_isUnit Vp this) (ne_of_lt hπ1)
  obtain ⟨W₀, hW₀s, hW₀u⟩ := hex
  let β'' : TransitionWitness L₁ L₂ wa → Fin L₂.tauData.cB.n → O := fun W i =>
    Ring.inverse (WittVector.constantCoeff (j W.d)) ^ W.m * ∑ k, WittVector.constantCoeff (j (W.Jn i k)) * β k
  have hinvW : ∀ W : TransitionWitness L₁ L₂ wa, IsUnit (WittVector.constantCoeff (j W.d)) → ∀ i,
      WittVector.constantCoeff (j W.d) ^ W.m * β'' W i = ∑ k, WittVector.constantCoeff (j (W.Jn i k)) * β k :=
    fun W hW i => by
      simp only [β'']
      rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ hW, one_pow, one_mul]
  have hMC : ∀ W : TransitionWitness L₁ L₂ wa, IsUnit (WittVector.constantCoeff (j W.d)) →
      BaseMovesClose L₁.tauData L₂.tauData j j' β (β'' W) (Vp.v (∏ i, τ i ^ L₁.tauData.c.C.α i)) := fun W hW =>
    isClose_of_jacobian_congruence L₁ L₂ W.hJ hAC P j τ j' τ' hL1 hL2 hW β (β'' W)
      (fun i => by rw [hinvW W hW i, sub_self]; exact zero_mem _)
  have hWs : ∀ W ∈ U, W ∈ s := fun W h => (Finset.mem_filter.1 h).1
  have hX : ∀ i, ∀ W ∈ U, mk (∑ k, WittVector.constantCoeff (j (W.Jn i k)) * β k) =
      mk (WittVector.constantCoeff (j W.d)) ^ W.m * mk (β'' W₀ i) := fun i W hW => by
    have hWu := (Finset.mem_filter.1 hW).2
    have hinj := hMI P j τ j' τ' β (β'' W) (β'' W₀) hP hL1 hL2 (hMC W hWu) (hMC W₀ hW₀u) i
    rw [hspan] at hinj
    rw [← hinvW W hWu i, map_mul, map_pow, hmk _ _ hinj]
  have hY : ∀ i, mk (WittVector.constantCoeff (j W₀.d)) ^ W₀.m * mk (β'' W₀ i) =
      mk (∑ k, WittVector.constantCoeff (j (W₀.Jn i k)) * β k) := fun i => by
    rw [← hinvW W₀ hW₀u i, map_mul mk (WittVector.constantCoeff (j W₀.d) ^ W₀.m) (β'' W₀ i), map_pow]
  refine isClose_of_jacobian_congruence L₁ L₂ W₀.hJ hAC P j τ j' τ' hL1 hL2 hW₀u _ _ (fun i => ?_)
  rw [hspan, ← Ideal.Quotient.eq]
  obtain ⟨NN, hNN⟩ : ∃ NN : TransitionWitness L₁ L₂ wa → O, ∀ W, NN W = ∑ k, φ' (tiltChartAlgebraInclusion L₂.doubleChart (W.matrixLift i k)) * β k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨XX, hXX⟩ : ∃ XX : TransitionWitness L₁ L₂ wa → O, ∀ W, XX W = ∑ k, WittVector.constantCoeff (j (W.Jn i k)) * β k :=
    ⟨_, fun _ => rfl⟩
  have hka := pow_mul_sum_eq_of_partition_of_unity s U W₀ (fun W => mk (φ' (tiltChartAlgebraInclusion L₂.doubleChart (c W)))) (fun W => mk (φ' (tiltChartAlgebraInclusion L₂.doubleChart W.B)))
    (fun W => mk (WittVector.constantCoeff (j W.d))) (fun W => mk (XX W)) (fun W => mk (NN W))
    (mk ε) (mk η) (mk (φ' (denominatorInv L₂.doubleChart)) ^ K)
    (mk (β'' W₀ i)) (fun W => W.n) (fun W => W.n') (fun W => W.m) (fun W => W.n * W.m + T - W.n')
    (∑ a, TD.α a) K T
    (by rw [← mul_pow, ← map_mul, hη1, map_one, one_pow])
    (fun W _ => hu W) (fun W _ => by rw [hNN, hXX]; exact hN W i) (fun W hW => by rw [hXX]; exact hX i W hW)
    (by rw [hXX]; exact hY i) (fun W hW hWU => hnon W hW hWU) hpart'
    (fun W hW => Nat.sub_add_cancel (le_add_left (hT W hW)))
  have eL : WittVector.constantCoeff (j W₀.d) ^ W₀.m * ∑ k, φ' (gluingMatrix L₁ L₂ K s c T i k) * β k =
      WittVector.constantCoeff (j W₀.d) ^ W₀.m * (φ' (denominatorInv L₂.doubleChart) ^ K * ∑ W ∈ s, φ' (tiltChartAlgebraInclusion L₂.doubleChart (c W)) *
        φ' (tiltChartAlgebraInclusion L₂.doubleChart W.B) ^ (∑ a, TD.α a) * NN W * ε ^ (W.n * W.m + T - W.n')) := by
    rw [sum_map_gluingMatrix_mul, hε']; simp only [← hNN]
  have eR : ∑ k, WittVector.constantCoeff (j (W₀.Jn i k)) * (φ' x ^ (T + K) * β k) = ε ^ (T + K) * XX W₀ := by
    rw [hXX, hxε, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [eL, eR]
  simp only [map_mul, map_pow, map_sum]
  exact hka
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices
