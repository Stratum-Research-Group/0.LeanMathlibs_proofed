import Foliation.AllRanks.Resolution.ChartRingGenerators

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.WeightScaling

open Polynomial Resolution BlowupChartGenerators

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (c : ℕ)

def scaleWeight : BlowupChartData M r :=
  {ci with denominator := c * ci.denominator, scaledWeight := (fun l => c * ci.scaledWeight l), idealGens := ci.idealGens.map (fun g => (g.1, c * g.2))}

theorem reesGens_scaleWeight (hc : 1 ≤ c) : (scaleWeight ci c).reesGens = ci.reesGens := by
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  ext q
  simp only [BlowupChartData.reesGens, scaleWeight, List.mem_map, Set.mem_setOf_eq]
  constructor
  · rintro ⟨g, n, ⟨⟨g0, n0⟩, h0, he⟩, rfl⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨g0, n0, h0, ?_⟩
    push_cast
    try rw [mul_div_mul_left _ _ hc']
  · rintro ⟨g, n, h0, rfl⟩
    refine ⟨g, c * n, ⟨(g, n), h0, rfl⟩, ?_⟩
    push_cast
    try rw [mul_div_mul_left _ _ hc']

theorem jr_scaleWeight (hc : 1 ≤ c) : (scaleWeight ci c).reesIdeal = ci.reesIdeal := by
  unfold BlowupChartData.reesIdeal
  rw [reesGens_scaleWeight ci c hc]

theorem hyp_scaleWeight (Δ : DerivationDatum M) (hr : Δ.rank = r) (v : List ℚ) (hc : 1 ≤ c) (h : ci.ChartHypotheses Δ hr v) :
    (scaleWeight ci c).ChartHypotheses Δ hr v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  unfold BlowupChartData.ChartHypotheses
  rw [jr_scaleWeight ci c hc]
  refine ⟨h1, ?_, h3, h4, h5, h6, h7, h8, ?_, ?_, h11, h12, h13, h14, h15, h16⟩
  · show 1 ≤ c * ci.denominator
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · intro l
    show ((c * ci.scaledWeight l : ℕ) : ℚ) = ((c * ci.denominator : ℕ) : ℚ) / ci.invariant l
    push_cast
    rw [h9 l]
    ring
  · intro q hq
    simp only [scaleWeight, List.mem_map] at hq
    obtain ⟨⟨g, n⟩, hgn, rfl⟩ := hq
    obtain ⟨hn, m, hm⟩ := h10 _ hgn
    refine ⟨Nat.mul_pos (by omega) hn, m, ?_⟩
    show ci.exponent * (c * ci.denominator) = m * (c * n)
    simp only at hm
    calc ci.exponent * (c * ci.denominator) = c * (ci.exponent * ci.denominator) := by ring
      _ = c * (m * n) := by rw [hm]
      _ = m * (c * n) := by ring

theorem poly_eval_radical_pow_eq_zero (hc : 1 ≤ c) :
    ci.radicalPolynomial.eval₂ (Algebra.ofId M (scaleWeight ci c).AdjoinRadicalAway : M →+* (scaleWeight ci c).AdjoinRadicalAway) ((scaleWeight ci c).radical ^ c) = 0 := by
  rw [eval₂_poly, ← pow_mul]
  have h := radical_pow (scaleWeight ci c)
  have e : (scaleWeight ci c).denominator * (scaleWeight ci c).exponent = c * (ci.denominator * ci.exponent) := by
    show c * ci.denominator * ci.exponent = c * (ci.denominator * ci.exponent)
    ring
  rw [e] at h
  rw [h, sub_eq_zero]
  rfl

def liftRootToPow (hc : 1 ≤ c) : ci.AdjoinRadical →ₐ[M] (scaleWeight ci c).AdjoinRadicalAway :=
  AdjoinRoot.liftAlgHom ci.radicalPolynomial (Algebra.ofId M (scaleWeight ci c).AdjoinRadicalAway) ((scaleWeight ci c).radical ^ c) (poly_eval_radical_pow_eq_zero ci c hc)

theorem liftRootToPow_root (hc : 1 ≤ c) : liftRootToPow ci c hc (AdjoinRoot.root ci.radicalPolynomial) = (scaleWeight ci c).radical ^ c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem isUnit_liftRootToPow_root (hc : 1 ≤ c) : IsUnit (liftRootToPow ci c hc (AdjoinRoot.root ci.radicalPolynomial)) := by
  rw [liftRootToPow_root]
  exact (radical_isUnit _).pow c

def weightScaleAlgHom (hc : 1 ≤ c) : ci.AdjoinRadicalAway →ₐ[M] (scaleWeight ci c).AdjoinRadicalAway :=
  IsLocalization.Away.liftAlgHom (AdjoinRoot.root ci.radicalPolynomial) (isUnit_liftRootToPow_root ci c hc)

theorem weightScaleAlgHom_ι (hc : 1 ≤ c) (f : M) : weightScaleAlgHom ci c hc (ci.toAdjoinRadicalAway f) = (scaleWeight ci c).toAdjoinRadicalAway f :=
  (weightScaleAlgHom ci c hc).commutes f

theorem weightScaleAlgHom_radical (hc : 1 ≤ c) : weightScaleAlgHom ci c hc ci.radical = (scaleWeight ci c).radical ^ c := by
  unfold weightScaleAlgHom BlowupChartData.radical
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact liftRootToPow_root ci c hc

theorem weightScaleAlgHom_radicalInv (hc : 1 ≤ c) : weightScaleAlgHom ci c hc ci.radicalInv = (scaleWeight ci c).radicalInv ^ c := by
  have h1 : weightScaleAlgHom ci c hc ci.radicalInv * (scaleWeight ci c).radical ^ c = 1 := by
    rw [← weightScaleAlgHom_radical ci c hc, ← _root_.map_mul, radicalInv_mul_radical, _root_.map_one]
  calc weightScaleAlgHom ci c hc ci.radicalInv = weightScaleAlgHom ci c hc ci.radicalInv * ((scaleWeight ci c).radical * (scaleWeight ci c).radicalInv) ^ c := by
        rw [radical_mul_radicalInv, one_pow, mul_one]
    _ = (weightScaleAlgHom ci c hc ci.radicalInv * (scaleWeight ci c).radical ^ c) * (scaleWeight ci c).radicalInv ^ c := by
        rw [mul_pow, mul_assoc]
    _ = (scaleWeight ci c).radicalInv ^ c := by rw [h1, one_mul]

end Foliation.AllRanks.Resolution.WeightScaling
