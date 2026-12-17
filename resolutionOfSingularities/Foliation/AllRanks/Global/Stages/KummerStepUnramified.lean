import Foliation.AllRanks.Global.Stages.KummerStepChartMap
namespace Foliation.AllRanks.Global.Stages end Foliation.AllRanks.Global.Stages

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages.KummerStep

open Polynomial Resolution

section Field

variable {E : Type u} [Field E] {M : Type v} [CommRing M] (π : M →+* E)

abbrev imageSubfield := Subfield.closure (Set.range π)

def toImageSubfield : M →+* imageSubfield π := π.codRestrict (imageSubfield π) (fun m => Subfield.subset_closure ⟨m, rfl⟩)

lemma toImageSubfield_coe (m : M) : ((toImageSubfield π m : imageSubfield π) : E) = π m := rfl

lemma exists_clear_denominator (x : imageSubfield π) : ∃ a d : M, π d ≠ 0 ∧ toImageSubfield π a = toImageSubfield π d * x := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.mp x.2
  have hrange : Subring.closure (Set.range π) = π.range := by
    rw [← RingHom.coe_range]; exact Subring.closure_eq _
  rw [hrange] at hy hz
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨d, rfl⟩ := hz
  by_cases hd : π d = 0
  · refine ⟨0, 1, by simp, Subtype.ext ?_⟩
    show π 0 = π 1 * (x : E)
    rw [← hyz, hd, div_zero, RingHom.map_zero, mul_zero]
  · refine ⟨a, d, hd, Subtype.ext ?_⟩
    show π a = π d * (x : E)
    rw [← hyz]; field_simp

lemma exists_clear_denominator_polynomial (p : (imageSubfield π)[X]) : ∃ d : M, π d ≠ 0 ∧ ∃ p' : M[X], p'.map (toImageSubfield π) = C (toImageSubfield π d) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d1, hd1, p1, hp1⟩ := hp
    obtain ⟨d2, hd2, p2, hp2⟩ := hq
    refine ⟨d1 * d2, by rw [RingHom.map_mul]; exact mul_ne_zero hd1 hd2, p1 * C d2 + p2 * C d1, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hp1, hp2, Polynomial.map_C,
      Polynomial.map_C, RingHom.map_mul, C_mul]
    ring
  | monomial k c =>
    obtain ⟨a, d, hd, had⟩ := exists_clear_denominator π c
    refine ⟨d, hd, monomial k a, ?_⟩
    rw [Polynomial.map_monomial, had, C_mul_monomial]

end Field

variable {M : Type v} [CommRing M]

lemma adjoinRoot_mk_mem_map {I : Ideal M} (f p : M[X]) (hp : ∀ k, p.coeff k ∈ I) :
    AdjoinRoot.mk f p ∈ I.map (AdjoinRoot.of f) := by
  have h1 : p ∈ I.map (Polynomial.C : M →+* M[X]) := Ideal.mem_map_C_iff.mpr hp
  have h2 := Ideal.mem_map_of_mem (AdjoinRoot.mk f) h1
  rw [Ideal.map_map] at h2
  exact h2

lemma exists_uniform_multiplier {E : Type u} [Field E] (π : M →+* E) [IsNoetherianRing M] (R : Ideal M)
    (hloc : ∀ y ∈ RingHom.ker π, ∃ u ∉ RingHom.ker π, u * y ∈ R) :
    ∃ U ∉ RingHom.ker π, ∀ y ∈ RingHom.ker π, U * y ∈ R := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (RingHom.ker π) : (RingHom.ker π).FG)
  have hmem : ∀ y ∈ (S : Set M), y ∈ RingHom.ker π := fun y hy => hS ▸ Submodule.subset_span hy
  choose! uf huf using fun y (hy : y ∈ (S : Set M)) => hloc y (hmem y hy)
  refine ⟨∏ y ∈ S, uf y, ?_, ?_⟩
  · rw [RingHom.mem_ker, _root_.map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun y hy h => (huf y hy).1 (RingHom.mem_ker.mpr h))
  · intro y hy
    rw [← hS] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      rw [← Finset.mul_prod_erase S uf hx, mul_comm (uf x), mul_assoc]
      exact R.mul_mem_left _ (huf x hx).2
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add]; exact R.add_mem hx hz
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact R.mul_mem_left _ hx

lemma map_mul_mem_map_of_forall {N : Type*} [CommRing N] (φ : M →+* N) {I R : Ideal M} {U : M}
    (hU : ∀ y ∈ I, U * y ∈ R) : ∀ z ∈ I.map φ, φ U * z ∈ R.map φ := by
  intro z hz
  rw [Ideal.map, Ideal.span] at hz
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; rw [← RingHom.map_mul]; exact Ideal.mem_map_of_mem _ (hU y hy)
  | zero => simp
  | add x w _ _ hx hw => rw [mul_add]; exact Ideal.add_mem _ hx hw
  | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

variable {E : Type u} [Field E] (π : M →+* E) {r : ℕ} (ci : BlowupChartData M r) (t : E)

def _root_.Foliation.AllRanks.Global.Stages.adjoinRootToKummerChartRing : ci.AdjoinRadical →+* ci.chartRing := (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway).codRestrict ci.chartRing (LocalizedChart.algebraMap_ms_mem ci)

lemma adjoinRootToKummerChartRing_coe (a : ci.AdjoinRadical) : ((adjoinRootToKummerChartRing ci a : ci.chartRing) : ci.AdjoinRadicalAway) = algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway a := rfl

lemma adjoinRootToKummerChartRing_of (m : M) : adjoinRootToKummerChartRing ci (AdjoinRoot.of ci.radicalPolynomial m) = algebraMap M ci.chartRing m :=
  Subtype.ext (by rw [adjoinRootToKummerChartRing_coe, ← BlowupChartTransforms.ι_apply]; rfl)

variable (hF : π ci.radicand ≠ 0) (hwN : ci.denominator * ci.exponent ≠ 0) (ht : t ^ (ci.denominator * ci.exponent) = π ci.radicand)

lemma rootLift_mk (q : M[X]) :
    rootLift ci π t hF hwN ht (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.mk ci.radicalPolynomial q)) = q.eval₂ π t := by
  rw [rootLift, IsLocalization.Away.lift_eq, AdjoinRoot.lift_mk]

theorem kummerChartMap_unramified [IsNoetherianRing M] (hu : IsUnit ((ci.denominator * ci.exponent : ℕ) : M)) (R : Ideal M)
    (hloc : ∀ y ∈ RingHom.ker π, ∃ u ∉ RingHom.ker π, u * y ∈ R) :
    ∀ y ∈ RingHom.ker (kummerChartMap ci π t hF hwN ht), ∃ u ∉ RingHom.ker (kummerChartMap ci π t hF hwN ht),
      u * y ∈ R.map (algebraMap M ci.chartRing) := by
  intro y hy
  obtain ⟨U, hU, hUR⟩ := exists_uniform_multiplier π R hloc
  obtain ⟨⟨a, ⟨_, K, rfl⟩⟩, hya⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial)) (y : ci.AdjoinRadicalAway)
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  have hsK : algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.root ci.radicalPolynomial ^ K) = ci.radical ^ K := by rw [RingHom.map_pow]; rfl
  change (y : ci.AdjoinRadicalAway) * algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.root ci.radicalPolynomial ^ K) = _ at hya
  rw [hsK] at hya
  have hq0 : q.eval₂ π t = 0 := by
    rw [← rootLift_mk π ci t hF hwN ht, ← hya, RingHom.map_mul]
    have : rootLift ci π t hF hwN ht (y : ci.AdjoinRadicalAway) = 0 := RingHom.mem_ker.mp hy
    rw [this, zero_mul]
  have hcompK : (algebraMap (imageSubfield π) E).comp (toImageSubfield π) = π := RingHom.ext (fun m => rfl)
  have hnK : ((ci.denominator * ci.exponent : ℕ) : imageSubfield π) ≠ 0 := by
    have := (hu.map (toImageSubfield π)).ne_zero; rwa [_root_.map_natCast] at this
  have hFK : toImageSubfield π ci.radicand ≠ 0 := fun h => hF (by rw [← toImageSubfield_coe, h]; rfl)
  have hsep : (X ^ (ci.denominator * ci.exponent) - C (toImageSubfield π ci.radicand)).Separable := separable_X_pow_sub_C _ hnK hFK
  have hf0t : aeval t (X ^ (ci.denominator * ci.exponent) - C (toImageSubfield π ci.radicand)) = 0 := by
    rw [_root_.map_sub, _root_.map_pow, aeval_X, aeval_C]
    show t ^ (ci.denominator * ci.exponent) - π ci.radicand = 0
    rw [ht, sub_self]
  obtain ⟨ν, hν⟩ := minpoly.dvd (imageSubfield π) t hf0t
  have hqK : aeval t (q.map (toImageSubfield π)) = 0 := by
    rw [aeval_def, eval₂_map, hcompK]; exact hq0
  obtain ⟨h0, hh0⟩ := minpoly.dvd (imageSubfield π) t hqK
  have hcop : IsCoprime (minpoly (imageSubfield π) t) ν := by rw [hν] at hsep; exact hsep.isCoprime
  have hνt : aeval t ν ≠ 0 := (aeval_ne_zero_of_isCoprime hcop t).resolve_left (by simp [minpoly.aeval])
  have hkey : q.map (toImageSubfield π) * ν = (X ^ (ci.denominator * ci.exponent) - C (toImageSubfield π ci.radicand)) * h0 := by rw [hh0, hν]; ring
  obtain ⟨d1, hd1, ν', hν'⟩ := exists_clear_denominator_polynomial π ν
  obtain ⟨d2, hd2, h', hh'⟩ := exists_clear_denominator_polynomial π h0
  have hp : ci.radicalPolynomial.map (toImageSubfield π) = X ^ (ci.denominator * ci.exponent) - C (toImageSubfield π ci.radicand) := by simp [BlowupChartData.radicalPolynomial]
  have hZ : (q * (ν' * C d2) - ci.radicalPolynomial * (h' * C d1)).map (toImageSubfield π) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, hν', hh', Polynomial.map_C, hp]
    calc q.map (toImageSubfield π) * (C (toImageSubfield π d1) * ν * C (toImageSubfield π d2)) -
          (X ^ (ci.denominator * ci.exponent) - C (toImageSubfield π ci.radicand)) * (C (toImageSubfield π d2) * h0 * C (toImageSubfield π d1))
        = C (toImageSubfield π d1) * C (toImageSubfield π d2) * (q.map (toImageSubfield π) * ν - (X ^ (ci.denominator * ci.exponent) - C (toImageSubfield π ci.radicand)) * h0) := by ring
      _ = 0 := by rw [hkey, sub_self, mul_zero]
  have hZc : ∀ k, (q * (ν' * C d2) - ci.radicalPolynomial * (h' * C d1)).coeff k ∈ RingHom.ker π := by
    intro k
    have := congrArg (fun p => p.coeff k) hZ
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [RingHom.mem_ker, ← toImageSubfield_coe, this]; rfl
  have hmkZ : AdjoinRoot.mk ci.radicalPolynomial (q * (ν' * C d2) - ci.radicalPolynomial * (h' * C d1)) =
      AdjoinRoot.mk ci.radicalPolynomial q * AdjoinRoot.mk ci.radicalPolynomial (ν' * C d2) := by
    rw [RingHom.map_sub, RingHom.map_mul (AdjoinRoot.mk ci.radicalPolynomial) ci.radicalPolynomial, AdjoinRoot.mk_self, zero_mul, sub_zero, RingHom.map_mul]
  have hmem := adjoinRoot_mk_mem_map ci.radicalPolynomial _ hZc
  have hmem2 := Ideal.mem_map_of_mem (adjoinRootToKummerChartRing ci) hmem
  rw [Ideal.map_map] at hmem2
  have hcomp : (adjoinRootToKummerChartRing ci).comp (AdjoinRoot.of ci.radicalPolynomial) = algebraMap M ci.chartRing := RingHom.ext (adjoinRootToKummerChartRing_of ci)
  rw [hcomp, hmkZ] at hmem2
  have hyq : y * ci.radicalInChart ^ K = adjoinRootToKummerChartRing ci (AdjoinRoot.mk ci.radicalPolynomial q) := Subtype.ext (by
    rw [adjoinRootToKummerChartRing_coe, Subalgebra.coe_mul, SubmonoidClass.coe_pow]; exact hya)
  have hz : adjoinRootToKummerChartRing ci (AdjoinRoot.mk ci.radicalPolynomial (ν' * C d2)) * (y * ci.radicalInChart ^ K) ∈
      (RingHom.ker π).map (algebraMap M ci.chartRing) := by
    rw [hyq, ← RingHom.map_mul, mul_comm]; exact hmem2
  have hfin := map_mul_mem_map_of_forall (algebraMap M ci.chartRing) hUR _ hz
  refine ⟨algebraMap M ci.chartRing U * adjoinRootToKummerChartRing ci (AdjoinRoot.mk ci.radicalPolynomial (ν' * C d2)) * ci.radicalInChart ^ K, ?_, ?_⟩
  · rw [RingHom.mem_ker, RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, kummerChartMap_algebraMap, kummerChartMap_radicalInChart]
    refine mul_ne_zero (mul_ne_zero (fun h => hU (RingHom.mem_ker.mpr h)) ?_)
      (pow_ne_zero _ (root_ne_zero ci π t hF hwN ht))
    rw [kummerChartMap_apply, adjoinRootToKummerChartRing_coe, rootLift_mk]
    have e1 : (ν' * C d2).eval₂ π t = aeval t ((ν' * C d2).map (toImageSubfield π)) := by
      rw [aeval_def, eval₂_map, hcompK]
    rw [e1, Polynomial.map_mul, hν', Polynomial.map_C, _root_.map_mul, _root_.map_mul, aeval_C, aeval_C]
    exact mul_ne_zero (mul_ne_zero (by exact hd1) hνt) (by exact hd2)
  · have e : algebraMap M ci.chartRing U * adjoinRootToKummerChartRing ci (AdjoinRoot.mk ci.radicalPolynomial (ν' * C d2)) * ci.radicalInChart ^ K * y =
        algebraMap M ci.chartRing U * (adjoinRootToKummerChartRing ci (AdjoinRoot.mk ci.radicalPolynomial (ν' * C d2)) * (y * ci.radicalInChart ^ K)) := by ring
    rw [e]; exact hfin

end Foliation.AllRanks.Global.Stages.KummerStep
