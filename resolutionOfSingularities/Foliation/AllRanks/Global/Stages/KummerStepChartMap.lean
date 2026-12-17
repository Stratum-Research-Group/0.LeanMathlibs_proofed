import Foliation.AllRanks.Global.Stages.KummerStepEtale
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages.KummerStep

open Polynomial Resolution

variable {E : Type u} [Field E] {M : Type v} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (π : M →+* E) (t : E)

lemma poly_eval₂_root_eq_zero (ht : t ^ (ci.denominator * ci.exponent) = π ci.radicand) : ci.radicalPolynomial.eval₂ π t = 0 := by
  simp [BlowupChartData.radicalPolynomial, ht]

lemma root_ne_zero (hF : π ci.radicand ≠ 0) (hwN : ci.denominator * ci.exponent ≠ 0) (ht : t ^ (ci.denominator * ci.exponent) = π ci.radicand) : t ≠ 0 := by
  rintro rfl; apply hF; rw [← ht, zero_pow hwN]

def rootLift (hF : π ci.radicand ≠ 0) (hwN : ci.denominator * ci.exponent ≠ 0) (ht : t ^ (ci.denominator * ci.exponent) = π ci.radicand) : ci.AdjoinRadicalAway →+* E :=
  IsLocalization.Away.lift (AdjoinRoot.root ci.radicalPolynomial) (g := AdjoinRoot.lift π t (poly_eval₂_root_eq_zero ci π t ht))
    (by rw [AdjoinRoot.lift_root]; exact isUnit_iff_ne_zero.mpr (root_ne_zero ci π t hF hwN ht))

variable (hF : π ci.radicand ≠ 0) (hwN : ci.denominator * ci.exponent ≠ 0) (ht : t ^ (ci.denominator * ci.exponent) = π ci.radicand)

lemma rootLift_ι (f : M) : rootLift ci π t hF hwN ht (ci.toAdjoinRadicalAway f) = π f := by
  rw [BlowupChartTransforms.ι_apply, rootLift, IsLocalization.Away.lift_eq, AdjoinRoot.lift_of]

lemma rootLift_radical : rootLift ci π t hF hwN ht ci.radical = t := by
  show rootLift ci π t hF hwN ht (algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.root ci.radicalPolynomial)) = t
  rw [rootLift, IsLocalization.Away.lift_eq, AdjoinRoot.lift_root]

lemma rootLift_radicalInv : rootLift ci π t hF hwN ht ci.radicalInv = t⁻¹ := by
  have h := congrArg (rootLift ci π t hF hwN ht) (BlowupChartTransforms.radicalInv_mul_radical ci)
  rw [_root_.map_mul, _root_.map_one, rootLift_radical] at h
  exact eq_inv_of_mul_eq_one_left h

lemma rootLift_radicalZpow_neg (k : ℕ) : rootLift ci π t hF hwN ht (ci.radicalZpow (-(k : ℤ))) = (t ^ k)⁻¹ := by
  rw [BlowupChartTransforms.radicalZpow_neg_natCast, _root_.map_pow, rootLift_radicalInv, inv_pow]

def kummerChartMap : ci.chartRing →+* E := (rootLift ci π t hF hwN ht).comp (ci.chartRing.val : ci.chartRing →ₐ[M] ci.AdjoinRadicalAway).toRingHom

lemma kummerChartMap_apply (m : ci.chartRing) : kummerChartMap ci π t hF hwN ht m = rootLift ci π t hF hwN ht (m : ci.AdjoinRadicalAway) := rfl

lemma kummerChartMap_algebraMap (f : M) : kummerChartMap ci π t hF hwN ht (algebraMap M ci.chartRing f) = π f := rootLift_ι ci π t hF hwN ht f

lemma kummerChartMap_radicalInChart : kummerChartMap ci π t hF hwN ht ci.radicalInChart = t := rootLift_radical ci π t hF hwN ht

lemma kummerChartMap_unique (π1' : ci.chartRing →+* E) (h1 : ∀ f, π1' (algebraMap M ci.chartRing f) = π f) (h2 : π1' ci.radicalInChart = t) :
    π1' = kummerChartMap ci π t hF hwN ht := by
  have hu : ∀ y : Submonoid.powers ci.radicalInChart, IsUnit (π1' y) := by
    rintro ⟨y, k, rfl⟩
    show IsUnit (π1' (ci.radicalInChart ^ k))
    rw [_root_.map_pow, h2]; exact (isUnit_iff_ne_zero.mpr (root_ne_zero ci π t hF hwN ht)).pow k
  let j : ci.AdjoinRadicalAway →+* E := IsLocalization.lift (M := Submonoid.powers ci.radicalInChart) (S := ci.AdjoinRadicalAway) hu
  have hj : ∀ m : ci.chartRing, j (algebraMap ci.chartRing ci.AdjoinRadicalAway m) = π1' m := fun m => IsLocalization.lift_eq hu m
  have hjk : j = rootLift ci π t hF hwN ht := by
    apply LocalizedChart.ls_hom_ext
    · intro f
      rw [rootLift_ι]
      have := hj (algebraMap M ci.chartRing f)
      rw [h1] at this
      exact this
    · rw [rootLift_radical]
      have := hj ci.radicalInChart
      rw [h2] at this
      exact this
  ext m
  rw [← hj m, hjk]; rfl

lemma transform_mem_chartRing (hw : 1 ≤ ci.denominator) {f : M} (hf : f ∈ ci.reesIdeal ci.exponent) :
    ci.toAdjoinRadicalAway f * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ)) ∈ ci.chartRing := by
  apply BlowupChartTransforms.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw
  have hw' : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (by omega : ci.denominator ≠ 0)
  have : (((ci.denominator * ci.exponent : ℕ) : ℤ) : ℚ) / ci.denominator = ci.exponent := by push_cast; field_simp
  rw [this]; exact hf

lemma kummerChartMap_transform (hw : 1 ≤ ci.denominator) {f : M} (hf : f ∈ ci.reesIdeal ci.exponent) :
    kummerChartMap ci π t hF hwN ht ⟨_, KummerStep.transform_mem_chartRing ci hw hf⟩ = π f * (π ci.radicand)⁻¹ := by
  rw [kummerChartMap_apply]
  show rootLift ci π t hF hwN ht (ci.toAdjoinRadicalAway f * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ))) = _
  rw [_root_.map_mul, rootLift_ι, rootLift_radicalZpow_neg, ht]

lemma subset_range_kummerChartMap (hw : 1 ≤ ci.denominator) :
    (Set.range π ∪ {t} ∪ {z | ∃ f ∈ ci.reesIdeal ci.exponent, z = π f * (π ci.radicand)⁻¹}) ⊆ Set.range (kummerChartMap ci π t hF hwN ht) := by
  rintro z ((⟨f, rfl⟩ | hz) | ⟨f, hf, rfl⟩)
  · exact ⟨_, kummerChartMap_algebraMap ci π t hF hwN ht f⟩
  · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact ⟨_, kummerChartMap_radicalInChart ci π t hF hwN ht⟩
  · exact ⟨_, kummerChartMap_transform ci π t hF hwN ht hw hf⟩

lemma isIntegral_of_pow_mem {S : Subalgebra ℤ E} {x : E} {k : ℕ} (hk : k ≠ 0) (hx : x ^ k ∈ S) :
    IsIntegral S x := by
  refine ⟨X ^ k - Polynomial.C ⟨x ^ k, hx⟩, monic_X_pow_sub_C _ hk, ?_⟩
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  show x ^ k - x ^ k = 0
  exact sub_self _

lemma pow_mem_Jr_of_mem_idealGens (hw : 1 ≤ ci.denominator) {g : M} {n m' : ℕ} (hg : (g, n) ∈ ci.idealGens) (hm : ci.exponent * ci.denominator = m' * n) :
    g ^ m' ∈ ci.reesIdeal ci.exponent := by
  unfold BlowupChartData.reesIdeal reesOfGens
  apply Ideal.subset_span
  refine ⟨List.replicate m' (g, (n : ℚ) / ci.denominator), ?_, ?_, ?_⟩
  · intro p hp
    rw [List.eq_of_mem_replicate hp]
    exact ⟨g, n, hg, rfl⟩
  · have hw' : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (by omega : ci.denominator ≠ 0)
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    have : (m' : ℚ) * ((n : ℚ) / ci.denominator) = ci.exponent := by
      have h2 : ((ci.exponent * ci.denominator : ℕ) : ℚ) = ((m' * n : ℕ) : ℚ) := by rw [hm]
      push_cast at h2
      field_simp; linarith
    rw [this]
  · simp [List.map_replicate, List.prod_replicate]

theorem kummerChartMap_isIntegral (hw : 1 ≤ ci.denominator) (hSJ : ∀ q ∈ ci.idealGens, 0 < q.2 ∧ ∃ m : ℕ, ci.exponent * ci.denominator = m * q.2)
    (m : ci.chartRing) : IsIntegral (adjoinRootAndQuotients ci π t) (kummerChartMap ci π t hF hwN ht m) := by
  have hmem : ∀ z ∈ (Set.range π ∪ {t} ∪ {z | ∃ f ∈ ci.reesIdeal ci.exponent, z = π f * (π ci.radicand)⁻¹}),
      IsIntegral (adjoinRootAndQuotients ci π t) z := fun z hz =>
    isIntegral_algebraMap (R := adjoinRootAndQuotients ci π t) (x := ⟨z, Algebra.subset_adjoin hz⟩)
  obtain ⟨m, hm⟩ := m
  rw [kummerChartMap_apply]
  show IsIntegral _ (rootLift ci π t hF hwN ht m)
  unfold BlowupChartData.chartRing at hm
  induction hm using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [rootLift_radical]; exact hmem t (Or.inl (Or.inr rfl))
    · obtain ⟨hq0, m', hm'⟩ := hSJ q hq
      have hm0 : m' ≠ 0 := by
        rintro rfl; apply hwN; rw [mul_comm]; simpa using hm'
      refine KummerStep.isIntegral_of_pow_mem hm0 ?_
      have hgm := pow_mem_Jr_of_mem_idealGens ci hw (g := q.1) (n := q.2) hq hm'
      have e1 : (rootLift ci π t hF hwN ht (ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)))) ^ m' =
          π (q.1 ^ m') * (π ci.radicand)⁻¹ := by
        rw [_root_.map_mul, rootLift_ι, rootLift_radicalZpow_neg, mul_pow, _root_.map_pow, inv_pow, ← pow_mul, ← ht]
        congr 2
        rw [mul_comm ci.denominator ci.exponent, hm', mul_comm]
      rw [e1]
      exact Algebra.subset_adjoin (Or.inr ⟨_, hgm, rfl⟩)
  | algebraMap f =>
    show IsIntegral _ (rootLift ci π t hF hwN ht (ci.toAdjoinRadicalAway f))
    rw [rootLift_ι]; exact hmem _ (Or.inl (Or.inl ⟨f, rfl⟩))
  | add x y _ _ hx hy => rw [_root_.map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [_root_.map_mul]; exact hx.mul hy

theorem kummerChartMap_isAlgebraic (K : Subfield E) (hw : 1 ≤ ci.denominator) (hSJ : ∀ q ∈ ci.idealGens, 0 < q.2 ∧ ∃ m : ℕ, ci.exponent * ci.denominator = m * q.2)
    (halg : ∀ m, IsAlgebraic K (π m)) (m : ci.chartRing) : IsAlgebraic K (kummerChartMap ci π t hF hwN ht m) := by
  rw [isAlgebraic_iff_isIntegral]
  have hFi : IsIntegral K (π ci.radicand) := (halg _).isIntegral
  obtain ⟨m, hm⟩ := m
  rw [kummerChartMap_apply]
  show IsIntegral _ (rootLift ci π t hF hwN ht m)
  unfold BlowupChartData.chartRing at hm
  induction hm using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [rootLift_radical]
      refine IsIntegral.of_pow (Nat.pos_of_ne_zero hwN) ?_
      rw [ht]; exact hFi
    · obtain ⟨hq0, m', hm'⟩ := hSJ q hq
      have hm0 : m' ≠ 0 := by
        rintro rfl; apply hwN; rw [mul_comm]; simpa using hm'
      refine IsIntegral.of_pow (Nat.pos_of_ne_zero hm0) ?_
      have e1 : (rootLift ci π t hF hwN ht (ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)))) ^ m' =
          π (q.1 ^ m') * (π ci.radicand)⁻¹ := by
        rw [_root_.map_mul, rootLift_ι, rootLift_radicalZpow_neg, mul_pow, _root_.map_pow, inv_pow, ← pow_mul, ← ht]
        congr 2
        rw [mul_comm ci.denominator ci.exponent, hm', mul_comm]
      rw [e1]
      exact (halg _).isIntegral.mul hFi.inv
  | algebraMap f =>
    show IsIntegral _ (rootLift ci π t hF hwN ht (ci.toAdjoinRadicalAway f))
    rw [rootLift_ι]; exact (halg f).isIntegral
  | add x y _ _ hx hy => rw [_root_.map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [_root_.map_mul]; exact hx.mul hy

theorem etale_kummerChart_away {M0 : Type v} [CommRing M0] (σ0 : M0 →+* M) (g0 : M)
    (het : RingHom.Etale ((algebraMap M (Localization.Away g0)).comp σ0))
    (hwN1 : 1 ≤ ci.denominator * ci.exponent) (hu : IsUnit ((ci.denominator * ci.exponent : ℕ) : M)) :
    RingHom.Etale ((algebraMap ci.chartRing (Localization.Away (ci.radicalInChart * algebraMap M ci.chartRing g0))).comp
      ((algebraMap M ci.chartRing).comp σ0)) := by
  haveI : Algebra.Etale M ci.AdjoinRadicalAway := etale_away_root_X_pow_sub_C (ci.denominator * ci.exponent) hwN1 hu ci.radicand
  have h1 := etale_comp_of_etale_away σ0 g0 het ci.AdjoinRadicalAway (Localization.Away (algebraMap M ci.AdjoinRadicalAway g0))
  haveI : IsScalarTower ci.chartRing ci.AdjoinRadicalAway (Localization.Away (algebraMap M ci.AdjoinRadicalAway g0)) := inferInstance
  haveI : IsLocalization.Away (algebraMap ci.chartRing ci.AdjoinRadicalAway (algebraMap M ci.chartRing g0))
      (Localization.Away (algebraMap M ci.AdjoinRadicalAway g0)) := by
    change IsLocalization.Away (algebraMap M ci.AdjoinRadicalAway g0) (Localization.Away (algebraMap M ci.AdjoinRadicalAway g0))
    infer_instance
  haveI : IsLocalization.Away (ci.radicalInChart * algebraMap M ci.chartRing g0) (Localization.Away (algebraMap M ci.AdjoinRadicalAway g0)) :=
    IsLocalization.Away.mul' (S := ci.AdjoinRadicalAway) _ ci.radicalInChart (algebraMap M ci.chartRing g0)
  let e := IsLocalization.algEquiv (Submonoid.powers (ci.radicalInChart * algebraMap M ci.chartRing g0))
    (Localization.Away (algebraMap M ci.AdjoinRadicalAway g0)) (Localization.Away (ci.radicalInChart * algebraMap M ci.chartRing g0))
  have h2 := RingHom.Etale.respectsIso.1 _ e.toRingEquiv h1
  convert h2 using 1
  ext x
  show _ = e (algebraMap ci.chartRing (Localization.Away (algebraMap M ci.AdjoinRadicalAway g0)) (algebraMap M ci.chartRing (σ0 x)))
  rw [AlgEquiv.commutes]; rfl

end Foliation.AllRanks.Global.Stages.KummerStep
