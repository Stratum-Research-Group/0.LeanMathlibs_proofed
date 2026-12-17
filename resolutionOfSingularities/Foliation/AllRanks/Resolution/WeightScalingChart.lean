import Foliation.AllRanks.Resolution.WeightScalingMaps

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.WeightScaling

open Polynomial Resolution BlowupChartGenerators

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (c : ℕ)

theorem weightScaleAlgHom_radical_mem_chartRing (hc : 1 ≤ c) : weightScaleAlgHom ci c hc ci.radical ∈ (scaleWeight ci c).chartRing := by
  rw [weightScaleAlgHom_radical]
  exact Subalgebra.pow_mem _ (BlowupChartData.radical_mem_chartRing _) _

theorem weightScaleAlgHom_gen_mem_chartRing (hc : 1 ≤ c) (q : M × ℕ) (hq : q ∈ ci.idealGens) :
    weightScaleAlgHom ci c hc (ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))) ∈ (scaleWeight ci c).chartRing := by
  rw [radicalZpow_neg_natCast, _root_.map_mul, _root_.map_pow, weightScaleAlgHom_ι, weightScaleAlgHom_radicalInv, ← pow_mul]
  exact ι_mul_radicalInv_pow_mem_of_generator (scaleWeight ci c) q.1 (c * q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)

theorem weightScaleAlgHom_mem_chartRing (hc : 1 ≤ c) : ∀ m ∈ ci.chartRing, weightScaleAlgHom ci c hc m ∈ (scaleWeight ci c).chartRing := by
  intro m hm
  unfold BlowupChartData.chartRing at hm
  induction hm using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff.mp hy]
      exact weightScaleAlgHom_radical_mem_chartRing ci c hc
    · exact weightScaleAlgHom_gen_mem_chartRing ci c hc q hq
  | algebraMap a =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    rw [_root_.map_add]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [_root_.map_mul]
    exact Subalgebra.mul_mem _ hx hy

def weightScaleRingHom (hc : 1 ≤ c) : ci.chartRing →+* (scaleWeight ci c).chartRing :=
  ((weightScaleAlgHom ci c hc).comp ci.chartRing.val).codRestrict (scaleWeight ci c).chartRing (fun m => weightScaleAlgHom_mem_chartRing ci c hc m m.2)

theorem coe_weightScaleRingHom (hc : 1 ≤ c) (m : ci.chartRing) : ((weightScaleRingHom ci c hc m : (scaleWeight ci c).chartRing) : (scaleWeight ci c).AdjoinRadicalAway) = weightScaleAlgHom ci c hc m :=
  rfl

theorem m1_scaleWeight_eq_adjoin (hc : 1 ≤ c) : (scaleWeight ci c).chartRing =
    Algebra.adjoin M ((weightScaleAlgHom ci c hc) '' (ci.chartRing : Set ci.AdjoinRadicalAway) ∪ {(scaleWeight ci c).radical}) := by
  apply le_antisymm
  · unfold BlowupChartData.chartRing
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨⟨g, n'⟩, hgn, rfl⟩)
    · exact Algebra.subset_adjoin (Set.mem_union_right _ hy)
    · simp only [scaleWeight, List.mem_map] at hgn
      obtain ⟨⟨g0, n⟩, hgn0, he⟩ := hgn
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine Algebra.subset_adjoin (Set.mem_union_left _ ⟨ci.toAdjoinRadicalAway g0 * ci.radicalInv ^ n, ι_mul_radicalInv_pow_mem_of_generator ci g0 n hgn0, ?_⟩)
      show weightScaleAlgHom ci c hc (ci.toAdjoinRadicalAway g0 * ci.radicalInv ^ n) = (scaleWeight ci c).toAdjoinRadicalAway g0 * (scaleWeight ci c).radicalZpow (-((c * n : ℕ) : ℤ))
      rw [radicalZpow_neg_natCast, _root_.map_mul, _root_.map_pow, weightScaleAlgHom_ι, weightScaleAlgHom_radicalInv, ← pow_mul]
  · refine Algebra.adjoin_le ?_
    rintro y (⟨m, hm, rfl⟩ | hy)
    · exact weightScaleAlgHom_mem_chartRing ci c hc m hm
    · rw [Set.mem_singleton_iff.mp hy]
      exact BlowupChartData.radical_mem_chartRing _

theorem chartBasis_scaleWeight_apply (hc : 1 ≤ c) (j : Fin (ci.numContacts + ci.complementRank)) (i : Fin r) :
    (scaleWeight ci c).chartBasis j i = weightScaleAlgHom ci c hc (ci.chartBasis j i) := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · refine (chartBasis_castAdd (scaleWeight ci c) l i).trans ?_
    rw [chartBasis_castAdd ci l i, _root_.map_mul, _root_.map_pow, weightScaleAlgHom_radical, weightScaleAlgHom_ι, ← pow_mul]
    rfl
  · refine (chartBasis_natAdd (scaleWeight ci c) t i).trans ?_
    rw [chartBasis_natAdd ci t i, weightScaleAlgHom_ι]
    rfl

theorem map_mem_chartFields_scaleWeight (hc : 1 ≤ c) : ∀ η ∈ ci.chartFields, (fun i => weightScaleAlgHom ci c hc (η i)) ∈ (scaleWeight ci c).chartFields := by
  intro η hη
  unfold BlowupChartData.chartFields at hη
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have : (fun i => weightScaleAlgHom ci c hc (ci.chartBasis j i)) = (scaleWeight ci c).chartBasis j := by
      funext i; rw [chartBasis_scaleWeight_apply ci c hc]
    rw [this]
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have : (fun i => weightScaleAlgHom ci c hc ((0 : Fin r → ci.AdjoinRadicalAway) i)) = 0 := by funext i; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun i => weightScaleAlgHom ci c hc ((x + y) i)) = (fun i => weightScaleAlgHom ci c hc (x i)) + (fun i => weightScaleAlgHom ci c hc (y i)) := by
      funext i; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : (fun i => weightScaleAlgHom ci c hc ((a • x) i)) = weightScaleRingHom ci c hc a • (fun i => weightScaleAlgHom ci c hc (x i)) := by
      funext i
      simp only [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul, _root_.map_mul, coe_weightScaleRingHom]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem span_map_chartFields_eq_chartFields_scaleWeight (hc : 1 ≤ c) :
    Submodule.span (scaleWeight ci c).chartRing ((fun η i => weightScaleAlgHom ci c hc (η i)) '' (ci.chartFields : Set (Fin r → ci.AdjoinRadicalAway))) = (scaleWeight ci c).chartFields := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨η, hη, rfl⟩
    exact map_mem_chartFields_scaleWeight ci c hc η hη
  · unfold BlowupChartData.chartFields
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨ci.chartBasis j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
    funext i
    exact (chartBasis_scaleWeight_apply ci c hc j i).symm

theorem scaleWeight_w : (scaleWeight ci c).denominator = c * ci.denominator := rfl

theorem weightScaleRingHom_gen_mem_R1 (Δ : DerivationDatum M) (hc : 1 ≤ c) (f : M) (hf : f ∈ Δ.ideal) (m : ci.chartRing)
    (hm : (m : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway f * ci.radicalZpow (-(ci.denominator : ℤ))) : weightScaleRingHom ci c hc m ∈ (scaleWeight ci c).chartIdeal Δ := by
  refine Ideal.subset_span ⟨f, hf, ?_⟩
  rw [coe_weightScaleRingHom, hm, radicalZpow_neg_natCast, _root_.map_mul, _root_.map_pow, weightScaleAlgHom_ι, weightScaleAlgHom_radicalInv, ← pow_mul, radicalZpow_neg_natCast, scaleWeight_w]

theorem weightScaleRingHom_mem_R1 (Δ : DerivationDatum M) (hc : 1 ≤ c) : ∀ m ∈ ci.chartIdeal Δ, weightScaleRingHom ci c hc m ∈ (scaleWeight ci c).chartIdeal Δ := by
  intro m hm
  unfold BlowupChartData.chartIdeal at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, hx⟩ := hx
    exact weightScaleRingHom_gen_mem_R1 ci c Δ hc f hf x hx
  | zero => rw [_root_.map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [RingHom.map_add]; exact Ideal.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, _root_.map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem r1_scaleWeight_eq_span (Δ : DerivationDatum M) (v : List ℚ) (hr : Δ.rank = r) (hc : 1 ≤ c) (h : ci.ChartHypotheses Δ hr v) :
    (scaleWeight ci c).chartIdeal Δ = Ideal.span {m' : (scaleWeight ci c).chartRing | ∃ m ∈ ci.chartIdeal Δ, (m' : (scaleWeight ci c).AdjoinRadicalAway) = weightScaleAlgHom ci c hc m} := by
  obtain ⟨-, hw, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := h
  apply le_antisymm
  · unfold BlowupChartData.chartIdeal
    refine Ideal.span_le.mpr ?_
    rintro m' ⟨f, hf, hm'⟩
    have hJ : f ∈ ci.reesIdeal ((ci.denominator : ℕ) / ci.denominator) := by
      have hw' : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (show ci.denominator ≠ 0 by omega)
      rw [div_self hw']
      exact h13 f hf
    have hmem := ι_mul_radicalInv_pow_mem_of_mem_Jr ci hw ci.denominator f hJ
    refine Ideal.subset_span ⟨⟨_, hmem⟩, Ideal.subset_span ⟨f, hf, by rw [radicalZpow_neg_natCast]⟩, ?_⟩
    rw [hm']
    show (scaleWeight ci c).toAdjoinRadicalAway f * (scaleWeight ci c).radicalZpow (-((c * ci.denominator : ℕ) : ℤ)) = weightScaleAlgHom ci c hc (ci.toAdjoinRadicalAway f * ci.radicalInv ^ ci.denominator)
    rw [radicalZpow_neg_natCast, _root_.map_mul, _root_.map_pow, weightScaleAlgHom_ι, weightScaleAlgHom_radicalInv, ← pow_mul]
  · refine Ideal.span_le.mpr ?_
    rintro m' ⟨m, hm, he⟩
    have : m' = weightScaleRingHom ci c hc m := Subtype.ext (by rw [he, coe_weightScaleRingHom])
    rw [this]
    exact weightScaleRingHom_mem_R1 ci c Δ hc m hm

end Foliation.AllRanks.Resolution.WeightScaling
