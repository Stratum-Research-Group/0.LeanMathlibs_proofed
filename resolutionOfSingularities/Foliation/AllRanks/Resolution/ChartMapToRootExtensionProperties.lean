import Foliation.AllRanks.Resolution.ChartMapToRootExtension

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace Foliation.AllRanks.Resolution.RootExtension

open Polynomial Resolution BlowupChartGenerators

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (F' : M) (u : ci.chartRing)

section
variable (h : 1 ≤ ci.denominator * ci.exponent) (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ)))
  (tinv : ci.UnitRootAlgebra u) (ht : ci.unitRoot u * tinv = 1)

include ht in
theorem chartRingToRootB_generator (g : M) (n : ℕ) (hg : ci.toAdjoinRadicalAway g * ci.radicalInv ^ n ∈ ci.chartRing)
    (hg' : (chartInputOfF ci F').toAdjoinRadicalAway g * (chartInputOfF ci F').radicalInv ^ n ∈ (chartInputOfF ci F').chartRing) :
    chartRingToRootB ci F' u h hu ⟨_, hg'⟩ = ci.unitRootAlgebraMap u ⟨_, hg⟩ * tinv ^ n := by
  apply toLocalizedRootB_injective ci u h
  rw [toLocalizedRootB_chartRingToRootB]
  exact chartLocalizationHom_generator ci F' u h hu g n hg tinv ht

include ht in
theorem closure_range_unitRootAlgebraMap_eq :
    Subring.closure (Set.range (ci.unitRootAlgebraMap u) ∪ {ci.unitRoot u, tinv}) =
      Subring.closure (Set.range (chartRingToRootB ci F' u h hu) ∪ {ci.unitRoot u, tinv}) := by
  have htC : ∀ S : Set (ci.UnitRootAlgebra u), ci.unitRoot u ∈ Subring.closure (S ∪ {ci.unitRoot u, tinv}) :=
    fun S => Subring.subset_closure (Or.inr (Or.inl rfl))
  have hiC : ∀ S : Set (ci.UnitRootAlgebra u), tinv ∈ Subring.closure (S ∪ {ci.unitRoot u, tinv}) :=
    fun S => Subring.subset_closure (Or.inr (Or.inr rfl))
  have hRC : ∀ S : Set (ci.UnitRootAlgebra u), ∀ x ∈ S, x ∈ Subring.closure (S ∪ {ci.unitRoot u, tinv}) :=
    fun S x hx => Subring.subset_closure (Or.inl hx)
  apply le_antisymm
  · refine Subring.closure_le.mpr ?_
    rintro _ (⟨⟨m, hm⟩, rfl⟩ | hx)
    · show ci.unitRootAlgebraMap u ⟨m, hm⟩ ∈ _
      have hm' := hm
      unfold BlowupChartData.chartRing at hm'
      induction hm' using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with hy | ⟨q, hq, rfl⟩
        · have e : (⟨y, hm⟩ : ci.chartRing) = ci.radicalInChart := Subtype.ext (Set.mem_singleton_iff.mp hy)
          rw [e]
          have : ci.unitRootAlgebraMap u ci.radicalInChart = chartRingToRootB ci F' u h hu (chartInputOfF ci F').radicalInChart * tinv := by
            rw [chartRingToRootB_radicalInChart, mul_assoc, ht, mul_one]
          rw [this]
          exact Subring.mul_mem _ (hRC _ _ ⟨_, rfl⟩) (hiC _)
        · have hg : ci.toAdjoinRadicalAway q.1 * ci.radicalInv ^ q.2 ∈ ci.chartRing := ι_mul_radicalInv_pow_mem_of_generator ci q.1 q.2 hq
          have hg' : (chartInputOfF ci F').toAdjoinRadicalAway q.1 * (chartInputOfF ci F').radicalInv ^ q.2 ∈ (chartInputOfF ci F').chartRing :=
            ι_mul_radicalInv_pow_mem_of_generator (chartInputOfF ci F') q.1 q.2 hq
          have e : (⟨_, hm⟩ : ci.chartRing) = ⟨_, hg⟩ := Subtype.ext
            (show ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)) = ci.toAdjoinRadicalAway q.1 * ci.radicalInv ^ q.2 by rw [radicalZpow_neg_natCast])
          rw [e]
          have : ci.unitRootAlgebraMap u ⟨_, hg⟩ = chartRingToRootB ci F' u h hu ⟨_, hg'⟩ * ci.unitRoot u ^ q.2 := by
            rw [chartRingToRootB_generator ci F' u h hu tinv ht q.1 q.2 hg hg', mul_assoc, ← mul_pow, mul_comm tinv,
              ht, one_pow, mul_one]
          rw [this]
          exact Subring.mul_mem _ (hRC _ _ ⟨_, rfl⟩) (Subring.pow_mem _ (htC _) _)
      | algebraMap a =>
        have e : (⟨_, hm⟩ : ci.chartRing) = algebraMap M ci.chartRing a := rfl
        rw [e, unitRootAlgebraMap_algebraMap_eq_chartRingToRootB ci F' u h hu]
        exact hRC _ _ ⟨_, rfl⟩
      | add x y hx hy ihx ihy =>
        have e : (⟨x + y, hm⟩ : ci.chartRing) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [e, _root_.map_add]
        exact Subring.add_mem _ (ihx hx) (ihy hy)
      | mul x y hx hy ihx ihy =>
        have e : (⟨x * y, hm⟩ : ci.chartRing) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [e, _root_.map_mul]
        exact Subring.mul_mem _ (ihx hx) (ihy hy)
    · rcases hx with rfl | rfl
      · exact htC _
      · exact hiC _
  · refine Subring.closure_le.mpr ?_
    rintro _ (⟨⟨m, hm⟩, rfl⟩ | hx)
    · show chartRingToRootB ci F' u h hu ⟨m, hm⟩ ∈ _
      have hm' := hm
      unfold BlowupChartData.chartRing at hm'
      induction hm' using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with hy | ⟨q, hq, rfl⟩
        · have e : (⟨y, hm⟩ : (chartInputOfF ci F').chartRing) = (chartInputOfF ci F').radicalInChart :=
            Subtype.ext (Set.mem_singleton_iff.mp hy)
          rw [e, chartRingToRootB_radicalInChart]
          exact Subring.mul_mem _ (hRC _ _ ⟨_, rfl⟩) (htC _)
        · have hg : ci.toAdjoinRadicalAway q.1 * ci.radicalInv ^ q.2 ∈ ci.chartRing := ι_mul_radicalInv_pow_mem_of_generator ci q.1 q.2 hq
          have hg' : (chartInputOfF ci F').toAdjoinRadicalAway q.1 * (chartInputOfF ci F').radicalInv ^ q.2 ∈ (chartInputOfF ci F').chartRing :=
            ι_mul_radicalInv_pow_mem_of_generator (chartInputOfF ci F') q.1 q.2 hq
          have e : (⟨_, hm⟩ : (chartInputOfF ci F').chartRing) = ⟨_, hg'⟩ := Subtype.ext
            (show (chartInputOfF ci F').toAdjoinRadicalAway q.1 * (chartInputOfF ci F').radicalZpow (-(q.2 : ℤ)) = (chartInputOfF ci F').toAdjoinRadicalAway q.1 * (chartInputOfF ci F').radicalInv ^ q.2 by
              rw [radicalZpow_neg_natCast])
          rw [e, chartRingToRootB_generator ci F' u h hu tinv ht q.1 q.2 hg hg']
          exact Subring.mul_mem _ (hRC _ _ ⟨_, rfl⟩) (Subring.pow_mem _ (hiC _) _)
      | algebraMap a =>
        have e : (⟨_, hm⟩ : (chartInputOfF ci F').chartRing) = algebraMap M (chartInputOfF ci F').chartRing a := rfl
        rw [e, ← unitRootAlgebraMap_algebraMap_eq_chartRingToRootB ci F' u h hu]
        exact hRC _ _ ⟨_, rfl⟩
      | add x y hx hy ihx ihy =>
        have e : (⟨x + y, hm⟩ : (chartInputOfF ci F').chartRing) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [e, _root_.map_add]
        exact Subring.add_mem _ (ihx hx) (ihy hy)
      | mul x y hx hy ihx ihy =>
        have e : (⟨x * y, hm⟩ : (chartInputOfF ci F').chartRing) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [e, _root_.map_mul]
        exact Subring.mul_mem _ (ihx hx) (ihy hy)
    · rcases hx with rfl | rfl
      · exact htC _
      · exact hiC _

end

theorem exists_chartRingToRootB (Δ : DerivationDatum M) (hr : Δ.rank = r) (v : List ℚ) (hH : ci.ChartHypotheses Δ hr v)
    (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ)))
    (q1 : Ideal ci.chartRing) (hq : q1.IsPrime) (huq : u ∉ q1) :
    ∃ (φ : (chartInputOfF ci F').chartRing →+* ci.UnitRootAlgebra u) (tinv : ci.UnitRootAlgebra u),
      (∃ Q : Ideal (ci.UnitRootAlgebra u), Q.IsPrime ∧ Q.comap (ci.unitRootAlgebraMap u) = q1) ∧
      ci.unitRoot u * tinv = 1 ∧ ci.unitRoot u ^ (ci.denominator * ci.exponent) = (ci.unitRootAlgebraMap u) u ∧
      (∀ f, (ci.unitRootAlgebraMap u) (algebraMap M ci.chartRing f) = φ (algebraMap M (chartInputOfF ci F').chartRing f)) ∧
      φ (chartInputOfF ci F').radicalInChart = (ci.unitRootAlgebraMap u) ci.radicalInChart * ci.unitRoot u ∧
      Subring.closure (Set.range (ci.unitRootAlgebraMap u) ∪ {ci.unitRoot u, tinv}) =
        Subring.closure (Set.range φ ∪ {ci.unitRoot u, tinv}) := by
  obtain ⟨-, hw, hN, -⟩ := hH
  have h : 1 ≤ ci.denominator * ci.exponent := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨tinv, ht⟩ := exists_unitRoot_mul_eq_one ci u h
  exact ⟨chartRingToRootB ci F' u h hu, tinv, exists_isPrime_comap_unitRootAlgebraMap_eq ci u h q1 hq huq, ht, unitRoot_pow ci u,
    unitRootAlgebraMap_algebraMap_eq_chartRingToRootB ci F' u h hu, chartRingToRootB_radicalInChart ci F' u h hu, closure_range_unitRootAlgebraMap_eq ci F' u h hu tinv ht⟩

end Foliation.AllRanks.Resolution.RootExtension
