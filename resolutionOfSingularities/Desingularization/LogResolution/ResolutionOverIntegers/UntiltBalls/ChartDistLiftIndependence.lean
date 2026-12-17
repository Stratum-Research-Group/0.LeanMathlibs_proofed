import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_eq_of_span_eq (V : PerfectCompleteValuation p O) {ξ ξ₂ : WittVector p O}
    (h : Ideal.span {ξ} = Ideal.span {ξ₂}) :
    untiltNorm V ξ = untiltNorm V ξ₂ := by
  funext x
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq, Set.insert_eq, Ideal.span_union, h]

theorem untiltNorm_sub_le_max (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := by
  obtain ⟨_, hmul, hadd, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  have hneg : untiltNorm V ξ (-y) = untiltNorm V ξ y := by
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  rw [sub_eq_add_neg, ← hneg]
  exact hadd _ _

theorem span_singleton_eq_of_sub_mem_span (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (h12 : UntiltNormSymmUltrametric V)
    {ξ ξ₂ : WittVector p O}
    (hξ : IsDistinguished V ξ) (hξ₂ : IsDistinguished V ξ₂) (h : ξ₂ - ξ ∈ Ideal.span {ξ}) :
    Ideal.span {ξ} = Ideal.span {ξ₂} := by
  have h2 : ξ₂ ∈ Ideal.span {ξ} := by
    have := Ideal.add_mem _ h (Ideal.mem_span_singleton_self ξ)
    simpa using this
  have h0 : untiltNorm V ξ ξ₂ = 0 := ((hN ξ hξ).2.2.2.2.1 ξ₂).2 h2
  have h1 : untiltNorm V ξ₂ ξ = 0 := by
    rw [(h12 ξ ξ₂ hξ hξ₂).1]
    exact h0
  have h3 : ξ ∈ Ideal.span {ξ₂} := ((hN ξ₂ hξ₂).2.2.2.2.1 ξ).1 h1
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact h3
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact h2

theorem sup_div_eq_of_le_max {n : ℕ} (a a' b δ : Fin n → ℝ≥0) (r : ℝ≥0) (hr : r < 1)
    (hb : ∀ i, 0 < b i)
    (hδ : ∀ i, δ i ≤ r * (Finset.univ.sup fun i => a i / b i) * b i)
    (h1 : ∀ i, a' i ≤ max (a i) (δ i)) (h2 : ∀ i, a i ≤ max (a' i) (δ i)) :
    (Finset.univ.sup fun i => a' i / b i) = Finset.univ.sup fun i => a i / b i := by
  set d := Finset.univ.sup fun i => a i / b i with hd
  set d₂ := Finset.univ.sup fun i => a' i / b i with hd₂
  have hrd : r * d ≤ d := mul_le_of_le_one_left zero_le hr.le
  have ha : ∀ i, a i ≤ d * b i := fun i => by
    have : a i / b i ≤ d := Finset.le_sup (f := fun i => a i / b i) (Finset.mem_univ i)
    rwa [div_le_iff₀ (hb i)] at this
  have ha' : ∀ i, a' i ≤ d₂ * b i := fun i => by
    have : a' i / b i ≤ d₂ := Finset.le_sup (f := fun i => a' i / b i) (Finset.mem_univ i)
    rwa [div_le_iff₀ (hb i)] at this
  have hle : d₂ ≤ d := Finset.sup_le fun i _ => by
    rw [div_le_iff₀ (hb i)]
    exact (h1 i).trans (max_le (ha i) ((hδ i).trans (mul_le_mul_of_nonneg_right hrd zero_le)))
  have hge : d ≤ max d₂ (r * d) := Finset.sup_le fun i _ => by
    rw [div_le_iff₀ (hb i), max_mul_of_nonneg _ _ zero_le]
    exact (h2 i).trans (max_le_max (ha' i) (hδ i))
  refine le_antisymm hle ?_
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ d from zero_le) with h0 | hpos
  · rw [← h0]
    exact zero_le
  · have hlt : r * d < d := mul_lt_of_lt_one_left hpos hr
    rcases le_max_iff.1 hge with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm
