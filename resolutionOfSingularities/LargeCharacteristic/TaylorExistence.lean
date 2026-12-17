import LargeCharacteristic.Taylor
import LargeCharacteristic.PBasisExistence
import LargeCharacteristic.TaylorConstruction

namespace LargeCharacteristic

variable {p : ℕ} {R : Type*} [CommRing R] {ι τ : Type*}

theorem IsTaylorMap.ext [Fact p.Prime] [CharP R p] {b : ι → R} (hb : IsPGenerating p b)
    {s : Set ι} {u : s → τ} {T T' : R →+* MvPowerSeries τ R} (hT : IsTaylorMap b s u T)
    (hT' : IsTaylorMap b s u T') : T = T' := by
  have hb' : ∀ i, T' (b i) = T (b i) := by
    intro i
    by_cases hi : i ∈ s
    · rw [hT.apply_of_mem i hi, hT'.apply_of_mem i hi]
    · rw [hT.apply_of_not_mem i hi, hT'.apply_of_not_mem i hi]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hC : Function.Injective (MvPowerSeries.C : R →+* MvPowerSeries τ R) := fun x y h => by
    simpa using congrArg MvPowerSeries.constantCoeff h
  have : CharP (MvPowerSeries τ R) p := charP_of_injective_ringHom hC p
  have key : ∀ n : ℕ, ∀ x, (n : ℕ∞) ≤ (T x - T' x).order := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [zero_add, Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
        rw [map_sub, hT.constantCoeff_apply, hT'.constantCoeff_apply, sub_self]
      · obtain ⟨a, -, rfl⟩ := hb x
        have hdiff : T (PBasis.combination p b a) - T' (PBasis.combination p b a) =
            a.sum fun μ c => (T c - T' c) ^ p * μ.prod fun i m => T (b i) ^ m := by
          rw [hT.apply_combination, hT'.apply_combination]
          simp only [hb']
          rw [← Finsupp.sum_sub]
          apply Finsupp.sum_congr
          intro μ _
          rw [sub_pow_char, sub_mul]
        rw [hdiff]
        apply MvPowerSeries.le_order
        intro d hd
        rw [Finsupp.sum, map_sum]
        apply Finset.sum_eq_zero
        intro μ _
        apply MvPowerSeries.coeff_of_lt_order
        refine lt_of_lt_of_le hd ?_
        refine le_trans ?_ MvPowerSeries.le_order_mul
        refine le_trans ?_ le_self_add
        refine le_trans ?_ (MvPowerSeries.le_order_pow _)
        have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ((p * n : ℕ) : ℕ∞) := by
          exact_mod_cast (by nlinarith : n + 1 ≤ p * n)
        refine le_trans h1 ?_
        rw [Nat.cast_mul, ← nsmul_eq_mul]
        gcongr
        exact ih _
  ext1 x
  rw [← sub_eq_zero, ← MvPowerSeries.order_eq_top_iff, ENat.eq_top_iff_forall_ge]
  exact fun m => key m x

theorem exists_isTaylorMap [Fact p.Prime] [CharP R p] {b : ι → R} (hb : IsPBasis p b)
    (s : Set ι) (u : s → τ) : ∃ T, IsTaylorMap b s u T :=
  TaylorConstruction.exists_isTaylorMap hb s u

theorem exists_isPBasis (k : Type*) [Field k] [Fact p.Prime] [CharP k p] :
    ∃ B : Set k, IsPBasis p (Subtype.val : B → k) :=
  PBasis.exists_isPBasis k

theorem taylorMap_isTaylorMap_of_isPBasis [Fact p.Prime] [CharP R p] {b : ι → R}
    (hb : IsPBasis p b) (s : Set ι) : IsTaylorMap b s id (taylorMap b s) :=
  taylorMap_isTaylorMap (exists_isTaylorMap hb s id)

theorem IsTaylorMap.eq_taylorMap [Fact p.Prime] [CharP R p] {b : ι → R} (hb : IsPBasis p b)
    {s : Set ι} {T : R →+* MvPowerSeries s R} (hT : IsTaylorMap b s id T) :
    T = taylorMap b s :=
  hT.ext hb.isPGenerating (taylorMap_isTaylorMap_of_isPBasis hb s)

end LargeCharacteristic
