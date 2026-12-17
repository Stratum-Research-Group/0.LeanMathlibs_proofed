import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PartialSums

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries
namespace TeichmullerDigits

variable {W : Type*} [CommRing W] {R : Type u} [Zero R]

theorem partialSumsDivisible_sub {π : W} (hπ : ∀ w, π * w = 0 → w = 0) {e : ℝ} (he : 0 < e) {α β : HahnSeries ℝ W}
    (hα : PartialSumsDivisible π e α) (hβ : PartialSumsDivisible π e β) : PartialSumsDivisible π e (α - β) := by
  have := partialSumsDivisible_add hπ he hα (partialSumsDivisible_mul hπ he (-1) hβ)
  rwa [neg_one_mul, ← sub_eq_add_neg] at this

theorem existsUnique_teichmuller_digits_partialSum {π : W} {τ : ZeroHom R W}
    (hC : ∀ c : ℕ → W, ∃ w : W, ∀ M : ℕ, π ^ M ∣ w - ∑ n ∈ Finset.range M, c n * π ^ n)
    (hE : ∀ w : W, ∃! a : ℕ → R, ∀ M : ℕ, π ^ M ∣ w - ∑ n ∈ Finset.range M, τ (a n) * π ^ n)
    (c : ℕ → W) : ∃! a : ℕ → R, ∀ M : ℕ,
      π ^ M ∣ ∑ n ∈ Finset.range M, c n * π ^ n - ∑ n ∈ Finset.range M, τ (a n) * π ^ n := by
  obtain ⟨w, hw⟩ := hC c
  obtain ⟨a, ha, hu⟩ := hE w
  refine ⟨a, fun M => ?_, fun b hb => hu b fun M => ?_⟩
  · have := dvd_sub (ha M) (hw M)
    rwa [sub_sub_sub_cancel_left] at this
  · have := dvd_add (hw M) (hb M)
    rwa [sub_add_sub_cancel] at this

def shift (a : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => a n

theorem digit_sub_zero_and_succ_eq {π : W} {τ : ZeroHom R W} {e : ℝ} {α : HahnSeries ℝ W}
    (key : ∀ h : ℝ, ∃! a : ℕ → R, ∀ M : ℕ,
      π ^ M ∣ partialSum π e α h M - ∑ n ∈ Finset.range M, τ (a n) * π ^ n)
    {D : ℝ → ℕ → R}
    (hD : ∀ h M, π ^ M ∣ partialSum π e α h M - ∑ n ∈ Finset.range M, τ (D h n) * π ^ n)
    {h : ℝ} (hb : IsBaseExponent e α h) : D (h - e) 0 = 0 ∧ ∀ m, D (h - e) (m + 1) = D h m := by
  have hb' : ∀ M, π ^ M ∣ partialSum π e α (h - e) M - ∑ n ∈ Finset.range M, τ (shift (D h) n) * π ^ n := by
    intro M
    cases M with
    | zero => simp
    | succ M =>
      have h1 := partialSum_sub_mul_eq_pow_mul π hb 1 M
      rw [Nat.cast_one, one_mul, pow_one, add_comm 1 M] at h1
      rw [h1, Finset.sum_range_succ']
      simp only [shift, map_zero, zero_mul, add_zero]
      have h2 : ∑ n ∈ Finset.range M, τ (D h n) * π ^ (n + 1) =
          π * ∑ n ∈ Finset.range M, τ (D h n) * π ^ n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [h2, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ (hD h M)
  have := (key (h - e)).unique (hD (h - e)) hb'
  exact ⟨congrFun this 0, fun m => congrFun this (m + 1)⟩

theorem digit_sub_mul_add_eq {π : W} {τ : ZeroHom R W} {e : ℝ} {α : HahnSeries ℝ W}
    (key : ∀ h : ℝ, ∃! a : ℕ → R, ∀ M : ℕ,
      π ^ M ∣ partialSum π e α h M - ∑ n ∈ Finset.range M, τ (a n) * π ^ n)
    {D : ℝ → ℕ → R}
    (hD : ∀ h M, π ^ M ∣ partialSum π e α h M - ∑ n ∈ Finset.range M, τ (D h n) * π ^ n)
    {h : ℝ} (hb : IsBaseExponent e α h) (k m : ℕ) : D (h - k * e) (k + m) = D h m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have := (digit_sub_zero_and_succ_eq key hD (isBaseExponent_sub_nat_mul hb k)).2 (k + m)
    rw [show h - ((k + 1 : ℕ) : ℝ) * e = h - k * e - e by push_cast; ring,
      show k + 1 + m = k + m + 1 by omega, this, ih]

theorem exists_partialSumsDivisible_sub_map {p : ℕ} {π : W} {τ : ZeroHom R W} (hπ : ∀ w, π * w = 0 → w = 0)
    (hC : ∀ c : ℕ → W, ∃ w : W, ∀ M : ℕ, π ^ M ∣ w - ∑ n ∈ Finset.range M, c n * π ^ n)
    (hE : ∀ w : W, ∃! a : ℕ → R, ∀ M : ℕ, π ^ M ∣ w - ∑ n ∈ Finset.range M, τ (a n) * π ^ n)
    (hN : IsWFAddAndFiniteAntidiagonal) {e : ℝ} (he : 0 < e) (α : HahnSeries ℝ W) :
    ∃ x : TeichmullerSeries p e R, PartialSumsDivisible π e (α - x.toH.map τ) ∧
      ∀ g ∈ x.support, ∃ h ∈ α.support, ∃ n : ℕ, g = h + n * e := by
  have key : ∀ h : ℝ, ∃! a : ℕ → R, ∀ M : ℕ,
      π ^ M ∣ partialSum π e α h M - ∑ n ∈ Finset.range M, τ (a n) * π ^ n :=
    fun h => existsUnique_teichmuller_digits_partialSum hC hE (fun n => α.coeff (h + n * e))
  choose D hD using fun h => (key h).exists
  choose K hK using exists_isBaseExponent_sub he α
  obtain ⟨xf, hxf⟩ : ∃ xf : ℝ → R, ∀ g, xf g = D (g - K g * e) (K g) := ⟨_, fun _ => rfl⟩
  have indep : ∀ g (k : ℕ), IsBaseExponent e α (g - k * e) → xf g = D (g - k * e) k := by
    intro g k hk
    have h1 := digit_sub_mul_add_eq key hD (hK g) k (K g)
    have h2 := digit_sub_mul_add_eq key hD hk (K g) k
    rw [show g - (k:ℝ) * e - (K g : ℝ) * e = g - (K g : ℝ) * e - (k:ℝ) * e by ring,
      add_comm (K g) k] at h2
    rw [hxf]
    exact h1.symm.trans h2
  have val : ∀ h (m : ℕ), IsBaseExponent e α h → xf (h + m * e) = D h m := by
    intro h m hb
    have hh : h + (m:ℝ) * e - (m:ℝ) * e = h := by ring
    have := indep (h + m * e) m (by rw [hh]; exact hb)
    rwa [hh] at this
  have below : ∀ h, IsBaseExponent e α h → xf (h - e) = 0 := by
    intro h hb
    have hb1 : IsBaseExponent e α (h - e) := by simpa using isBaseExponent_sub_nat_mul hb 1
    have := val (h - e) 0 hb1
    rw [Nat.cast_zero, zero_mul, add_zero] at this
    rw [this]
    exact (digit_sub_zero_and_succ_eq key hD hb).1
  have supp : ∀ g, xf g ≠ 0 → ∃ j : ℕ, α.coeff (g - j * e) ≠ 0 := by
    intro g hg
    by_contra hcon
    push Not at hcon
    apply hg
    have hb : IsBaseExponent e α (g + e) := by
      intro n hn
      have := hcon (n - 1)
      rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one] at this
      rw [show g + e - (n:ℝ) * e = g - ((n:ℝ) - 1) * e by ring]
      exact this
    have := below (g + e) hb
    rwa [add_sub_cancel_right] at this
  have hT : ((fun n : ℕ => (n:ℝ) * e) '' Set.univ).IsWF :=
    ((Set.IsWF.of_wellFoundedLT (Set.univ : Set ℕ)).isPWO.image_of_monotone
      (fun a b hab => mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) he.le)).isWF
  have hwf : (Function.support xf).IsWF := by
    refine ((hN _ _ α.isWF_support hT).1).mono ?_
    intro g hg
    obtain ⟨j, hj⟩ := supp g hg
    exact Set.mem_add.2 ⟨g - j * e, hj, j * e, ⟨j, trivial, rfl⟩, by ring⟩
  refine ⟨TeichmullerSeries.mk xf hwf, ?_, ?_⟩
  · apply partialSumsDivisible_of_pow_dvd hπ
    intro g
    refine ⟨K g, fun M => ?_⟩
    rw [partialSum_sub]
    have h3 : partialSum π e ((TeichmullerSeries.mk xf hwf : TeichmullerSeries p e R).toH.map τ) (g - K g * e) M =
        ∑ n ∈ Finset.range M, τ (D (g - K g * e) n) * π ^ n := by
      unfold partialSum
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← val _ n (hK g)]
      rfl
    rw [h3]
    exact hD _ M
  · intro g hg
    obtain ⟨j, hj⟩ := supp g hg
    exact ⟨g - j * e, hj, j, by ring⟩

theorem eq_of_partialSumsDivisible_map_sub {p : ℕ} {π : W} {τ : ZeroHom R W}
    (hC : ∀ c : ℕ → W, ∃ w : W, ∀ M : ℕ, π ^ M ∣ w - ∑ n ∈ Finset.range M, c n * π ^ n)
    (hE : ∀ w : W, ∃! a : ℕ → R, ∀ M : ℕ, π ^ M ∣ w - ∑ n ∈ Finset.range M, τ (a n) * π ^ n)
    {e : ℝ} (he : 0 < e) (x y : TeichmullerSeries p e R) (h : PartialSumsDivisible π e (x.toH.map τ - y.toH.map τ)) : x = y := by
  apply TeichmullerSeries.ext
  intro g
  obtain ⟨a, ha⟩ := exists_coeff_eq_zero_of_lt (x.toH.map τ)
  obtain ⟨b, hb⟩ := exists_coeff_eq_zero_of_lt (y.toH.map τ)
  obtain ⟨k, hk⟩ := exists_sub_nat_mul_le he g (min a b)
  have hbase : IsBaseExponent e (x.toH.map τ - y.toH.map τ) (g - k * e) := by
    refine isBaseExponent_of_le he (a := min a b) ?_ hk
    intro v hv
    rw [HahnSeries.coeff_sub, ha v (lt_of_lt_of_le hv (min_le_left _ _)),
      hb v (lt_of_lt_of_le hv (min_le_right _ _)), sub_zero]
  have hM := h _ hbase
  have hu := existsUnique_teichmuller_digits_partialSum hC hE (fun n => (x.toH.map τ).coeff (g - k * e + n * e))
  have h1 : ∀ M : ℕ, π ^ M ∣ ∑ n ∈ Finset.range M, (x.toH.map τ).coeff (g - k * e + n * e) * π ^ n -
      ∑ n ∈ Finset.range M, τ (x.coeff (g - k * e + n * e)) * π ^ n := by
    intro M
    convert dvd_zero _
    exact sub_self _
  have h2 : ∀ M : ℕ, π ^ M ∣ ∑ n ∈ Finset.range M, (x.toH.map τ).coeff (g - k * e + n * e) * π ^ n -
      ∑ n ∈ Finset.range M, τ (y.coeff (g - k * e + n * e)) * π ^ n := by
    intro M
    have := hM M
    rw [partialSum_sub] at this
    exact this
  have h3 := congrFun (hu.unique (y₁ := fun n : ℕ => x.coeff (g - k * e + n * e))
    (y₂ := fun n : ℕ => y.coeff (g - k * e + n * e)) h1 h2) k
  simpa using h3

end TeichmullerDigits

theorem existsUniqueTeichmullerRepresentative_of_pAdicComplete (hP : WittVectorPRegularAndDvdIff.{u}) (hS : WittVectorPAdicSeparatedComplete.{u}) (hX : TeichmullerExpansionExistsUnique.{u}) (hN : IsWFAddAndFiniteAntidiagonal) :
    ExistsUniqueTeichmullerRepresentative.{u} := by
  intro p _ e he R _ _ _ α
  have hπ : ∀ w : WittVector p R, (p : WittVector p R) * w = 0 → w = 0 := fun w => (hP p R w).1
  have hC := (hS p R).2
  have hE : ∀ w : WittVector p R, ∃! a : ℕ → R, ∀ M : ℕ, (p : WittVector p R) ^ M ∣
      w - ∑ n ∈ Finset.range M, (⟨WittVector.teichmuller p, WittVector.teichmuller_zero p⟩ :
        ZeroHom R (WittVector p R)) (a n) * (p : WittVector p R) ^ n := fun w => hX p R w
  obtain ⟨x, hx, hs⟩ := TeichmullerDigits.exists_partialSumsDivisible_sub_map (p := p) hπ hC hE hN he α
  have hu : ∀ y : TeichmullerSeries p e R, MemNullIdeal e (α - teichmullerSeries y) → y = x := fun y hy =>
    TeichmullerDigits.eq_of_partialSumsDivisible_map_sub hC hE he y x (by
      have := TeichmullerDigits.partialSumsDivisible_sub hπ he hx hy
      rwa [sub_sub_sub_cancel_left] at this)
  exact ⟨⟨x, hx, hu⟩, fun y hy => by rw [hu y hy]; exact hs⟩

end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries
