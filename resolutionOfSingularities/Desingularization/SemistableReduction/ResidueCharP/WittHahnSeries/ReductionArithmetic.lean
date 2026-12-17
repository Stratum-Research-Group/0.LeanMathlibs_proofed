import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.CoefficientArithmeticDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {R : Type u} [CommRing R]

theorem coeff_teichmullerSeries (x : TeichmullerSeries p e R) (g : ℝ) : (teichmullerSeries x).coeff g = WittVector.teichmuller p (x.coeff g) := rfl

theorem wittVector_coeff_zero_sub (a b : WittVector p R) : (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
  map_sub WittVector.constantCoeff a b

theorem wittVector_coeff_zero_add (a b : WittVector p R) : (a + b).coeff 0 = a.coeff 0 + b.coeff 0 :=
  map_add WittVector.constantCoeff a b

theorem wittVector_coeff_zero_mul (a b : WittVector p R) : (a * b).coeff 0 = a.coeff 0 * b.coeff 0 :=
  map_mul WittVector.constantCoeff a b

theorem wittVector_coeff_zero_of_p_dvd [CharP R p] {w : WittVector p R} (h : (p : WittVector p R) ∣ w) : w.coeff 0 = 0 := by
  obtain ⟨v, rfl⟩ := h
  have : WittVector.constantCoeff ((p : WittVector p R) * v) = 0 := by
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  exact this

theorem MemNullIdeal.coeff_zero_coeff_eq_zero [CharP R p] {β : WittHahnSeries p R} (hβ : MemNullIdeal e β) (g : ℝ) (h0 : ∀ n : ℕ, 0 < n → β.coeff (g - n * e) = 0) :
    (β.coeff g).coeff 0 = 0 := by
  have h := hβ g h0 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one, Nat.cast_zero, zero_mul,
    add_zero] at h
  exact wittVector_coeff_zero_of_p_dvd h

open Classical in
noncomputable def restrictSupport (x : TeichmullerSeries p e R) (T : Set ℝ) : TeichmullerSeries p e R :=
  mk (fun g => if g ∈ T then x.coeff g else 0) (x.isWF_support.mono fun g hg => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hg
    exact hg.2)

theorem coeff_restrictSupport_of_mem (x : TeichmullerSeries p e R) {T : Set ℝ} {g : ℝ} (h : g ∈ T) : (restrictSupport x T).coeff g = x.coeff g := by
  simp [restrictSupport, h]

theorem coeff_restrictSupport_of_not_mem (x : TeichmullerSeries p e R) {T : Set ℝ} {g : ℝ} (h : g ∉ T) : (restrictSupport x T).coeff g = 0 := by
  simp [restrictSupport, h]

variable [CharP R p] [PerfectRing R p] [RingModel p e R]

theorem memNullIdeal_sub_teichmullerSeries_reduce (α : WittHahnSeries p R) : MemNullIdeal e (α - teichmullerSeries (RingModel.red (e := e) α)) :=
  (RingModel.ker_red _).1 (by rw [map_sub, RingModel.red_teichmullerSeries, sub_self])

theorem add_eq_reduce (x y : TeichmullerSeries p e R) : x + y = RingModel.red (e := e) (teichmullerSeries x + teichmullerSeries y) := by
  rw [map_add, RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]

theorem sub_eq_reduce (x y : TeichmullerSeries p e R) : x - y = RingModel.red (e := e) (teichmullerSeries x - teichmullerSeries y) := by
  rw [map_sub, RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]

theorem mul_eq_reduce (x y : TeichmullerSeries p e R) : x * y = RingModel.red (e := e) (teichmullerSeries x * teichmullerSeries y) := by
  rw [map_mul, RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]

theorem neg_eq_reduce (x : TeichmullerSeries p e R) : -x = RingModel.red (e := e) (-teichmullerSeries x) := by
  rw [map_neg, RingModel.red_teichmullerSeries]

theorem zero_eq_zeroSeries : (0 : TeichmullerSeries p e R) = zeroSeries := by
  have h : teichmullerSeries (zeroSeries : TeichmullerSeries p e R) = 0 := by
    apply HahnSeries.ext
    funext g
    exact WittVector.teichmuller_zero p
  rw [← RingModel.red_teichmullerSeries (zeroSeries : TeichmullerSeries p e R), h, map_zero]

theorem zero_coeff_eq_zero (g : ℝ) : (0 : TeichmullerSeries p e R).coeff g = 0 := by
  rw [zero_eq_zeroSeries]; rfl

theorem coeff_teichmullerSeries_eq_zero {x : TeichmullerSeries p e R} {g : ℝ} (h : x.coeff g = 0) : (teichmullerSeries x).coeff g = 0 := by
  rw [coeff_teichmullerSeries, h, WittVector.teichmuller_zero]

theorem mem_support_of_mem_support_teichmullerSeries {x : TeichmullerSeries p e R} {g : ℝ} (h : g ∈ (teichmullerSeries x).support) : g ∈ x.support :=
  fun h0 => h (coeff_teichmullerSeries_eq_zero h0)

theorem coeff_reduce_of_coeff_sub_nat_mul_eq_zero (he : 0 < e) (α : WittHahnSeries p R) (g : ℝ) (h0 : ∀ n : ℕ, 0 < n → α.coeff (g - n * e) = 0) :
    (∀ n : ℕ, 0 < n → (RingModel.red (e := e) α).coeff (g - n * e) = 0) ∧
      (RingModel.red (e := e) α).coeff g = (α.coeff g).coeff 0 := by
  set x : TeichmullerSeries p e R := RingModel.red (e := e) α with hx
  have key : ∀ g' : ℝ, (∀ n : ℕ, 0 < n → α.coeff (g' - n * e) = 0) →
      (∀ n : ℕ, 0 < n → x.coeff (g' - n * e) = 0) →
      x.coeff g' = (α.coeff g').coeff 0 := by
    intro g' ha hxx
    have h := MemNullIdeal.coeff_zero_coeff_eq_zero (memNullIdeal_sub_teichmullerSeries_reduce (e := e) α) g' (by
      intro n hn
      rw [HahnSeries.coeff_sub, coeff_teichmullerSeries, ← hx, ha n hn, hxx n hn, WittVector.teichmuller_zero, sub_zero])
    rw [HahnSeries.coeff_sub, coeff_teichmullerSeries, ← hx, wittVector_coeff_zero_sub, WittVector.teichmuller_coeff_zero] at h
    exact (sub_eq_zero.1 h).symm
  have sh : ∀ n m : ℕ, g - (n : ℝ) * e - (m : ℝ) * e = g - ((n + m : ℕ) : ℝ) * e := by
    intro n m; push_cast; ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ n : ℕ, k < n → x.coeff (g - n * e) = 0 := by
    refine ⟨⌈(g - x.toH.order) / e⌉₊, fun n hn => ?_⟩
    have h1 : (g - x.toH.order) / e < n := Nat.lt_of_ceil_lt hn
    rw [div_lt_iff₀ he] at h1
    exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
  have P : ∀ j n : ℕ, 0 < n → k < n + j → x.coeff (g - n * e) = 0 := by
    intro j
    induction j with
    | zero => intro n _ hn; exact hk n hn
    | succ j ih =>
      intro n hn hnj
      rw [key (g - n * e) (fun m hm => by rw [sh]; exact h0 _ (by omega))
        (fun m hm => by rw [sh]; exact ih _ (by omega) (by omega)), h0 n hn, WittVector.zero_coeff]
  have first : ∀ n : ℕ, 0 < n → x.coeff (g - n * e) = 0 := fun n hn => P (k + 1) n hn (by omega)
  exact ⟨first, key g h0 first⟩

theorem coeff_reduce_of_coeff_below_eq_zero (he : 0 < e) (α : WittHahnSeries p R) (g : ℝ) (h0 : ∀ h < g, α.coeff h = 0) :
    (∀ h < g, (RingModel.red (e := e) α).coeff h = 0) ∧ (RingModel.red (e := e) α).coeff g = (α.coeff g).coeff 0 := by
  have low : ∀ h ≤ g, ∀ n : ℕ, 0 < n → α.coeff (h - n * e) = 0 := by
    intro h hh n hn
    have : (0 : ℝ) < n * e := mul_pos (by exact_mod_cast hn) he
    exact h0 _ (by linarith)
  refine ⟨fun h hh => ?_, (coeff_reduce_of_coeff_sub_nat_mul_eq_zero he α g (low g le_rfl)).2⟩
  rw [(coeff_reduce_of_coeff_sub_nat_mul_eq_zero he α h (low h hh.le)).2, h0 h hh, WittVector.zero_coeff]

theorem coeff_add_of_disjoint (x z : TeichmullerSeries p e R) (h : ∀ g, x.coeff g = 0 ∨ z.coeff g = 0) (g : ℝ) :
    (x + z).coeff g = x.coeff g + z.coeff g := by
  have hw : (Function.support fun g => x.coeff g + z.coeff g).IsWF :=
    (x.isWF_support.union z.isWF_support).mono (by
      intro g hg
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      have h1 : x.coeff g = 0 := by by_contra h1; exact hc.1 h1
      have h2 : z.coeff g = 0 := by by_contra h2; exact hc.2 h2
      exact hg (by show x.coeff g + z.coeff g = 0; rw [h1, h2, add_zero]))
  have hA : teichmullerSeries x + teichmullerSeries z = teichmullerSeries (mk (p := p) (e := e) _ hw) := by
    apply HahnSeries.ext
    funext g
    show WittVector.teichmuller p (x.coeff g) + WittVector.teichmuller p (z.coeff g)
      = WittVector.teichmuller p (x.coeff g + z.coeff g)
    rcases h g with h | h <;> rw [h] <;> simp [WittVector.teichmuller_zero]
  rw [add_eq_reduce, hA, RingModel.red_teichmullerSeries, coeff_mk]

theorem restrictSupport_add_compl (x : TeichmullerSeries p e R) (T : Set ℝ) : restrictSupport x T + restrictSupport x Tᶜ = x := by
  apply ext
  intro g
  by_cases hg : g ∈ T
  · rw [coeff_add_of_disjoint _ _ (fun g => by
      by_cases hg : g ∈ T
      · exact Or.inr (coeff_restrictSupport_of_not_mem x (by simpa using hg))
      · exact Or.inl (coeff_restrictSupport_of_not_mem x hg)), coeff_restrictSupport_of_mem x hg,
      coeff_restrictSupport_of_not_mem x (by simpa using hg), add_zero]
  · rw [coeff_add_of_disjoint _ _ (fun g => by
      by_cases hg : g ∈ T
      · exact Or.inr (coeff_restrictSupport_of_not_mem x (by simpa using hg))
      · exact Or.inl (coeff_restrictSupport_of_not_mem x hg)), coeff_restrictSupport_of_not_mem x hg,
      coeff_restrictSupport_of_mem x (by simpa using hg), zero_add]

end

theorem supportReduceSubset : SupportReduceSubset.{u} := by
  intro p _ e he R _ _ _ _ α g hg
  by_contra hc
  simp only [not_exists, not_and] at hc
  have h0 : ∀ n : ℕ, α.coeff (g - n * e) = 0 := by
    intro n
    by_contra hn
    exact hc (g - n * e) hn n (by ring)
  apply hg
  show (RingModel.red (e := e) α).coeff g = 0
  have h00 := h0 0
  simp only [Nat.cast_zero, zero_mul, sub_zero] at h00
  rw [(coeff_reduce_of_coeff_sub_nat_mul_eq_zero he α g (fun n _ => h0 n)).2, h00, WittVector.zero_coeff]

theorem coeffAddOfCoeffZeroBelow : CoeffAddOfCoeffZeroBelow.{u} := by
  intro p _ e he R _ _ _ _ x y g hx hy
  have h := coeff_reduce_of_coeff_below_eq_zero he (teichmullerSeries x + teichmullerSeries y) g (fun h hh => by
    rw [HahnSeries.coeff_add, coeff_teichmullerSeries, coeff_teichmullerSeries, hx h hh, hy h hh, WittVector.teichmuller_zero, add_zero])
  rw [← add_eq_reduce, HahnSeries.coeff_add, coeff_teichmullerSeries, coeff_teichmullerSeries, wittVector_coeff_zero_add, WittVector.teichmuller_coeff_zero,
    WittVector.teichmuller_coeff_zero] at h
  exact h

theorem coeffSubOfCoeffEqBelow : CoeffSubOfCoeffEqBelow.{u} := by
  intro p _ e he R _ _ _ _ x y g hxy
  have ht : restrictSupport x (Set.Iio g) = restrictSupport y (Set.Iio g) := ext fun h => by
    by_cases hh : h ∈ Set.Iio g
    · rw [coeff_restrictSupport_of_mem x hh, coeff_restrictSupport_of_mem y hh, hxy h hh]
    · rw [coeff_restrictSupport_of_not_mem x hh, coeff_restrictSupport_of_not_mem y hh]
  have hd : x - y = restrictSupport x (Set.Iio g)ᶜ - restrictSupport y (Set.Iio g)ᶜ := by
    calc x - y = (restrictSupport x (Set.Iio g) + restrictSupport x (Set.Iio g)ᶜ) -
          (restrictSupport y (Set.Iio g) + restrictSupport y (Set.Iio g)ᶜ) := by
          rw [restrictSupport_add_compl, restrictSupport_add_compl]
      _ = _ := by rw [ht, add_sub_add_left_eq_sub]
  have hlow : ∀ (z : TeichmullerSeries p e R), ∀ h < g, (restrictSupport z (Set.Iio g)ᶜ).coeff h = 0 := fun z h hh =>
    coeff_restrictSupport_of_not_mem z (by simpa using hh)
  have hat : ∀ (z : TeichmullerSeries p e R), (restrictSupport z (Set.Iio g)ᶜ).coeff g = z.coeff g := fun z =>
    coeff_restrictSupport_of_mem z (by simp)
  have h := coeff_reduce_of_coeff_below_eq_zero he (teichmullerSeries (restrictSupport x (Set.Iio g)ᶜ) - teichmullerSeries (restrictSupport y (Set.Iio g)ᶜ)) g (fun h hh => by
    rw [HahnSeries.coeff_sub, coeff_teichmullerSeries, coeff_teichmullerSeries, hlow x h hh, hlow y h hh, WittVector.teichmuller_zero,
      sub_zero])
  rw [← sub_eq_reduce, ← hd, HahnSeries.coeff_sub, coeff_teichmullerSeries, coeff_teichmullerSeries, wittVector_coeff_zero_sub, WittVector.teichmuller_coeff_zero,
    WittVector.teichmuller_coeff_zero, hat, hat] at h
  exact h

theorem coeffAddOfRightCoeffZeroBelow : CoeffAddOfRightCoeffZeroBelow.{u} := by
  intro p _ e he R _ _ _ _ x y g hy
  have hlow : ∀ h < g, (restrictSupport x (Set.Iio g)ᶜ).coeff h = 0 := fun h hh =>
    coeff_restrictSupport_of_not_mem x (by simpa using hh)
  have hat : (restrictSupport x (Set.Iio g)ᶜ).coeff g = x.coeff g := coeff_restrictSupport_of_mem x (by simp)
  have hz := coeffAddOfCoeffZeroBelow p e he R (restrictSupport x (Set.Iio g)ᶜ) y g hlow hy
  have hs : x + y = restrictSupport x (Set.Iio g) + (restrictSupport x (Set.Iio g)ᶜ + y) := by
    rw [← add_assoc, restrictSupport_add_compl]
  have hdis : ∀ h, (restrictSupport x (Set.Iio g)).coeff h = 0 ∨ (restrictSupport x (Set.Iio g)ᶜ + y).coeff h = 0 := by
    intro h
    by_cases hh : h < g
    · exact Or.inr (hz.1 h hh)
    · exact Or.inl (coeff_restrictSupport_of_not_mem x hh)
  refine ⟨fun h hh => ?_, ?_⟩
  · rw [hs, coeff_add_of_disjoint _ _ hdis, hz.1 h hh, add_zero, coeff_restrictSupport_of_mem x (T := Set.Iio g) hh]
  · rw [hs, coeff_add_of_disjoint _ _ hdis, hz.2, hat, coeff_restrictSupport_of_not_mem x (by simp), zero_add]

theorem coeffEqBelowOfCoeffSubZeroBelow : CoeffEqBelowOfCoeffSubZeroBelow.{u} := by
  intro p _ e he R _ _ _ _ x y g hxy h hh
  have := (coeffAddOfRightCoeffZeroBelow p e he R y (x - y) g hxy).1 h hh
  rw [add_sub_cancel] at this
  exact this

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
