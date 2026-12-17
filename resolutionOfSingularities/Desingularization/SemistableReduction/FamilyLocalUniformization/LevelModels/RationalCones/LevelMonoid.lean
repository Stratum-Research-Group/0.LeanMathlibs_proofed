import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelFormCondition
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.family_valuation_eq_uniformizer_pow_of_pow_lt (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : ∀ N : ℕ, ∀ x ∈ L.E, x ≠ 0 → g.vE x ≤ 1 → g.vE L.ϖ ^ N < g.vE x →
    ∃ n : ℕ, g.vE x = g.vE L.ϖ ^ n := by
  intro N
  induction N with
  | zero => intro x _ _ h1 h2; simp at h2; exact absurd h1 (not_le.mpr h2)
  | succ N ih =>
    intro x hx hx0 h1 h2
    rcases h1.lt_or_eq with hlt | heq
    · obtain ⟨y, hy, hy1, rfl⟩ := L.unif x hx hlt
      have hy0 : y ≠ 0 := by rintro rfl; simp at hx0
      have hϖ : 0 < g.vE L.ϖ := by
        rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact L.ne
      have h3 : g.vE L.ϖ ^ N < g.vE y := by
        rw [map_mul, pow_succ'] at h2
        exact lt_of_mul_lt_mul_left h2 hϖ.le
      obtain ⟨n, hn⟩ := ih y hy hy0 hy1 h3
      exact ⟨n + 1, by rw [map_mul, hn, pow_succ']⟩
    · exact ⟨0, by simp [heq]⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.family_valuation_eq_uniformizer_pow_of_le_one (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {x : g.Eb} (hx : x ∈ L.E) (hx0 : x ≠ 0) (h1 : g.vE x ≤ 1) :
    ∃ n : ℕ, g.vE x = g.vE L.ϖ ^ n := by
  have hpos : 0 < g.vE x := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact hx0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos L.lt
  exact L.family_valuation_eq_uniformizer_pow_of_pow_lt N x hx hx0 h1 hN

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.family_valuation_eq_uniformizer_zpow (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {x : g.Eb} (hx : x ∈ L.E) (hx0 : x ≠ 0) :
    ∃ n : ℤ, g.vE x = g.vE L.ϖ ^ n := by
  by_cases h1 : g.vE x ≤ 1
  · obtain ⟨n, hn⟩ := L.family_valuation_eq_uniformizer_pow_of_le_one hx hx0 h1
    exact ⟨n, by rw [hn, zpow_natCast]⟩
  · have hi : x⁻¹ ∈ L.E := inv_mem hx
    have hi0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have hi1 : g.vE x⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h1))
    obtain ⟨n, hn⟩ := L.family_valuation_eq_uniformizer_pow_of_le_one hi hi0 hi1
    refine ⟨-(n : ℤ), ?_⟩
    rw [map_inv₀] at hn
    rw [zpow_neg, zpow_natCast, ← hn, inv_inv]

def levelForm {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (a : Fin (r + 1) → ℤ) : ℤ :=
  a (Fin.last r) + ∑ i : Fin r, a (Fin.castSucc i) * τ s i

theorem levelForm_add {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (a b : Fin (r + 1) → ℤ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (a + b) = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a + Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s b := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem levelForm_nsmul {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (n : ℕ) (a : Fin (r + 1) → ℤ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (n • a) = n * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, Pi.smul_apply, nsmul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

theorem levelForm_neg {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (a : Fin (r + 1) → ℤ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (-a) = - Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring

theorem levelForm_single_last {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (N : ℤ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (Pi.single (Fin.last r) N) = N := by
  simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, Fin.castSucc_ne_last]

def levelMonoid {r m : ℕ} (τ : Fin m → Fin r → ℤ) : AddSubmonoid (Fin (r + 1) → ℤ) where
  carrier := {a | ∀ s, 0 ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a}
  zero_mem' := by intro s; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm]
  add_mem' := by
    intro a b ha hb s
    have h1 := ha s; have h2 := hb s
    simp only [Set.mem_ofPred_eq] at *
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_add]; omega

theorem mem_levelMonoid_iff {r m : ℕ} {τ : Fin m → Fin r → ℤ} {a : Fin (r + 1) → ℤ} :
    a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ ↔ ∀ s, 0 ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a := Iff.rfl

theorem mem_levelMonoid_of_nsmul_mem {r m : ℕ} (τ : Fin m → Fin r → ℤ) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ → a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ := by
  intro a n hn h s
  have := h s
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_nsmul] at this
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  exact (mul_nonneg_iff_of_pos_left hn').mp this

theorem closure_levelMonoid_eq_top {r m : ℕ} (τ : Fin m → Fin r → ℤ) :
    AddSubgroup.closure (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ : Set (Fin (r + 1) → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro b _
  set N : ℤ := ∑ s, |levelForm τ s b| with hN
  have hN0 : ∀ s, |levelForm τ s b| ≤ N := fun s =>
    Finset.single_le_sum (f := fun s => |levelForm τ s b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have hd : Pi.single (Fin.last r) N ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ := by
    intro s; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_single_last]; exact (abs_nonneg _).trans (hN0 s)
  have hc : b + Pi.single (Fin.last r) N ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ := by
    intro s; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_add, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_single_last]; linarith [neg_abs_le (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s b), hN0 s]
  have := AddSubgroup.sub_mem _ (AddSubgroup.subset_closure hc) (AddSubgroup.subset_closure hd)
  simpa using this

theorem prod_zpow_eq_zpow_sum {ι : Type*} (x : ℝ≥0) (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hx]

theorem valuation_uniformizer_zpow_mul_prod_eq_levelForm {r m : ℕ} (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (t : Fin m → Fin r → g.Ebˣ) (τ : Fin m → Fin r → ℤ)
    (hτ : ∀ s i, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin (r + 1) → ℤ) (s : Fin m) :
    g.vE (L.ϖ ^ a (Fin.last r) * ((∏ i, t s i ^ a (Fin.castSucc i) : g.Ebˣ) : g.Eb)) =
      g.vE L.ϖ ^ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a := by
  have hϖ0 : g.vE L.ϖ ≠ 0 := by rw [Ne, map_eq_zero]; exact L.ne
  rw [map_mul, map_zpow₀, Units.coe_prod, map_prod]
  simp_rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hτ, ← zpow_mul]
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_zpow_eq_zpow_sum _ hϖ0, ← zpow_add₀ hϖ0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem mem_polytopeMonoid_iff_mem_levelMonoid {r m : ℕ} (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (t : Fin m → Fin r → g.Ebˣ) (τ : Fin m → Fin r → ℤ)
    (hτ : ∀ s i, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin (r + 1) → ℤ) :
    ((L.ϖ ^ a (Fin.last r), fun i => a (Fin.castSucc i)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) ↔ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ := by
  have hpos : 0 < g.vE L.ϖ := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact L.ne
  simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid, Set.mem_ofPred_eq, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_iff]
  refine forall_congr' fun s => ?_
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_uniformizer_zpow_mul_prod_eq_levelForm L t τ hτ a s]
  exact zpow_le_one_iff_right_of_lt_one₀ hpos L.lt

theorem exists_valuation_eq_uniformizer_zpow {r m : ℕ} (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (t : Fin m → Fin r → g.Ebˣ) (ht : ∀ s i, (t s i : g.Eb) ∈ L.E) :
    ∃ τ : Fin m → Fin r → ℤ, ∀ s i, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ τ s i := by
  have h : ∀ s i, ∃ n : ℤ, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ n :=
    fun s i => L.family_valuation_eq_uniformizer_zpow (ht s i) (t s i).ne_zero
  choose τ hτ using h
  exact ⟨τ, hτ⟩

theorem eq_zero_of_mem_levelMonoid_of_neg_mem {r m : ℕ} (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (t : Fin m → Fin r → g.Ebˣ) (τ : Fin m → Fin r → ℤ)
    (hτ : ∀ s i, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ τ s i)
    (hsh : ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t → q.2 = 0)
    (s0 : Fin m) (a : Fin (r + 1) → ℤ) (ha : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) (hna : -a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) : a = 0 := by
  have h1 := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_polytopeMonoid_iff_mem_levelMonoid L t τ hτ a).mpr ha
  have h2 := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_polytopeMonoid_iff_mem_levelMonoid L t τ hτ (-a)).mpr hna
  have e : ((L.ϖ ^ a (Fin.last r))⁻¹, -(fun i => a (Fin.castSucc i))) =
      (L.ϖ ^ (-a) (Fin.last r), fun i : Fin r => (-a) (Fin.castSucc i)) := by
    simp only [Pi.neg_apply, zpow_neg]; rfl
  have hq := hsh _ h1 (zpow_ne_zero _ L.ne) (by rw [e]; exact h2)
  have hc : ∀ i : Fin r, a (Fin.castSucc i) = 0 := fun i => congrFun hq i
  have l1 := ha s0
  have l2 := hna s0
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_neg] at l2
  have hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s0 a = a (Fin.last r) := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, hc]
  have hl : a (Fin.last r) = 0 := by omega
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa using hl
  · simpa using hc i

theorem valuation_prod_zpow_eq {r m : ℕ} (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (t : Fin m → Fin r → g.Ebˣ) (τ : Fin m → Fin r → ℤ)
    (hτ : ∀ s i, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin r → ℤ) (s : Fin m) :
    g.vE ((∏ i, t s i ^ a i : g.Ebˣ) : g.Eb) = g.vE L.ϖ ^ ∑ i, a i * τ s i := by
  have hϖ0 : g.vE L.ϖ ≠ 0 := by rw [Ne, map_eq_zero]; exact L.ne
  rw [Units.coe_prod, map_prod]
  simp_rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hτ, ← zpow_mul]
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_zpow_eq_zpow_sum _ hϖ0]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem exists_valuation_le_one_snoc_mem_levelMonoid {r m : ℕ} (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (t : Fin m → Fin r → g.Ebˣ) (τ : Fin m → Fin r → ℤ)
    (hτ : ∀ s i, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (s0 : Fin m) (c : g.Eb) (hc : c ≠ 0) (a : Fin r → ℤ)
    (hq : (c, a) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) :
    ∃ n : ℤ, g.vE (c / L.ϖ ^ n) ≤ 1 ∧ (Fin.snoc (α := fun _ => ℤ) a n : Fin (r + 1) → ℤ) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ := by
  have hpos : 0 < g.vE L.ϖ := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact L.ne
  have hϖ0 : g.vE L.ϖ ≠ 0 := hpos.ne'
  have hx : 0 < g.vE c := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact hc
  have hk : ∀ s, g.vE c ≤ g.vE L.ϖ ^ (-∑ i, a i * τ s i) := by
    intro s
    have h := hq s
    simp only at h
    rw [map_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_prod_zpow_eq L t τ hτ a s] at h
    calc g.vE c = g.vE c * g.vE L.ϖ ^ (∑ i, a i * τ s i) * g.vE L.ϖ ^ (-∑ i, a i * τ s i) := by
          rw [mul_assoc, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, mul_one]
      _ ≤ 1 * g.vE L.ϖ ^ (-∑ i, a i * τ s i) := by gcongr
      _ = _ := one_mul _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hx L.lt
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, g.vE c ≤ g.vE L.ϖ ^ z → z ≤ b := by
    refine ⟨N, fun z hz => ?_⟩
    by_contra hzN
    have h1 : g.vE L.ϖ ^ z ≤ g.vE L.ϖ ^ (N : ℤ) := by
      exact zpow_le_zpow_right_of_le_one₀ hpos L.lt.le (le_of_lt (not_le.mp hzN))
    rw [zpow_natCast] at h1
    exact absurd (hz.trans h1) (not_le.mpr hN)
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd hbdd ⟨_, hk s0⟩
  refine ⟨n, ?_, ?_⟩
  · rw [map_div₀, map_zpow₀]
    exact (div_le_one₀ (zpow_pos hpos n)).mpr hn
  · intro s
    have := hmax _ (hk s)
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, Fin.snoc_castSucc, Fin.snoc_last]
    omega

theorem exists_nsmul_single_last_sub_mem_levelMonoid {r m : ℕ} (τ : Fin m → Fin r → ℤ) (a : Fin (r + 1) → ℤ) :
    ∃ n : ℕ, n • (Pi.single (Fin.last r) (1 : ℤ) : Fin (r + 1) → ℤ) - a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ := by
  refine ⟨(∑ s, |levelForm τ s a|).toNat, fun s => ?_⟩
  have h1 : |levelForm τ s a| ≤ ∑ s, |levelForm τ s a| :=
    Finset.single_le_sum (f := fun s => |levelForm τ s a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have h2 := Int.self_le_toNat (∑ s, |levelForm τ s a|)
  rw [sub_eq_add_neg, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_add, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_neg, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_nsmul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_single_last]
  linarith [le_abs_self (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a)]

theorem single_last_mem_levelMonoid {r m : ℕ} (τ : Fin m → Fin r → ℤ) :
    (Pi.single (Fin.last r) (1 : ℤ) : Fin (r + 1) → ℤ) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ := by
  intro s; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_single_last]; norm_num

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
