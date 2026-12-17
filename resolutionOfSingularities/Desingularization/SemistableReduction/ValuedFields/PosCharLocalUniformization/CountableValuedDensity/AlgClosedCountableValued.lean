import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.ValuationIndependentMorphism
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement Desingularization.SemistableReduction.RegularModels.ValuationCharts.PerronKernel

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 600000 in
theorem of_isAlgClosedNontrivialCountableValued (hG : type_of% (And.intro (dense_of_isAlgClosedNontrivialCountableValued (k := k) (Ω := Ω) (w := w) ?h) ?h).2)
    (hPM : PerronMultiplicative k Ω w)
    {r : ℕ} {x : Fin r → Ω} (hx : Desingularization.SemistableReduction.RegularModels.IsValueIndependent k w x) {u : Ω} (hu : u ≠ 0) (F : IntermediateField k Ω)
    (hxF : ∀ i, x i ∈ F) (huF : u ∈ F)
    (hrk : ∀ (m : ℕ) (z : Fin m → Ω), (∀ j, z j ∈ F) → Desingularization.SemistableReduction.RegularModels.IsValueIndependent k w z → m ≤ r)
    (Λ : Finset (k × (Fin r → ℤ) × ℤ))
    (hΛ : ∀ m ∈ Λ, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x m.2.1 * u ^ m.2.2) < 1) :
    ∃ (e : ℕ) (ν : Fin r → ℤ) (γ π' ϖ : k) (x0' : Ω) (x' : Fin r → Ω) (ζ : Ω),
      0 < e ∧ γ ≠ 0 ∧ ζ = u ^ e / (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x ν) ∧ w ζ = 1 ∧
      π' ≠ 0 ∧ w (algebraMap k Ω π') < 1 ∧ x0' * ∏ i, x' i = algebraMap k Ω π' ∧ w x0' < 1 ∧
      ϖ ≠ 0 ∧ w (algebraMap k Ω ϖ) < 1 ∧
      (∀ i, w (x' i) < 1 ∧ ∃ (γ' : k) (a : Fin r → ℤ) (n : ℤ), γ' ≠ 0 ∧
        x' i = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n) ∧
      Desingularization.SemistableReduction.RegularModels.IsValueIndependent k w x' ∧
      (∀ (a : Fin r → ℤ) (n : ℤ), ∃ (γ' : k) (α : Fin r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
        ((∃ c : k, c ≠ 0 ∧ w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n) = w (algebraMap k Ω c)) → α = 0 ∧ n = e * β)) ∧
      (∀ m ∈ Λ, ∃ (γ' : k) (α : Fin r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x m.2.1 * u ^ m.2.2 = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
        ∃ g ∈ Desingularization.SemistableReduction.RegularModels.ChartExpansion.PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) := by
  classical
  have hU : ∀ o, openSubset u x o ≠ 0 := by
    intro o; cases o with
    | none => exact hu
    | some i => exact hx.1 i
  obtain ⟨r', c', b, hrc, hind, hone, hker, hfac⟩ := hPM (Option (Fin r)) (openSubset u x) hU
  rw [Fintype.card_option, Fintype.card_fin] at hrc
  have hmemF : ∀ v, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) v ∈ F := by
    intro v
    refine prod_mem fun o _ => zpow_mem ?_ _
    cases o with
    | none => exact huF
    | some i => exact hxF i
  have hr' : r' ≤ r := hrk r' _ (fun j => hmemF _) hind
  have hc' : c' ≤ 1 := by
    by_contra hc'
    have hc : 1 < c' := by omega
    set i0 : Fin c' := ⟨0, by omega⟩ with hi0
    set i1 : Fin c' := ⟨1, hc⟩ with hi1
    obtain ⟨γ0, hγ0, h0⟩ := hone i0
    obtain ⟨γ1, hγ1, h1⟩ := hone i1
    set κ0 := b (.inr i0) with hκ0
    set κ1 := b (.inr i1) with hκ1
    set v := κ1 none • κ0 - κ0 none • κ1 with hv
    have hvn : v none = 0 := by simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hvw : ∃ γ : k, γ ≠ 0 ∧ w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) v) = w (algebraMap k Ω γ) :=
      ⟨γ0 ^ (κ1 none) * γ1 ^ (-(κ0 none)), mul_ne_zero (zpow_ne_zero _ hγ0) (zpow_ne_zero _ hγ1), by
        rw [hv, sub_eq_add_neg, monomial_add hU, ← neg_smul, monomial_zsmul, monomial_zsmul, map_mul, map_zpow₀,
          map_zpow₀, h0, h1]
        simp only [map_mul, map_zpow₀]⟩
    have hv0 := ker_eq_zero hx v hvw hvn
    have h01 : (Sum.inr i0 : Fin r' ⊕ Fin c') ≠ .inr i1 := by simp [hi0, hi1]
    have := congrArg (fun t => b.repr t (.inr i1)) hv0
    simp only [hv, hκ0, hκ1, map_sub, map_smul, Module.Basis.repr_self, Finsupp.coe_sub,
      Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, if_neg h01,
      if_true, mul_zero, mul_one, zero_sub, neg_eq_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    have hκ0n : κ0 none = 0 := this
    exact b.ne_zero _ (ker_eq_zero hx κ0 ⟨γ0, hγ0, h0⟩ hκ0n)
  obtain rfl : c' = 1 := by omega
  obtain rfl : r = r' := by omega
  obtain ⟨γ0, hγ0, hκw⟩ := hone 0
  set κ := b (.inr 0) with hκ
  have hκn : κ none ≠ 0 := fun h => b.ne_zero _ (ker_eq_zero hx κ ⟨γ0, hγ0, hκw⟩ h)
  obtain ⟨σ, hσ, hσκ⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ 0 < σ * κ none := by
    rcases lt_or_gt_of_ne hκn with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have he : ((σ * κ none).toNat : ℤ) = σ * κ none := Int.toNat_of_nonneg hσκ.le
  set ν : Fin r → ℤ := fun i => -(σ * κ (some i)) with hν
  have hζ0 : u ^ (σ * κ none).toNat / Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x ν = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) κ ^ σ := by
    rw [← monomial_zsmul, mono, div_eq_mul_inv, ← Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial_neg, mul_comm, ← zpow_natCast, he]
    congr 1
    · congr 1; funext i; simp [hν]
  have hγ0' : algebraMap k Ω γ0 ≠ 0 := (_root_.map_ne_zero _).2 hγ0
  have hγσ : algebraMap k Ω (γ0 ^ σ) ≠ 0 := (_root_.map_ne_zero _).2 (zpow_ne_zero _ hγ0)
  set ζ : Ω := u ^ (σ * κ none).toNat / (algebraMap k Ω (γ0 ^ σ) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x ν) with hζdef
  have hmonν : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x ν ≠ 0 := monomial_ne_zero hx.1 ν
  have hζ0ζ : u ^ (σ * κ none).toNat / Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x ν = algebraMap k Ω (γ0 ^ σ) * ζ := by
    rw [hζdef]
    first | (field_simp; done) | (field_simp; ring)
  have hζw : w ζ = 1 := by
    have h1 : w (u ^ (σ * κ none).toNat / Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x ν) = w (algebraMap k Ω (γ0 ^ σ)) := by
      rw [hζ0, map_zpow₀, hκw, map_zpow₀, map_zpow₀]
    rw [hζ0ζ, map_mul] at h1
    have h2 : w (algebraMap k Ω (γ0 ^ σ)) ≠ 0 := (Valuation.ne_zero_iff w).2 hγσ
    calc w ζ = w (algebraMap k Ω (γ0 ^ σ)) * w ζ / w (algebraMap k Ω (γ0 ^ σ)) := by
          rw [mul_div_cancel_left₀ _ h2]
      _ = 1 := by rw [h1, div_self h2]
  set X : Fin r → Ω := fun j => Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) (b (.inl j)) with hXdef
  have hdec0 : ∀ (a : Fin r → ℤ) (n : ℤ), Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n =
      Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial X (fun j => b.repr (morphism (a, n)) (.inl j)) * (u ^ (σ * κ none).toNat / Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x ν) ^
        (σ * b.repr (morphism (a, n)) (.inr 0)) := by
    intro a n
    have hAeq : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) (morphism (a, n)) := (mono_of_isAlgClosedNontrivialCountableValued u x (a, n)).symm
    rw [hAeq, hfac (morphism (a, n)), hζ0, ← zpow_mul, ← mul_assoc, hσ, one_mul]
    simp only [Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial, Fintype.prod_sum_type, Fin.prod_univ_one]
    rfl
  have hM : ∀ m ∈ Λ, ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s →
      w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x m.2.1 * u ^ m.2.2) < s := fun m hm => by
    obtain ⟨t, h1, h2⟩ := exists_between (hΛ m hm).2
    exact ⟨t, h2, fun s hs => h1.trans_le hs⟩
  obtain ⟨t1, ht1, ht1', hΛt⟩ := exists_finite_choice Λ hM (1 / 2) (by norm_num)
  have ht1pos : 0 < t1 := lt_of_lt_of_le (by norm_num) ht1
  obtain ⟨ϖ, hϖ, hϖ1, hϖ2⟩ := dense_of_isAlgClosedNontrivialCountableValued hG ht1pos ht1'
  set αof : k × (Fin r → ℤ) × ℤ → Fin r → ℤ := fun m j => b.repr (morphism m.2) (.inl j) with hαof
  have hM2 : ∀ m ∈ Λ, ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s →
      w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x m.2.1 * u ^ m.2.2) < w (algebraMap k Ω ϖ) * s ^ monomialDegree (αof m) := by
    intro m hm
    have hϖ0 : 0 < w (algebraMap k Ω ϖ) := ht1pos.trans hϖ1
    have hc : w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x m.2.1 * u ^ m.2.2) / w (algebraMap k Ω ϖ) < 1 :=
      (div_lt_one hϖ0).2 ((hΛt t1 le_rfl m hm).trans hϖ1)
    obtain ⟨t, htl, htc⟩ := exists_root_gt hc (monomialDegree (αof m))
    refine ⟨t, htl, fun s hs => ?_⟩
    have h1 := (div_lt_iff₀ hϖ0).1 (htc.trans_le (pow_le_pow_left₀ zero_le hs _))
    exact h1.trans_eq (mul_comm _ _)
  obtain ⟨s0, hs0, hs0', hΛs⟩ := exists_finite_choice Λ hM2 (1 / 2) (by norm_num)
  have hs0pos : 0 < s0 := lt_of_lt_of_le (by norm_num) hs0
  have hX0 : ∀ j, X j ≠ 0 := fun j => monomial_ne_zero hU _
  have hXw : ∀ j, 0 < w (X j) := fun j => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hX0 j))
  have hsc : ∀ j, ∃ c : k, c ≠ 0 ∧ s0 < w (algebraMap k Ω c * X j) ∧ w (algebraMap k Ω c * X j) < 1 := by
    intro j
    obtain ⟨c, hc, h1, h2⟩ := dense_of_isAlgClosedNontrivialCountableValued hG (div_pos hs0pos (hXw j))
      ((div_lt_div_iff_of_pos_right (hXw j)).2 hs0')
    refine ⟨c, hc, ?_, ?_⟩
    · rw [map_mul]; exact (div_lt_iff₀ (hXw j)).1 h1
    · rw [map_mul]; exact (lt_div_iff₀ (hXw j)).1 h2
  choose sc hsc0 hsc1 hsc2 using hsc
  set x' : Fin r → Ω := fun j => algebraMap k Ω (sc j) * X j with hx'def
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => mul_ne_zero ((_root_.map_ne_zero _).2 (hsc0 j)) (hX0 j)
  have hP0 : 0 < ∏ j, w (x' j) := Finset.prod_pos fun j _ => hs0pos.trans (hsc1 j)
  have hP1 : ∏ j, w (x' j) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => zero_le) fun j _ => (hsc2 j).le
  obtain ⟨π', hπ', hπ1, hπ2⟩ := dense_of_isAlgClosedNontrivialCountableValued hG (mul_pos hs0pos hP0)
    (mul_lt_of_lt_one_left hP0 hs0')
  have hprodne : ∏ j, x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx'0 j
  set x0' : Ω := algebraMap k Ω π' / ∏ j, x' j with hx0'def
  have hprod : x0' * ∏ j, x' j = algebraMap k Ω π' := div_mul_cancel₀ _ hprodne
  have hwprod : w (∏ j, x' j) = ∏ j, w (x' j) := map_prod _ _ _
  have hx0w1 : s0 < w x0' := by
    rw [hx0'def, map_div₀, hwprod, lt_div_iff₀ hP0]; exact hπ1
  have hx0w2 : w x0' < 1 := by
    rw [hx0'def, map_div₀, hwprod, div_lt_one hP0]; exact hπ2
  have hπlt : w (algebraMap k Ω π') < 1 := hπ2.trans_le hP1
  have hmonx' : ∀ α : Fin r → ℤ, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω (∏ j, sc j ^ α j) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial X α := by
    intro α
    simp only [Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial, hx'def, mul_zpow, Finset.prod_mul_distrib, map_prod, map_zpow₀]
  have hPne : ∀ α : Fin r → ℤ, (∏ j, sc j ^ α j) ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hsc0 j)
  have hdec : ∀ (a : Fin r → ℤ) (n : ℤ), Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n =
      algebraMap k Ω ((γ0 ^ σ) ^ (σ * b.repr (morphism (a, n)) (.inr 0)) / ∏ j, sc j ^ b.repr (morphism (a, n)) (.inl j)) *
        Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' (fun j => b.repr (morphism (a, n)) (.inl j)) * ζ ^ (σ * b.repr (morphism (a, n)) (.inr 0)) := by
    intro a n
    have hPne' : algebraMap k Ω (∏ j, sc j ^ b.repr (morphism (a, n)) (.inl j)) ≠ 0 := (_root_.map_ne_zero _).2 (hPne _)
    rw [hdec0, hζ0ζ, hmonx', mul_zpow, map_div₀]
    simp only [map_zpow₀]
    first | (field_simp; done) | (field_simp; ring)
  have hγ'ne : ∀ (a : Fin r → ℤ) (n : ℤ),
      (γ0 ^ σ) ^ (σ * b.repr (morphism (a, n)) (.inr 0)) / ∏ j, sc j ^ b.repr (morphism (a, n)) (.inl j) ≠ 0 :=
    fun a n => div_ne_zero (zpow_ne_zero _ (zpow_ne_zero _ hγ0)) (hPne _)
  have hclause : ∀ (γm : k) (a : Fin r → ℤ) (n : ℤ) (c : k) (α : Fin r → ℤ) (β : ℤ), γm ≠ 0 → c ≠ 0 →
      Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n = algebraMap k Ω c * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β →
      w (algebraMap k Ω γm * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n) < w (algebraMap k Ω ϖ) * s0 ^ monomialDegree α →
      ∃ (γ' : k) (α' : Fin r → ℤ) (β' : ℤ), γ' ≠ 0 ∧
        algebraMap k Ω γm * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α' * ζ ^ β' ∧
        ∃ g ∈ Desingularization.SemistableReduction.RegularModels.ChartExpansion.PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α' = algebraMap k Ω ϖ * g := by
    intro γm a n c α β hγm hc hd hlt
    have h1 : algebraMap k Ω γm * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n = algebraMap k Ω (γm * c) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β := by
      rw [mul_assoc, hd, map_mul]; ring
    refine ⟨γm * c, α, β, mul_ne_zero hγm hc, h1,
      mem_of_isAlgClosedNontrivialCountableValued hx'0 hπ' hprod (le_of_lt hx0w1) (fun i => (hsc1 i).le) hϖ α ?_⟩
    have h2 : w (algebraMap k Ω (γm * c) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α) = w (algebraMap k Ω γm * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n) := by
      rw [h1, map_mul w (_ * _) (ζ ^ β), map_zpow₀, hζw, one_zpow, mul_one]
    rw [h2]; exact hlt
  refine ⟨(σ * κ none).toNat, ν, γ0 ^ σ, π', ϖ, x0', x', ζ, by omega, zpow_ne_zero _ hγ0, rfl, hζw,
    hπ', hπlt, hprod, hx0w2, hϖ, hϖ2, fun i => ⟨hsc2 i, sc i, fun j => b (.inl i) (some j), b (.inl i) none,
      hsc0 i, by rw [hx'def]; simp only [hXdef]; rw [mono, mul_assoc]⟩,
    valuationIndependent_smul hind hsc0, fun a n => ?_, fun m hm => ?_⟩
  · refine ⟨_, _, _, hγ'ne a n, hdec a n, fun h1 => ?_⟩
    have hAeq : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * u ^ n = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (openSubset u x) (morphism (a, n)) := (mono_of_isAlgClosedNontrivialCountableValued u x (a, n)).symm
    rw [hAeq] at h1
    have h0 : ∀ j, b.repr (morphism (a, n)) (.inl j) = 0 := hker _ h1
    refine ⟨funext h0, ?_⟩
    have hs := congrFun (b.sum_repr (morphism (a, n))) none
    simp only [Finset.sum_apply, Fintype.sum_sum_type, h0, Fin.sum_univ_one, Pi.smul_apply,
      smul_eq_mul] at hs
    simp only [zero_mul, Finset.sum_const_zero, zero_add, ← hκ] at hs
    have hAn : morphism (a, n) none = n := rfl
    rw [hAn] at hs
    rw [he]
    linear_combination (-1 : ℤ) * hs - (κ none * b.repr (morphism (a, n)) (.inr 0)) * hσ
  · obtain ⟨γm, am, nm⟩ := m
    let α : Fin r → ℤ := fun j => b.repr (morphism (am, nm)) (.inl j)
    let β : ℤ := σ * b.repr (morphism (am, nm)) (.inr 0)
    have hlt : w (algebraMap k Ω γm * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x am * u ^ nm) <
        w (algebraMap k Ω ϖ) * s0 ^ monomialDegree α :=
      hΛs s0 le_rfl (γm, am, nm) hm
    exact hclause γm am nm _ α β (hΛ (γm, am, nm) hm).1 (hγ'ne am nm) (hdec am nm) hlt

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity
