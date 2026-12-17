import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassDivisorDefs
import Mathlib.Analysis.Real.Cardinality

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

theorem finite_image_valuation_of_finiteDimensional (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (V : Submodule k K) [FiniteDimensional k V] : (v '' (V : Set K)).Finite := by
  classical
  set T : Set ℝ≥0 := v '' (V : Set K) \ {0} with hT
  have hx : ∀ γ : T, ∃ x ∈ V, v x = γ := by
    intro γ; obtain ⟨x, hxV, hx⟩ := γ.2.1; exact ⟨x, hxV, hx⟩
  choose x hxV hxv using hx
  let f : T → V := fun γ => ⟨x γ, hxV γ⟩
  have hsm : ∀ (c : k) (z : K), v (c • z) = (if c = 0 then 0 else v z) := by
    intro c z
    split_ifs with hc
    · simp [hc]
    · rw [Algebra.smul_def, map_mul, hk c hc, one_mul]
  have hli : LinearIndependent k f := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    set s' := s.filter (fun j => g j ≠ 0)
    have hne : s'.Nonempty := ⟨i, by simp [s', hi, hgi]⟩
    obtain ⟨j, hj, hjmax⟩ := s'.exists_max_image (fun j : T => (j : ℝ≥0)) hne
    have hsum' : (∑ l ∈ s', g l • x l) = 0 := by
      have h1 := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, f] at h1
      rw [Finset.sum_filter_of_ne (p := fun j => g j ≠ 0) (fun l _ h hg => h (by simp [hg]))]
      exact h1
    have hj' : g j ≠ 0 := (Finset.mem_filter.1 hj).2
    have hv := Valuation.map_sum_eq_of_lt v (f := fun l => g l • x l) hj (fun l hl => by
      obtain ⟨hl1, hl2⟩ := Finset.mem_sdiff.1 hl
      have hlj : l ≠ j := by simpa using hl2
      have hgl : g l ≠ 0 := (Finset.mem_filter.1 hl1).2
      simp only [hsm, hgl, hj', if_false, hxv]
      exact lt_of_le_of_ne (hjmax l hl1) (fun h => hlj (Subtype.ext h)))
    rw [hsum', map_zero, hsm, if_neg hj', hxv] at hv
    exact j.2.2 hv.symm
  have hTfin : T.Finite := by
    have := hli.finite_of_isNoetherian
    exact Set.toFinite T
  apply (hTfin.union (Set.finite_singleton (0 : ℝ≥0))).subset
  intro γ hγ
  by_cases h0 : γ = 0
  · right; exact h0
  · left; exact ⟨hγ, h0⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

theorem countable_range_valuation (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hE : Algebra.EssFiniteType k K) : (Set.range v).Countable := by
  classical
  obtain ⟨s, hloc⟩ := hE.cond
  set B := Algebra.adjoin k (s : Set K)
  let mon : ((s : Set K) →₀ ℕ) → K := fun m =>
    MvPolynomial.aeval (R := k) (fun i : (s : Set K) => (i : K)) (MvPolynomial.monomial m (1 : k))
  have hsub : (B : Set K) ⊆ ⋃ F : Finset ((s : Set K) →₀ ℕ),
      (Submodule.span k (mon '' (F : Set _)) : Set K) := by
    intro z hz
    have hz' : z ∈ (MvPolynomial.aeval (R := k) (fun i : (s : Set K) => (i : K))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; simpa using hz
    obtain ⟨P, rfl⟩ := hz'
    refine Set.mem_iUnion.2 ⟨P.support, ?_⟩
    have he : (MvPolynomial.aeval (R := k) (fun i : (s : Set K) => (i : K))) P =
        ∑ m ∈ P.support, P.coeff m • mon m := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [show MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : k) by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    change (MvPolynomial.aeval (R := k) (fun i : (s : Set K) => (i : K))) P ∈ _
    rw [he]
    exact Submodule.sum_mem _ (fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩))
  have hB : (v '' (B : Set K)).Countable := by
    refine Set.Countable.mono (Set.image_mono hsub) ?_
    rw [Set.image_iUnion]
    refine Set.countable_iUnion (fun F => ?_)
    have := FiniteDimensional.span_of_finite k (F.finite_toSet.image mon)
    exact (finite_image_valuation_of_finiteDimensional v hk _).countable
  refine (hB.image2 hB (fun a b => a / b)).mono ?_
  rintro γ ⟨z, rfl⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective
    ((IsUnit.submonoid K).comap (algebraMap B K)) z
  have hspec := IsLocalization.mk'_spec K x y
  have hy : v (algebraMap B K y) ≠ 0 := by
    have hu : IsUnit (algebraMap B K y) := y.2
    exact (Valuation.ne_zero_iff v).2 hu.ne_zero
  refine ⟨v (algebraMap B K x), ⟨_, (x : B).2, rfl⟩, v (algebraMap B K y), ⟨_, (y : B).2, rfl⟩, ?_⟩
  simp only
  rw [← hspec, map_mul, mul_div_assoc, div_self hy, mul_one]

theorem exists_radius_between_no_pow_in_value_set (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hE : Algebra.EssFiniteType k K) {a b : ℝ≥0} (hab : a < b) :
    ∃ ρ : ℝ≥0, a < ρ ∧ ρ < b ∧
      ∀ (x y : K) (i j : ℕ), x ≠ 0 → v x * ρ ^ i = v y * ρ ^ j → i = j := by
  set Bad : Set ℝ≥0 := ⋃ n : ℕ, ⋃ γ ∈ Set.range v, {ρ | ρ ^ (n + 1) = γ}
  have hBad : Bad.Countable := by
    refine Set.countable_iUnion (fun n => (countable_range_valuation v hk hE).biUnion (fun γ _ => ?_))
    refine Set.Subsingleton.countable (fun r hr r' hr' => ?_)
    exact pow_left_injective (Nat.succ_ne_zero n) (hr.trans hr'.symm)
  have hI : ¬ (Set.Ioo a b).Countable := by
    intro h
    have h2 : ((fun r : ℝ≥0 => (r : ℝ)) '' Set.Ioo a b).Countable := h.image _
    have h3 : Set.Ioo (a : ℝ) b ⊆ (fun r : ℝ≥0 => (r : ℝ)) '' Set.Ioo a b := by
      intro t ht
      refine ⟨⟨t, le_trans a.2 ht.1.le⟩, ⟨?_, ?_⟩, rfl⟩
      · exact_mod_cast ht.1
      · exact_mod_cast ht.2
    have := (h2.mono h3)
    rw [Cardinal.Real.Ioo_countable_iff] at this
    exact absurd hab (not_lt.2 (by exact_mod_cast this))
  obtain ⟨ρ, hρI, hρB⟩ : ∃ ρ ∈ Set.Ioo a b, ρ ∉ Bad := by
    by_contra hc; push Not at hc; exact hI (hBad.mono hc)
  have hρ0 : 0 < ρ := pos_of_gt hρI.1
  refine ⟨ρ, hρI.1, hρI.2, fun x y i j hx h => ?_⟩
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx
  have hbad : ∀ d : ℕ, ∀ z : K, ρ ^ (d + 1) ≠ v z := fun d z hz =>
    hρB (Set.mem_iUnion.2 ⟨d, Set.mem_biUnion ⟨z, rfl⟩ hz⟩)
  rcases lt_trichotomy i j with hij | hij | hij
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hvy : v y ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h
      exact mul_ne_zero hvx (pow_ne_zero _ hρ0.ne') h
    refine hbad d (x / y) ?_
    rw [map_div₀, eq_div_iff hvy]
    have h' : v x * ρ ^ i = (v y * ρ ^ (d + 1)) * ρ ^ i := by rw [h]; ring
    rw [mul_comm]; exact (mul_right_cancel₀ (pow_ne_zero _ hρ0.ne') h').symm
  · exact hij
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine hbad d (y / x) ?_
    rw [map_div₀, eq_div_iff hvx]
    have h' : (v x * ρ ^ (d + 1)) * ρ ^ j = v y * ρ ^ j := by rw [← h]; ring
    rw [mul_comm]; exact mul_right_cancel₀ (pow_ne_zero _ hρ0.ne') h'

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
