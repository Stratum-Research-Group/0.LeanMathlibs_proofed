import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LaurentMonomialsPerronTransform
open scoped NNReal IntermediateField
open Polynomial
universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.PerronMonomialCoordinates
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monomial_coordinates_of_pPow_valuation_eq_monomial (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (x : Fin r → Ω) (U₀ : Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hx1 : ∀ i, w (x i) < 1) (hU0 : U₀ ≠ 0) (hU1 : w U₀ < 1)
    (hout : ∀ m : Fin r → ℤ, w U₀ ≠ w (∏ i, x i ^ m i))
    (hq : ∃ (j : ℕ) (m : Fin r → ℤ), w U₀ ^ p ^ j = w (∏ i, x i ^ m i))
    (T : Finset (Option (Fin r) → ℤ)) (hT : ∀ a ∈ T, w (U₀ ^ a none * ∏ i, x i ^ a (some i)) ≤ 1) :
    ∃ (e : ℕ) (ζ : Ω) (xn : Fin r → Ω), (∃ i : ℕ, e = p ^ i ∧ 1 ≤ i) ∧ w ζ = 1 ∧
      (∃ ν : Fin r → ℤ, ζ = U₀ ^ e / ∏ i, x i ^ ν i) ∧ Desingularization.MultiplicativelyIndependentValues w xn ∧ (∀ k, w (xn k) < 1) ∧
      (∀ k, ∃ (a : Fin r → ℤ) (b : ℤ), xn k = (∏ i, x i ^ a i) * U₀ ^ b) ∧
      (∀ i, ∃ (A : Fin r → ℕ) (B : ℤ), x i = (∏ k, xn k ^ A k) * ζ ^ B) ∧
      (∃ (A : Fin r → ℕ) (B : ℤ), (∀ k, 1 ≤ A k) ∧ U₀ = (∏ k, xn k ^ A k) * ζ ^ B) ∧
      (∀ a ∈ T, ∃ (N : Fin r → ℕ) (B : ℤ), U₀ ^ a none * ∏ i, x i ^ a (some i) = (∏ k, xn k ^ N k) * ζ ^ B) ∧
      ∃ (Nf : (Option (Fin r) → ℤ) → Fin r → ℕ) (Bf : (Option (Fin r) → ℤ) → ℤ),
        (∀ a ∈ T, U₀ ^ a none * ∏ i, x i ^ a (some i) = (∏ k, xn k ^ Nf a k) * ζ ^ Bf a) ∧
        (∀ a ∈ T, ∀ a' ∈ T, w (U₀ ^ a none * ∏ i, x i ^ a (some i)) = w (U₀ ^ a' none * ∏ i, x i ^ a' (some i)) →
          Nf a = Nf a' ∧ a none - a' none = (e : ℤ) * (Bf a - Bf a')) ∧ Nf 0 = 0 ∧ Bf 0 = 0 := by
  classical
  obtain ⟨j, m, hjm⟩ := hq
  let u : Option (Fin r) → Ω := fun o => Option.elim o U₀ x
  have hu : ∀ o, u o ≠ 0 := by
    intro o; cases o with
    | none => exact hU0
    | some i => exact hx.1 i
  have hmon : ∀ a, laurentMonomial u a = U₀ ^ a none * ∏ i, x i ^ a (some i) := fun a => laurentMonomial_option_elim U₀ x a
  have L0 : ∀ a : Option (Fin r) → ℤ, w (laurentMonomial u a) = 1 → a none = 0 → a = 0 := by
    intro a h1 h0
    rw [hmon, h0, zpow_zero, one_mul, map_prod] at h1
    simp only [map_zpow₀] at h1
    have := hx.2 (fun i => a (some i)) h1
    funext o; cases o with
    | none => exact h0
    | some i => exact congrFun this i
  let S : Finset (Option (Fin r) → ℤ) := Finset.univ.image (fun o => Pi.single o 1) ∪ T.filter (fun a => w (laurentMonomial u a) < 1)
  have hS : ∀ a ∈ S, w (laurentMonomial u a) < 1 := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    swap
    · exact (Finset.mem_filter.1 ha).2
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 ha
    rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_single]
    cases o with
    | none => exact hU1
    | some i => exact hx1 i
  obtain ⟨r', c', b, hrc, hVI, hlt, hone, hpos, hker, hdec⟩ :=
    existsMonomialBasis_of_existsPositiveLatticeBasis (Ω := Ω) (w := w) (existsPositiveLatticeBasis_of_perronPositiveBasis perronPositiveBasis) (Option (Fin r)) u hu S hS
  have hkerdec : ∀ a, w (laurentMonomial u a) = 1 → a = ∑ l, b.repr a (.inr l) • b (.inr l) := by
    intro a ha
    conv_lhs => rw [← b.sum_repr a]
    rw [Fintype.sum_sum_type]
    simp [hker a ha]
  have hP : (∏ i, x i ^ m i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx.1 i)
  let a₀ : Option (Fin r) → ℤ := fun o => Option.elim o ((p ^ j : ℕ) : ℤ) (fun i => -m i)
  have ha₀ : w (laurentMonomial u a₀) = 1 := by
    have : laurentMonomial u a₀ = U₀ ^ (p ^ j) * (∏ i, x i ^ m i)⁻¹ := by
      rw [hmon, ← Finset.prod_inv_distrib]
      congr 1
      · exact zpow_natCast U₀ (p ^ j)
      · exact Finset.prod_congr rfl fun i _ => zpow_neg (x i) (m i)
    rw [this, map_mul, map_inv₀, map_pow, hjm, mul_inv_cancel₀ ((map_ne_zero w).2 hP)]
  have ha₀n : a₀ none = ((p ^ j : ℕ) : ℤ) := rfl
  have hkne : ∀ l, b (.inr l) none ≠ 0 := fun l h => b.ne_zero (.inr l) (L0 _ (hone l) h)
  have hc1 : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · subst h
      have h0 : a₀ = 0 := by simpa using hkerdec a₀ ha₀
      have := congrFun h0 none
      rw [ha₀n] at this
      simp at this
      exact absurd this.1 hp.out.ne_zero
    · exact h
  have hc2 : c' ≤ 1 := by
    by_contra hlt2
    rw [not_le] at hlt2
    let i0 : Fin c' := ⟨0, by omega⟩
    let i1 : Fin c' := ⟨1, by omega⟩
    have hz : w (laurentMonomial u (b (.inr i1) none • b (.inr i0) - b (.inr i0) none • b (.inr i1))) = 1 := by
      rw [laurentMonomial_sub hu, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_zsmul, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_zsmul, map_mul, map_inv₀, map_zpow₀, map_zpow₀, hone, hone, one_zpow,
        one_zpow, inv_one, mul_one]
    have hz0 := L0 _ hz (by simp [mul_comm])
    have hinj : Function.Injective ![(Sum.inr i0 : Fin r' ⊕ Fin c'), Sum.inr i1] := by
      intro s t h
      fin_cases s <;> fin_cases t <;> first | rfl |
        exact absurd (congrArg Fin.val (Sum.inr_injective h)) (by simp [i0, i1])
    have hli := b.linearIndependent.comp _ hinj
    have hli2 : LinearIndependent ℤ ![b (.inr i0), b (.inr i1)] := by
      convert hli using 1
      ext t : 1
      fin_cases t <;> rfl
    have := LinearIndependent.pair_iff.1 hli2 (b (.inr i1) none) (-(b (.inr i0) none))
      (by rw [neg_smul, ← sub_eq_add_neg]; exact hz0)
    exact hkne i1 this.1
  have hc : c' = 1 := le_antisymm hc2 hc1
  subst hc
  have hr : r' = r := by simp at hrc; omega
  subst hr
  let κv := b (.inr 0)
  have hk : κv none ≠ 0 := hkne 0
  let s : ℤ := if 0 < κv none then 1 else -1
  let vs := s • κv
  have hs2 : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
  have hvsn : vs none = ((κv none).natAbs : ℤ) := by
    simp only [vs, s, Pi.smul_apply, smul_eq_mul]
    rw [Int.natCast_natAbs]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hk)]
  let ζ := laurentMonomial u vs
  have hζ1 : w ζ = 1 := by
    show w (laurentMonomial u (s • κv)) = 1
    rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_zsmul, map_zpow₀, hone 0, one_zpow]
  have hκ : laurentMonomial u κv = ζ ^ s := by
    show _ = laurentMonomial u (s • κv) ^ s
    rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_zsmul, ← zpow_mul, hs2, zpow_one]
  let e := (κv none).natAbs
  let ν : Fin _ → ℤ := fun i => -vs (some i)
  have hζform : ζ = U₀ ^ e / ∏ i, x i ^ ν i := by
    show laurentMonomial u vs = _
    rw [hmon, hvsn, zpow_natCast, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_neg, inv_inv]
  have hPν : (∏ i, x i ^ ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx.1 i)
  have hediv : e ∣ p ^ j := by
    have h := congrFun (hkerdec a₀ ha₀) none
    rw [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, ha₀n] at h
    have h2 : κv none ∣ ((p ^ j : ℕ) : ℤ) := ⟨b.repr a₀ (.inr 0), by rw [h]; ring⟩
    have h3 := Int.natAbs_dvd_natAbs.2 h2
    simpa using h3
  obtain ⟨i, -, hei⟩ := (Nat.dvd_prime_pow hp.out).1 hediv
  have hwe : w U₀ ^ e = w (∏ i, x i ^ ν i) := by
    have h := hζ1
    rw [hζform, map_div₀, div_eq_one_iff_eq ((map_ne_zero w).2 hPν), map_pow] at h
    exact h
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, pow_zero] at hei
      rw [hei, pow_one] at hwe
      exact absurd hwe (hout ν)
    · exact h0
  let xn : Fin _ → Ω := fun k => laurentMonomial u (b (.inl k))
  have hD : ∀ o, ∃ (A : Fin _ → ℕ) (B : ℤ), (∀ k, 1 ≤ A k) ∧ u o = (∏ k, xn k ^ A k) * ζ ^ B := by
    intro o
    have hmem : Pi.single o 1 ∈ S := Finset.mem_union_left _ (Finset.mem_image.2 ⟨o, Finset.mem_univ _, rfl⟩)
    have h := hdec (Pi.single o 1)
    rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_single, laurentMonomial_sum_fin_one] at h
    refine ⟨fun k => (b.repr (Pi.single o 1) (.inl k)).toNat, s * b.repr (Pi.single o 1) (.inr 0),
      fun k => ?_, ?_⟩
    · have := hpos _ hmem k
      show 1 ≤ (b.repr (Pi.single o 1) (.inl k)).toNat
      omega
    · rw [h]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [← zpow_natCast, Int.toNat_of_nonneg (hpos _ hmem k).le]
      · rw [zpow_mul, ← hκ]
  have hG : ∀ a, (∀ k, 0 ≤ b.repr a (.inl k)) →
      laurentMonomial u a = (∏ k, xn k ^ (fun k => (b.repr a (.inl k)).toNat) k) * ζ ^ (s * b.repr a (.inr 0)) := by
    intro a ha
    have h := hdec a
    rw [laurentMonomial_sum_fin_one] at h
    rw [h]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (ha k)]
    · rw [zpow_mul, ← hκ]
  have hTd : ∀ a ∈ T, U₀ ^ a none * ∏ i, x i ^ a (some i) =
      (∏ k, xn k ^ (fun k => (b.repr a (.inl k)).toNat) k) * ζ ^ (s * b.repr a (.inr 0)) := by
    intro a haT
    refine (hmon a).symm.trans (hG a ?_)
    intro k
    rcases lt_or_eq_of_le (hmon a ▸ hT a haT) with hl | he1
    · exact (hpos a (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨haT, hmon a ▸ hl⟩)) k).le
    · rw [hker a (hmon a ▸ he1) k]
  have hse : κv none = s * (e : ℤ) := by
    have h : s * κv none = (e : ℤ) := hvsn
    rw [← h, ← mul_assoc, hs2, one_mul]
  refine ⟨e, ζ, xn, ⟨i, hei, hi1⟩, hζ1, ⟨ν, hζform⟩, hVI, hlt, fun k => ⟨fun i => b (.inl k) (some i),
    b (.inl k) none, by show laurentMonomial u _ = _; rw [hmon, mul_comm]⟩, fun i => ?_, hD none, fun a ha => ⟨_, _, hTd a ha⟩,
    fun a k => (b.repr a (.inl k)).toNat, fun a => s * b.repr a (.inr 0), hTd, fun a _ a' _ h => ?_,
    funext fun k => by simp, by simp⟩
  · obtain ⟨A, B, -, h⟩ := hD (some i)
    exact ⟨A, B, h⟩
  · rw [← hmon, ← hmon] at h
    have hne : w (laurentMonomial u a') ≠ 0 := by
      rw [hmon, _root_.map_ne_zero]
      exact mul_ne_zero (zpow_ne_zero _ hU0) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx.1 i))
    have h1 : w (laurentMonomial u (a - a')) = 1 := by
      rw [laurentMonomial_sub hu, map_mul, map_inv₀, h, mul_inv_cancel₀ hne]
    refine ⟨funext fun k => ?_, ?_⟩
    · have := hker _ h1 k
      rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at this
      exact congrArg Int.toNat this
    · have h2 := congrFun (hkerdec _ h1) none
      rw [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, map_sub, Finsupp.sub_apply, Pi.sub_apply] at h2
      rw [h2]
      show _ * κv none = _
      rw [hse]; ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.PerronMonomialCoordinates
