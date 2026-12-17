import Mathlib

noncomputable section

namespace LargeCharacteristic

namespace AdicSubst

open MvPowerSeries

section Decomposition

variable {σ R : Type*} [CommRing R]

abbrev varIdeal (σ R : Type*) [CommRing R] : Ideal (MvPowerSeries σ R) :=
  Ideal.span (Set.range (X : σ → MvPowerSeries σ R))

theorem varIdeal_le_ker : varIdeal σ R ≤ RingHom.ker (constantCoeff (σ := σ) (R := R)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp

theorem le_order_of_mem_varIdeal_pow {m : ℕ} {g : MvPowerSeries σ R}
    (hg : g ∈ varIdeal σ R ^ m) : (m : ℕ∞) ≤ g.order := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro a ha b hb
      have h1 : (1 : ℕ∞) ≤ b.order :=
        one_le_order_iff_constCoeff_eq_zero.2 (varIdeal_le_ker hb)
      calc ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ a.order + b.order := add_le_add (ih ha) h1
        _ ≤ (a * b).order := le_order_mul
    · intro x y hx hy
      exact le_trans (le_min hx hy) min_order_le_add

theorem coeff_eq_zero_of_mem_varIdeal_pow {m : ℕ} {g : MvPowerSeries σ R}
    (hg : g ∈ varIdeal σ R ^ m) {e : σ →₀ ℕ} (he : e.degree < m) : coeff e g = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) (le_order_of_mem_varIdeal_pow hg))

theorem mem_varIdeal_pow_of_coeff [Finite σ] :
    ∀ (D : ℕ) (g : MvPowerSeries σ R), (∀ e : σ →₀ ℕ, e.degree < D → coeff e g = 0) →
      g ∈ varIdeal σ R ^ D := by
  classical
  intro D
  induction D with
  | zero => intro g _; simp
  | succ D ih =>
    intro g hg
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · have : g = 0 := by
        ext e
        have he : e = 0 := Subsingleton.elim _ _
        subst he
        simpa using hg 0 (by simp)
      rw [this]
      exact Ideal.zero_mem _
    · have := Fintype.ofFinite σ
      let ch : (σ →₀ ℕ) → σ := fun e => Classical.epsilon fun i => e i ≠ 0
      have hch : ∀ e : σ →₀ ℕ, e ≠ 0 → e (ch e) ≠ 0 := by
        intro e he
        obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
          by_contra h
          push Not at h
          exact he (Finsupp.ext h)
        exact Classical.epsilon_spec (p := fun i => e i ≠ 0) ⟨i, hi⟩
      let gi : σ → MvPowerSeries σ R := fun i c =>
        if ch (c + Finsupp.single i 1) = i then coeff (c + Finsupp.single i 1) g else 0
      have hgi : ∀ i c, coeff c (gi i) =
          if ch (c + Finsupp.single i 1) = i then coeff (c + Finsupp.single i 1) g else 0 :=
        fun _ _ => rfl
      have hterm : ∀ i e, coeff e (X i * gi i) = if ch e = i then coeff e g else 0 := by
        intro i e
        rw [X, coeff_monomial_mul, one_mul]
        split_ifs with h1 h2 h2
        · rw [hgi, tsub_add_cancel_of_le h1, if_pos h2]
        · rw [hgi, tsub_add_cancel_of_le h1, if_neg h2]
        · by_cases he : e = 0
          · subst he
            exact (hg 0 (by simp)).symm
          · exfalso
            have := hch e he
            rw [h2] at this
            exact h1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 this))
        · rfl
      have hsum : g = ∑ i, X i * gi i := by
        ext e
        rw [map_sum]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      rw [hsum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [pow_succ']
      refine Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ fun c hc => ?_)
      rw [hgi]
      split_ifs
      · apply hg
        rw [map_add, Finsupp.degree_single]
        omega
      · rfl

theorem sub_truncTotal_mem [Finite σ] (D : ℕ) (g : MvPowerSeries σ R) :
    g - (truncTotal D g : MvPowerSeries σ R) ∈ varIdeal σ R ^ D := by
  refine mem_varIdeal_pow_of_coeff D _ fun e he => ?_
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ he, sub_self]

theorem mem_varIdeal_of_constantCoeff [Finite σ] {g : MvPowerSeries σ R}
    (hg : constantCoeff g = 0) : g ∈ varIdeal σ R := by
  have := mem_varIdeal_pow_of_coeff 1 g fun e he => by
    have : e = 0 := by
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at he
      exact he
    subst this
    simpa using hg
  simpa using this

end Decomposition

section Uniqueness

variable {σ τ A S : Type*} [Finite σ] [Finite τ] [CommRing A] [CommRing S]

theorem ringHom_eq_of_isNilpotent (φ ψ : MvPowerSeries σ A →+* MvPowerSeries τ S)
    (hC : ∀ a, φ (C a) = ψ (C a)) (hX : ∀ i, φ (X i) = ψ (X i))
    (hnil : ∀ i, IsNilpotent (constantCoeff (φ (X i)))) : φ = ψ := by
  classical
  have hpoly : φ.comp (MvPolynomial.coeToMvPowerSeries.ringHom) =
      ψ.comp (MvPolynomial.coeToMvPowerSeries.ringHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hC]
    · intro i
      simp [hX]
  let J : Ideal (MvPowerSeries τ S) :=
    Ideal.span (Set.range fun i => C (constantCoeff (φ (X i))))
  obtain ⟨M, hM⟩ : IsNilpotent J := by
    have hfg : J.FG := Submodule.fg_span (Set.finite_range _)
    refine hfg.isNilpotent_iff_le_nilradical.2 ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hnil i).map C
  have hmem : ∀ χ : MvPowerSeries σ A →+* MvPowerSeries τ S,
      (∀ i, χ (X i) = φ (X i)) → ∀ i, χ (X i) ∈ J ⊔ varIdeal τ S := by
    intro χ hχ i
    rw [hχ]
    have : φ (X i) = C (constantCoeff (φ (X i))) + (φ (X i) - C (constantCoeff (φ (X i)))) := by
      ring
    rw [this]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
      (Ideal.mem_sup_right (mem_varIdeal_of_constantCoeff ?_))
    simp
  ext g e
  let D := M + (e.degree + 1)
  have htail := sub_truncTotal_mem D g
  have hzero : ∀ χ : MvPowerSeries σ A →+* MvPowerSeries τ S, (∀ i, χ (X i) = φ (X i)) →
      coeff e (χ (g - (truncTotal D g : MvPowerSeries σ A))) = 0 := by
    intro χ hχ
    have h1 : χ (g - (truncTotal D g : MvPowerSeries σ A)) ∈ (J ⊔ varIdeal τ S) ^ D := by
      have : Ideal.map χ (varIdeal σ A ^ D) ≤ (J ⊔ varIdeal τ S) ^ D := by
        rw [Ideal.map_pow]
        apply Ideal.pow_right_mono
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact hmem χ hχ i
      exact this (Ideal.mem_map_of_mem χ htail)
    have h2 : (J ⊔ varIdeal τ S) ^ D ≤ varIdeal τ S ^ (e.degree + 1) := by
      calc (J ⊔ varIdeal τ S) ^ D ≤ J ^ M ⊔ varIdeal τ S ^ (e.degree + 1) :=
            Ideal.sup_pow_add_le_pow_sup_pow
        _ = varIdeal τ S ^ (e.degree + 1) := by
            rw [show J ^ M = ⊥ from hM, bot_sup_eq]
    exact coeff_eq_zero_of_mem_varIdeal_pow (h2 h1) (Nat.lt_succ_self _)
  have hsplit : ∀ χ : MvPowerSeries σ A →+* MvPowerSeries τ S, χ g =
      χ (truncTotal D g : MvPowerSeries σ A) + χ (g - (truncTotal D g : MvPowerSeries σ A)) := by
    intro χ
    rw [← map_add, add_sub_cancel]
  have hP : φ (truncTotal D g : MvPowerSeries σ A) = ψ (truncTotal D g : MvPowerSeries σ A) :=
    RingHom.congr_fun hpoly (truncTotal D g)
  rw [hsplit φ, hsplit ψ, map_add, map_add, hP, hzero φ (fun _ => rfl),
    hzero ψ (fun i => (hX i).symm)]

end Uniqueness

section Limit

variable {τ R : Type*} [CommRing R] (I : Ideal R)

abbrev redPow (j : ℕ) : MvPowerSeries τ R →+* MvPowerSeries τ (R ⧸ I ^ j) :=
  MvPowerSeries.map (Ideal.Quotient.mk (I ^ j))

theorem mem_pow_smul_top_iff {x : R} {j : ℕ} : x ∈ (I ^ j • ⊤ : Submodule R R) ↔ x ∈ I ^ j := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem eq_of_redPow_eq [IsHausdorff I R] {f g : MvPowerSeries τ R}
    (h : ∀ j, redPow I j f = redPow I j g) : f = g := by
  ext e
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := I) ‹_› _ fun j => ?_
  have := congrArg (coeff e) (h j)
  simp only [redPow, coeff_map] at this
  rw [SModEq.zero, mem_pow_smul_top_iff]
  exact Ideal.Quotient.eq.1 this

theorem exists_redPow_eq [IsPrecomplete I R] (s : ∀ j, MvPowerSeries τ (R ⧸ I ^ j))
    (hs : ∀ j m (h : j ≤ m),
      MvPowerSeries.map (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)) (s m) = s j) :
    ∃ F : MvPowerSeries τ R, ∀ j, redPow I j F = s j := by
  classical
  have hlim : ∀ e : τ →₀ ℕ, ∃ L : R, ∀ j, Ideal.Quotient.mk (I ^ j) L = coeff e (s j) := by
    intro e
    let f : ℕ → R := fun j => (Ideal.Quotient.mk_surjective (coeff e (s j))).choose
    have hf : ∀ j, Ideal.Quotient.mk (I ^ j) (f j) = coeff e (s j) := fun j =>
      (Ideal.Quotient.mk_surjective (coeff e (s j))).choose_spec
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) ‹_› (f := f) (fun {m n} hmn => by
      rw [SModEq.sub_mem, mem_pow_smul_top_iff, ← Ideal.Quotient.eq, hf m]
      have h1 := congrArg (coeff e) (hs m n hmn)
      rw [coeff_map, ← hf n, Ideal.Quotient.factor_mk] at h1
      exact h1.symm)
    refine ⟨L, fun j => ?_⟩
    have := hL j
    rw [SModEq.sub_mem, mem_pow_smul_top_iff, ← Ideal.Quotient.eq, hf j] at this
    exact this.symm
  choose L hL using hlim
  refine ⟨(fun e => L e : MvPowerSeries τ R), fun j => ?_⟩
  ext e
  simp only [redPow]
  exact hL e j

end Limit

section Complete

variable {σ τ A R : Type*} [Finite σ] [Finite τ] [CommRing A] [CommRing R] (I : Ideal R)

theorem ringHom_eq_of_isHausdorff [IsHausdorff I R] (φ ψ : MvPowerSeries σ A →+* MvPowerSeries τ R)
    (hC : ∀ a, φ (C a) = ψ (C a)) (hX : ∀ i, φ (X i) = ψ (X i))
    (ha : ∀ i, ∃ N : ℕ, constantCoeff (φ (X i)) ^ N ∈ I) : φ = ψ := by
  ext1 g
  refine eq_of_redPow_eq I fun j => ?_
  have := ringHom_eq_of_isNilpotent ((redPow I j).comp φ) ((redPow I j).comp ψ)
    (fun a => by simp only [RingHom.comp_apply, hC]) (fun i => by simp only [RingHom.comp_apply, hX])
    (fun i => by
      obtain ⟨N, hN⟩ := ha i
      refine ⟨N * j, ?_⟩
      rw [RingHom.comp_apply, redPow, constantCoeff_map, ← map_pow, pow_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hN j)
  exact RingHom.congr_fun this g

theorem exists_ringHom [Algebra A R] [IsAdicComplete I R] (a : σ → MvPowerSeries τ R)
    (ha : ∀ i, ∃ N : ℕ, constantCoeff (a i) ^ N ∈ I) :
    ∃ Φ : MvPowerSeries σ A →+* MvPowerSeries τ R,
      (∀ r, Φ (C r) = C (algebraMap A R r)) ∧ ∀ i, Φ (X i) = a i := by
  classical
  have hnil : ∀ j i, IsNilpotent (constantCoeff (redPow I j (a i))) := by
    intro j i
    obtain ⟨N, hN⟩ := ha i
    refine ⟨N * j, ?_⟩
    rw [redPow, constantCoeff_map, ← map_pow, pow_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hN j
  have hsub : ∀ j, HasSubst (fun i => redPow I j (a i)) := fun j =>
    hasSubst_of_constantCoeff_nilpotent (hnil j)
  let s : ∀ j, MvPowerSeries σ A →+* MvPowerSeries τ (R ⧸ I ^ j) := fun j =>
    (substAlgHom (hsub j)).toRingHom
  have hsC : ∀ j r, s j (C r) = C (Ideal.Quotient.mk (I ^ j) (algebraMap A R r)) := by
    intro j r
    have h1 : (C r : MvPowerSeries σ A) = algebraMap A (MvPowerSeries σ A) r := rfl
    simp only [s, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
    rw [MvPowerSeries.algebraMap_apply, Ideal.Quotient.mk_algebraMap]
  have hsX : ∀ j i, s j (X i) = redPow I j (a i) := by
    intro j i
    simp only [s, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_X]
  have hcompat : ∀ j m (h : j ≤ m),
      (MvPowerSeries.map (Ideal.Quotient.factor (Ideal.pow_le_pow_right h))).comp (s m) = s j := by
    intro j m h
    apply ringHom_eq_of_isNilpotent
    · intro r
      rw [RingHom.comp_apply, hsC, hsC, map_C, Ideal.Quotient.factor_mk]
    · intro i
      rw [RingHom.comp_apply, hsX, hsX]
      ext e
      simp [redPow, coeff_map]
    · intro i
      rw [RingHom.comp_apply, hsX, constantCoeff_map]
      exact (hnil m i).map _
  have hex : ∀ g, ∃ F : MvPowerSeries τ R, ∀ j, redPow I j F = s j g := fun g =>
    exists_redPow_eq I (fun j => s j g) fun j m h => RingHom.congr_fun (hcompat j m h) g
  choose F hF using hex
  have hred : ∀ j, (redPow I j).comp
      { toFun := F
        map_one' := eq_of_redPow_eq I fun j => by rw [hF, map_one, map_one]
        map_mul' := fun g h => eq_of_redPow_eq I fun j => by rw [hF, map_mul, map_mul, hF, hF]
        map_zero' := eq_of_redPow_eq I fun j => by rw [hF, map_zero, map_zero]
        map_add' := fun g h => eq_of_redPow_eq I fun j => by rw [hF, map_add, map_add, hF, hF] } =
      s j := fun j => RingHom.ext fun g => hF g j
  refine ⟨{ toFun := F
            map_one' := eq_of_redPow_eq I fun j => by rw [hF, map_one, map_one]
            map_mul' := fun g h => eq_of_redPow_eq I fun j => by
              rw [hF, map_mul, map_mul, hF, hF]
            map_zero' := eq_of_redPow_eq I fun j => by rw [hF, map_zero, map_zero]
            map_add' := fun g h => eq_of_redPow_eq I fun j => by
              rw [hF, map_add, map_add, hF, hF] }, fun r => ?_, fun i => ?_⟩
  · refine eq_of_redPow_eq I fun j => ?_
    rw [← RingHom.comp_apply, hred j, hsC, redPow, map_C]
  · refine eq_of_redPow_eq I fun j => ?_
    rw [← RingHom.comp_apply, hred j, hsX]

end Complete

end AdicSubst

end LargeCharacteristic

end
