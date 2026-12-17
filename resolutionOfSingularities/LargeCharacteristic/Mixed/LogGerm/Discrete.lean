import LargeCharacteristic.Mixed.ValuativeLevel
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.CompleteCatenary
import LargeCharacteristic.Excellent.FiniteTypeStable

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DiscreteCore

variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]

private theorem discrete_pow_eq_of_isIntegral {K : Type*} [Field K] [Algebra B K] {x : K}
    (hx0 : x ≠ 0) (s : B) (h : IsIntegral B (algebraMap B K s * x)) :
    ∃ m : ℕ, ∃ c ∈ Algebra.adjoin B {x⁻¹}, algebraMap B K s ^ m = x⁻¹ * c := by
  obtain ⟨p, hp, he⟩ := h
  set m := p.natDegree
  let φ : B →+* K := algebraMap B K
  have hxi : x⁻¹ ∈ Algebra.adjoin B {x⁻¹} := Algebra.subset_adjoin (Set.mem_singleton _)
  have hφ : ∀ a : B, φ a ∈ Algebra.adjoin B {x⁻¹} := fun a =>
    Subalgebra.algebraMap_mem (Algebra.adjoin B {x⁻¹}) a
  refine ⟨m, -∑ i ∈ Finset.range m, φ (p.coeff i) * φ s ^ i * x⁻¹ ^ (m - 1 - i), ?_, ?_⟩
  · refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (hφ _) (Subalgebra.pow_mem _ (hφ s) _))
      (Subalgebra.pow_mem _ hxi _))
  · rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one,
      one_mul] at he
    have h2 : ∀ i ∈ Finset.range m, φ (p.coeff i) * (φ s * x) ^ i * x⁻¹ ^ m =
        x⁻¹ * (φ (p.coeff i) * φ s ^ i * x⁻¹ ^ (m - 1 - i)) := by
      intro i hi
      have hi' : i < m := Finset.mem_range.1 hi
      have e1 : x⁻¹ ^ m = x⁻¹ ^ i * x⁻¹ * x⁻¹ ^ (m - 1 - i) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      rw [e1]
      calc φ (p.coeff i) * (φ s * x) ^ i * (x⁻¹ ^ i * x⁻¹ * x⁻¹ ^ (m - 1 - i))
          = φ (p.coeff i) * φ s ^ i * (x * x⁻¹) ^ i * x⁻¹ * x⁻¹ ^ (m - 1 - i) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hx0, one_pow]; ring
    have h3 := congrArg (· * x⁻¹ ^ m) he
    simp only [add_mul, zero_mul, Finset.sum_mul] at h3
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, mul_pow, mul_assoc, ← mul_pow x,
      mul_inv_cancel₀ hx0, one_pow, mul_one] at h3
    linear_combination h3

private theorem discrete_height_one (hB : IsUniversallyCatenaryRing B) {x : FractionRing B}
    (hx : ¬ IsIntegral B x) {τ : B} (hτ : τ ≠ 0) {p : ℕ} {b : B}
    (hτx : algebraMap B (FractionRing B) τ ^ p * x = algebraMap B (FractionRing B) b) :
    ∃ (Q : Ideal B) (_ : Q.IsPrime), Q ∈ (Ideal.span {τ}).minimalPrimes ∧
      ¬ IsIntegral (Localization.AtPrime Q) x := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; exact hx isIntegral_zero
  let C : Subalgebra B (FractionRing B) := Algebra.adjoin B {x⁻¹}
  have hCfg : C.FG := ⟨{x⁻¹}, by simp [C]⟩
  have hCn : IsNoetherianRing C := isNoetherianRing_of_fg hCfg
  have hxC : x⁻¹ ∈ C := Algebra.subset_adjoin rfl
  let t : C := ⟨x⁻¹, hxC⟩
  have ht : ¬ IsUnit t := by
    rintro ⟨u, hu⟩
    have h1 : ((u⁻¹ : Cˣ) : C) * t = 1 := by rw [← hu]; exact u.inv_mul
    have hv : (((u⁻¹ : Cˣ) : C) : FractionRing B) = x := by
      have h2 := congrArg Subtype.val h1
      have h3 : (((u⁻¹ : Cˣ) : C) : FractionRing B) * x⁻¹ = 1 := h2
      field_simp at h3
      exact h3
    have hmem : x ∈ C := by rw [← hv]; exact ((u⁻¹ : Cˣ) : C).2
    have hint : IsIntegral C x := by
      have := isIntegral_algebraMap (R := C) (A := FractionRing B) (x := ⟨x, hmem⟩)
      simpa using this
    exact hx (isIntegral_of_isIntegral_adjoin_of_mul_eq_one x x⁻¹ (inv_mul_cancel₀ hx0) hint)
  have hspan : Ideal.span {t} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨Q', hQ'⟩ := Ideal.nonempty_minimalPrimes hspan
  have hQ'p : Q'.IsPrime := hQ'.1.1
  have htQ' : t ∈ Q' := hQ'.1.2 (Ideal.mem_span_singleton_self t)
  have hQ'1 : Q'.height = 1 := by
    have hle : Q'.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q' hQ'
    have hne : Q'.height ≠ 0 := by
      rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro h
      rw [h] at htQ'
      have : t = 0 := by simpa using htQ'
      exact inv_ne_zero hx0 (congrArg Subtype.val this)
    exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)
  set Q : Ideal B := Q'.comap (algebraMap B C) with hQdef
  have hQp : Q.IsPrime := Ideal.IsPrime.comap _
  have : Q'.LiesOver Q := ⟨rfl⟩
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).2
    fun a b h => IsFractionRing.injective B (FractionRing B) (congrArg Subtype.val h)
  have : Algebra.FiniteType B C := (Subalgebra.fg_iff_finiteType C).1 hCfg
  have hdf := logDimensionFormula (A := B) (B := C) hB Q Q'
  have halg1 : Algebra.IsAlgebraic B C := by
    have : Algebra.IsAlgebraic B (FractionRing B) := IsFractionRing.comap_isAlgebraic_iff.mpr
      (inferInstance : Algebra.IsAlgebraic (FractionRing B) (FractionRing B))
    refine ⟨fun c => ?_⟩
    exact (isAlgebraic_algHom_iff C.val Subtype.val_injective).1
      (Algebra.IsAlgebraic.isAlgebraic (c : FractionRing B))
  have hsurj : ∀ c : C, ∃ b : B, c - algebraMap B C b ∈ Q' := by
    intro c
    obtain ⟨c, hc⟩ := c
    induction hc using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨0, by simpa using htQ'⟩
    | algebraMap r =>
      exact ⟨r, by convert Q'.zero_mem using 1; exact sub_eq_zero.2 (Subtype.ext rfl)⟩
    | add y1 y2 hy1 hy2 ih1 ih2 =>
      obtain ⟨b1, h1⟩ := ih1
      obtain ⟨b2, h2⟩ := ih2
      refine ⟨b1 + b2, ?_⟩
      have e : (⟨y1 + y2, add_mem hy1 hy2⟩ : C) - algebraMap B C (b1 + b2) =
          ((⟨y1, hy1⟩ : C) - algebraMap B C b1) + ((⟨y2, hy2⟩ : C) - algebraMap B C b2) := by
        rw [map_add]
        apply Subtype.ext
        simp only [AddSubgroupClass.coe_sub, Subalgebra.coe_add]
        ring
      rw [e]
      exact Q'.add_mem h1 h2
    | mul y1 y2 hy1 hy2 ih1 ih2 =>
      obtain ⟨b1, h1⟩ := ih1
      obtain ⟨b2, h2⟩ := ih2
      refine ⟨b1 * b2, ?_⟩
      have e : (⟨y1 * y2, mul_mem hy1 hy2⟩ : C) - algebraMap B C (b1 * b2) =
          ((⟨y1, hy1⟩ : C) - algebraMap B C b1) * (⟨y2, hy2⟩ : C) +
            algebraMap B C b1 * ((⟨y2, hy2⟩ : C) - algebraMap B C b2) := by
        rw [map_mul]
        apply Subtype.ext
        simp only [AddSubgroupClass.coe_sub, Subalgebra.coe_add,
          Subalgebra.coe_mul]
        ring
      rw [e]
      exact Q'.add_mem (Q'.mul_mem_right _ h1) (Q'.mul_mem_left _ h2)
  have halg2 : Algebra.IsAlgebraic (B ⧸ Q) (C ⧸ Q') := by
    have : Nontrivial (B ⧸ Q) := inferInstance
    have hs : Function.Surjective (Algebra.ofId (B ⧸ Q) (C ⧸ Q')) := by
      intro c
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨b, hb⟩ := hsurj c
      refine ⟨Ideal.Quotient.mk Q b, ?_⟩
      rw [Algebra.ofId_apply, Ideal.Quotient.algebraMap_mk_of_liesOver,
        Ideal.Quotient.eq]
      rw [← neg_mem_iff, neg_sub]
      exact hb
    have : Algebra.IsIntegral (B ⧸ Q) (C ⧸ Q') := Algebra.IsIntegral.of_surjective _ hs
    exact Algebra.IsIntegral.isAlgebraic
  rw [trdeg_eq_zero, trdeg_eq_zero] at hdf
  simp only [map_zero, add_zero] at hdf
  have hQ1 : Q.height = 1 := hdf ▸ hQ'1
  have hτQ : τ ∈ Q := by
    have e : algebraMap B C (τ ^ p) = t * algebraMap B C b := by
      apply Subtype.ext
      show algebraMap B (FractionRing B) (τ ^ p) = x⁻¹ * algebraMap B (FractionRing B) b
      rw [map_pow, ← hτx]
      field_simp
    have : τ ^ p ∈ Q := by
      rw [hQdef, Ideal.mem_comap, e]
      exact Q'.mul_mem_right _ htQ'
    exact hQp.mem_of_pow_mem p this
  refine ⟨Q, hQp, ?_, ?_⟩
  · have : Q.FiniteHeight := ⟨Or.inr (by rw [hQ1]; exact ENat.one_ne_top)⟩
    refine Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem _).2 hτQ) ?_
    rw [hQ1]
    exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hτ)
  · intro hint
    obtain ⟨⟨s, hs⟩, hsi⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization Q.primeCompl x hint
    have hsi' : IsIntegral B (algebraMap B (FractionRing B) s * x) := by
      rwa [Submonoid.smul_def, Algebra.smul_def] at hsi
    obtain ⟨m, c, hc, hm⟩ := discrete_pow_eq_of_isIntegral hx0 s hsi'
    have e : algebraMap B C (s ^ m) = t * ⟨c, hc⟩ := by
      apply Subtype.ext
      show algebraMap B (FractionRing B) (s ^ m) = x⁻¹ * c
      rw [map_pow, hm]
    have : s ^ m ∈ Q := by
      rw [hQdef, Ideal.mem_comap, e]
      exact Q'.mul_mem_right _ htQ'
    exact hs (hQp.mem_of_pow_mem m this)

private theorem discrete_length_ne_top {τ : B} (hτ : τ ≠ 0) (Q : Ideal B) [Q.IsPrime]
    (hQ : Q ∈ (Ideal.span {τ}).minimalPrimes) :
    ringKrullDim (Localization.AtPrime Q) = 1 ∧
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ Ideal.span {algebraMap B (Localization.AtPrime Q) τ}) ≠ ⊤ := by
  have hQ1 : Q.height = 1 := by
    have hle := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ
    have hne : Q.height ≠ 0 := by
      rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro h
      have : τ ∈ Q := hQ.1.2 (Ideal.mem_span_singleton_self τ)
      rw [h, Ideal.mem_bot] at this
      exact hτ this
    exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)
  have hdim : ringKrullDim (Localization.AtPrime Q) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q), hQ1]
    rfl
  refine ⟨hdim, ?_⟩
  have hτ' : algebraMap B (Localization.AtPrime Q) τ ≠ 0 := by
    intro h
    exact hτ (IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors
      (by rw [h, map_zero]))
  have hnz : algebraMap B (Localization.AtPrime Q) τ ∈ nonZeroDivisors (Localization.AtPrime Q) :=
    mem_nonZeroDivisors_of_ne_zero hτ'
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
  rw [hdim] at h1
  have h0 : Ring.KrullDimLE 0
      (Localization.AtPrime Q ⧸ Ideal.span {algebraMap B (Localization.AtPrime Q) τ}) := by
    rw [Ring.krullDimLE_iff]
    generalize ringKrullDim (Localization.AtPrime Q ⧸
      Ideal.span {algebraMap B (Localization.AtPrime Q) τ}) = d at h1 ⊢
    induction d using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe e =>
      induction e using ENat.recTopCoe with
      | top =>
        norm_cast at h1
      | coe n =>
        norm_cast at h1 ⊢
        omega
  have : IsArtinianRing
      (Localization.AtPrime Q ⧸ Ideal.span {algebraMap B (Localization.AtPrime Q) τ}) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.2 ⟨inferInstance, h0⟩
  rw [Module.length_eq_of_surjective (R := Localization.AtPrime Q ⧸
    Ideal.span {algebraMap B (Localization.AtPrime Q) τ})
    (by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)]
  exact Module.length_ne_top

private theorem discrete_ratio {γ c : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (ℓ : ℕ)
    (hF : ∀ F : Finset ℝ, (∀ f ∈ F, 0 ≤ f ∧ f < c ∧ ∃ j k : ℕ, f = j * γ - k * c) →
      F.card ≤ ℓ) : ∃ j : ℕ, γ = j / ℓ.factorial * c := by
  classical
  let k : ℕ → ℕ := fun j => ⌊j * γ / c⌋₊
  let e : ℕ → ℝ := fun j => j * γ - k j * c
  have he : ∀ j, 0 ≤ e j ∧ e j < c := by
    intro j
    have h0 : 0 ≤ j * γ / c := div_nonneg (mul_nonneg (Nat.cast_nonneg j) hγ) hc.le
    have h1 : (k j : ℝ) ≤ j * γ / c := Nat.floor_le h0
    have h2 : j * γ / c < k j + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hc] at h1
    rw [div_lt_iff₀ hc] at h2
    constructor <;> simp only [e] <;> linarith
  set F := (Finset.range (ℓ + 1)).image e
  have hcard : F.card ≤ ℓ := hF F fun f hf => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hf
    exact ⟨(he j).1, (he j).2, j, k j, rfl⟩
  obtain ⟨j1, hj1, j2, hj2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (ℓ + 1)) (t := F) (f := e) (by rw [Finset.card_range]; omega)
    (fun j hj => Finset.mem_image_of_mem e hj)
  rw [Finset.mem_range] at hj1 hj2
  have key : ∃ d m : ℕ, 0 < d ∧ d ≤ ℓ ∧ (d : ℝ) * γ = m * c := by
    have hsym : ∀ a b : ℕ, a < b → b < ℓ + 1 → e a = e b →
        ∃ d m : ℕ, 0 < d ∧ d ≤ ℓ ∧ (d : ℝ) * γ = m * c := by
      intro a b hab hb hab'
      simp only [e] at hab'
      have hka : (k a : ℝ) ≤ k b := by
        have : ((k b : ℝ) - k a) * c = (b - a) * γ := by linarith
        have hba : (0 : ℝ) ≤ (b - a) * γ :=
          mul_nonneg (by have : (a : ℝ) < b := by exact_mod_cast hab
                         linarith) hγ
        by_contra hlt
        push Not at hlt
        have : ((k b : ℝ) - k a) * c < 0 := mul_neg_of_neg_of_pos (by linarith) hc
        linarith
      have hka' : k a ≤ k b := by exact_mod_cast hka
      refine ⟨b - a, k b - k a, by omega, by omega, ?_⟩
      push_cast [Nat.cast_sub hab.le, Nat.cast_sub hka']
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact hsym j1 j2 h hj2 heq
    · exact hsym j2 j1 h hj1 heq.symm
  obtain ⟨d, m, hd0, hdl, hdm⟩ := key
  have hdvd : d ∣ ℓ.factorial := Nat.dvd_factorial hd0 hdl
  refine ⟨ℓ.factorial / d * m, ?_⟩
  have hf : (ℓ.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos ℓ).ne'
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  push_cast [Nat.cast_div hdvd hd]
  field_simp
  linear_combination hdm

private theorem discrete_card_le_length {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (w : RealValuation K) (V : Subalgebra A K) (hV : ∀ y : K, y ∈ V ↔ 0 ≤ w y) (τ : A) {c : ℝ}
    (hc : w (algebraMap A K τ) = c) (F : Finset ℝ)
    (hF : ∀ f ∈ F, 0 ≤ f ∧ f < c ∧ ∃ y : K, w y = f) :
    (F.card : ℕ∞) ≤ Module.length A (V ⧸ Ideal.span {algebraMap A V τ}) := by
  classical
  set I : Ideal V := Ideal.span {algebraMap A V τ} with hIdef
  have hI : ∀ y ∈ I, ((c : ℝ) : WithTop ℝ) ≤ w (y : K) := by
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    have ha : 0 ≤ w (a : K) := (hV _).1 a.2
    rw [Subalgebra.coe_mul, w.map_mul]
    have : ((algebraMap A V τ : V) : K) = algebraMap A K τ := rfl
    rw [this, hc]
    simpa using add_le_add ha (le_refl ((c : ℝ) : WithTop ℝ))
  let N : ℝ → Submodule A (V ⧸ I) := fun β =>
    { carrier := {q | ∃ y : V, ((β : ℝ) : WithTop ℝ) ≤ w (y : K) ∧ Ideal.Quotient.mk I y = q}
      add_mem' := by
        rintro _ _ ⟨y1, h1, rfl⟩ ⟨y2, h2, rfl⟩
        refine ⟨y1 + y2, ?_, map_add _ _ _⟩
        rw [Subalgebra.coe_add]
        exact le_trans (le_min h1 h2) (w.map_add _ _)
      zero_mem' := ⟨0, by simp, map_zero _⟩
      smul_mem' := by
        rintro a _ ⟨y, h, rfl⟩
        refine ⟨algebraMap A V a * y, ?_, ?_⟩
        · rw [Subalgebra.coe_mul, w.map_mul]
          have ha : 0 ≤ w ((algebraMap A V a : V) : K) := (hV _).1 (algebraMap A V a).2
          simpa using add_le_add ha h
        · rw [Algebra.smul_def, map_mul, Ideal.Quotient.mk_algebraMap] }
  have hstrict : ∀ β β' : ℝ, β' < β → β ≤ c → 0 ≤ β' → (∃ u : K, w u = β') → N β < N β' := by
    rintro β β' hlt hβc h0 ⟨u, hu⟩
    have huV : u ∈ V := (hV u).2 (by rw [hu]; exact_mod_cast h0)
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨?_, Ideal.Quotient.mk I ⟨u, huV⟩, ⟨⟨u, huV⟩, ?_, rfl⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, le_trans (by exact_mod_cast hlt.le) hy, rfl⟩
    · show _ ≤ w u
      rw [hu]
    · rintro ⟨y, hy, hyu⟩
      rw [Ideal.Quotient.eq] at hyu
      have h1 := hI _ hyu
      have h2 : ((β : ℝ) : WithTop ℝ) ≤ w u := by
        have e : u = (y : K) - ((y - ⟨u, huV⟩ : V) : K) := by simp
        rw [e]
        exact le_trans (le_min hy (le_trans (by exact_mod_cast hβc) h1)) (w.map_sub _ _)
      rw [hu] at h2
      have : β ≤ β' := by exact_mod_cast h2
      linarith
  set m := F.card with hm
  let e := F.orderEmbOfFin hm.symm
  have hemem : ∀ i, e i ∈ F := fun i => Finset.orderEmbOfFin_mem F hm.symm i
  let b : Fin (m + 1) → ℝ := fun i =>
    if h : (i : ℕ) = 0 then c else e ⟨m - i, by have := i.isLt; omega⟩
  have hstep : ∀ i : Fin m, N (b i.castSucc) < N (b i.succ) := by
    intro i
    have hi := i.isLt
    have hs : b i.succ = e ⟨m - (i + 1), by omega⟩ := by
      simp only [b, Fin.val_succ]
      rw [dif_neg (by omega)]
    obtain ⟨h0', hlt', u, hu⟩ := hF _ (hemem ⟨m - (i + 1), by omega⟩)
    rw [hs]
    by_cases h0 : (i : ℕ) = 0
    · have hb : b i.castSucc = c := by
        simp only [b, Fin.val_castSucc]
        rw [dif_pos h0]
      rw [hb]
      exact hstrict _ _ hlt' le_rfl h0' ⟨u, hu⟩
    · have hb : b i.castSucc = e ⟨m - i, by omega⟩ := by
        simp only [b, Fin.val_castSucc]
        rw [dif_neg h0]
      rw [hb]
      refine hstrict _ _ ?_ (hF _ (hemem _)).2.1.le h0' ⟨u, hu⟩
      apply e.strictMono
      rw [Fin.mk_lt_mk]
      omega
  let p : LTSeries (Submodule A (V ⧸ I)) := ⟨m, fun i => N (b i), fun i => hstep i⟩
  have hp := Order.LTSeries.length_le_krullDim p
  rw [← Module.coe_length] at hp
  exact_mod_cast hp

private theorem discrete_core (hB : IsUniversallyCatenaryRing B) {τ : B} (hτ : τ ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∀ x : FractionRing B, ¬ IsIntegral B x → ∀ (p : ℕ) (b : B),
      algebraMap B (FractionRing B) τ ^ p * x = algebraMap B (FractionRing B) b →
      ∃ w : RealValuation (FractionRing B), (∀ a : B, 0 ≤ w (algebraMap B (FractionRing B) a)) ∧
        w x < 0 ∧ ∃ c : ℝ, 0 < c ∧ w (algebraMap B (FractionRing B) τ) = c ∧
          ∀ γ : B, γ ≠ 0 → ∃ j : ℕ,
            w (algebraMap B (FractionRing B) γ) = ((j / L * c : ℝ) : WithTop ℝ) := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {τ})
  let ℓ : Ideal B → ℕ := fun Q => if h : Q.IsPrime then
    (Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ Ideal.span {algebraMap B (Localization.AtPrime Q) τ})).toNat
    else 0
  let ℓmax := ∑ Q ∈ hfin.toFinset, ℓ Q
  refine ⟨ℓmax.factorial, Nat.factorial_pos _, ?_⟩
  intro x hx p b hpb
  obtain ⟨Q, hQp, hQmin, hni⟩ := discrete_height_one hB hx hτ hpb
  obtain ⟨hdim, hlen⟩ := discrete_length_ne_top hτ Q hQmin
  have hℓ : ℓ Q ≤ ℓmax :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset hfin).2 hQmin)
  have hℓQ : (ℓ Q : ℕ∞) = Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ Ideal.span {algebraMap B (Localization.AtPrime Q) τ}) := by
    simp only [ℓ, dif_pos hQp]
    exact ENat.natCast_toNat hlen
  obtain ⟨w, hw0, hwx⟩ := realValuationTest_exists_of_not_isIntegral
    (A := Localization.AtPrime Q) (K := FractionRing B) hni
  have hwB : ∀ a : B, 0 ≤ w (algebraMap B (FractionRing B) a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply B (Localization.AtPrime Q) (FractionRing B)]
    exact hw0 _
  have hφ : ∀ a : B, a ≠ 0 → algebraMap B (FractionRing B) a ≠ 0 := fun a ha h =>
    ha (IsFractionRing.injective B (FractionRing B) (by rw [h, map_zero]))
  have hτ' : algebraMap B (Localization.AtPrime Q) τ ≠ 0 := by
    intro h
    exact hτ (IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors
      (by rw [h, map_zero]))
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff w).2 (hφ τ hτ))
  have hxt : w x ≠ ⊤ := ne_top_of_lt hwx
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hxt
  have hc0 : 0 < c := by
    have h1 := congrArg w hpb
    rw [w.map_mul, w.map_pow, ← hc, ← hs, ← WithTop.coe_nsmul, ← WithTop.coe_add] at h1
    have h2 := hwB b
    rw [← h1] at h2
    have h3 : 0 ≤ p • c + s := by exact_mod_cast h2
    have h4 : s < 0 := by rw [← hs] at hwx; exact_mod_cast hwx
    rw [nsmul_eq_mul] at h3
    by_contra hc0
    push Not at hc0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p) hc0
    linarith
  refine ⟨w, hwB, hwx, c, hc0, hc.symm, fun γ hγ => ?_⟩
  obtain ⟨γ', hγ'⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff w).2 (hφ γ hγ))
  have hγ0 : 0 ≤ γ' := by
    have := hwB γ
    rw [← hγ'] at this
    exact_mod_cast this
  let V : Subalgebra (Localization.AtPrime Q) (FractionRing B) :=
    { carrier := {y | 0 ≤ w y}
      mul_mem' := fun {y1 y2} h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
        rw [w.map_mul]
        exact add_nonneg h1 h2
      one_mem' := by simp
      add_mem' := fun {y1 y2} h1 h2 => le_trans (le_min h1 h2) (w.map_add y1 y2)
      zero_mem' := by simp
      algebraMap_mem' := fun a => hw0 a }
  have hV : ∀ y, y ∈ V ↔ 0 ≤ w y := fun y => Iff.rfl
  have hlenV := logLength_le (A := Localization.AtPrime Q) (K := FractionRing B) hdim V hτ'
  have hcardle : ∀ F : Finset ℝ, (∀ f ∈ F, 0 ≤ f ∧ f < c ∧ ∃ j k : ℕ, f = j * γ' - k * c) →
      F.card ≤ ℓmax := by
    intro F hF
    have h1 := discrete_card_le_length w V hV (algebraMap B (Localization.AtPrime Q) τ) (c := c)
      (by rw [← IsScalarTower.algebraMap_apply]; exact hc.symm) F (by
        intro f hf
        obtain ⟨hf0, hfc, j, k, rfl⟩ := hF f hf
        refine ⟨hf0, hfc, algebraMap B _ γ ^ j * (algebraMap B _ τ ^ k)⁻¹, ?_⟩
        rw [w.map_mul, w.map_pow, AddValuation.map_inv, w.map_pow, ← hγ', ← hc,
          ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
          ← WithTop.coe_add, nsmul_eq_mul, nsmul_eq_mul, sub_eq_add_neg])
    have h2 := h1.trans (hlenV.trans hℓQ.symm.le)
    have h3 : F.card ≤ ℓ Q := by exact_mod_cast h2
    exact h3.trans hℓ
  obtain ⟨j, hj⟩ := discrete_ratio hc0 hγ0 ℓmax hcardle
  exact ⟨j, by rw [← hγ', hj]⟩

end DiscreteCore

section DiscreteRees

open LaurentPolynomial

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] {k : ℕ}

private theorem discrete_rees (hA : IsUniversallyCatenaryRing A) (z : Fin k → A) (n : Fin k → ℕ)
    {g : A} (hg : g ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∀ p q : ℕ, 0 < q → g ^ q ∉ valuativeLevel z (fun i => (n i : ℝ)) p →
      ∃ j : ℕ, (j / L : ℝ) < p / q ∧
        ∀ r : ℝ, (j / L : ℝ) < r → g ∉ valuativeLevel z (fun i => (n i : ℝ)) r := by
  classical
  set R := valuativeReesAlgebra z n with hRdef
  have hRfg : R.FG := Subalgebra.fg_def.2
    ⟨_, (Set.finite_range fun i => C (z i) * T (-(n i : ℤ))).insert (T 1), rfl⟩
  have : IsNoetherianRing R := isNoetherianRing_of_fg hRfg
  have : Algebra.FiniteType A R := (Subalgebra.fg_iff_finiteType R).1 hRfg
  have hR : IsUniversallyCatenaryRing R := Excellent.finiteTypeStable_universallyCatenary hA
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hφi : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hT1mem : (T 1 : A[T;T⁻¹]) ∈ R := Algebra.subset_adjoin (Set.mem_insert _ _)
  let T1 : R := ⟨T 1, hT1mem⟩
  have hT1 : T1 ≠ 0 := by
    intro h
    have h2 : (T 1 : A[T;T⁻¹]) = 0 := congrArg Subtype.val h
    exact (isUnit_T 1).ne_zero h2
  have hφT : φ T1 ≠ 0 := (map_ne_zero_iff φ hφi).2 hT1
  have hAR : Function.Injective (algebraMap A R) := by
    intro a1 a2 h
    have h2 := congrArg (fun f : R => (f : A[T;T⁻¹]).coeff 0) h
    have hc : ∀ a : A, ((algebraMap A R a : R) : A[T;T⁻¹]).coeff 0 = a := by
      intro a
      show (algebraMap A A[T;T⁻¹] a).coeff 0 = a
      rw [← C_eq_algebraMap, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    simpa only [hc] using h2
  have hTpow : ∀ m : ℕ, (T m : A[T;T⁻¹]) ∈ R := by
    intro m
    have := pow_mem hT1mem m
    rwa [T_pow, mul_one] at this
  have hgen : ∀ i, C (z i) * T (-(n i : ℤ)) ∈ R := fun i =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hzi : ∀ i, algebraMap A R (z i) = ⟨_, hgen i⟩ * T1 ^ n i := by
    intro i
    apply Subtype.ext
    show C (z i) = C (z i) * T (-(n i : ℤ)) * T 1 ^ n i
    rw [T_pow, mul_one, mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one]
  obtain ⟨L, hL, hcore⟩ := discrete_core hR hT1
  refine ⟨L, hL, fun p q hq hnot => ?_⟩
  let f : A →+* FractionRing R := φ.comp (algebraMap A R)
  let u : (FractionRing R)ˣ := Units.mk0 (φ T1) hφT
  have hu : ((u⁻¹ : (FractionRing R)ˣ) : FractionRing R) = (φ T1)⁻¹ := by
    simp [u]
  have hψB : ∀ r : R, eval₂ f u (r : A[T;T⁻¹]) = φ r := by
    rintro ⟨r, hr⟩
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, rfl⟩
      · show eval₂ f u (T 1) = φ T1
        rw [eval₂_T, zpow_one]
        rfl
      · show eval₂ f u (C (z i) * T (-(n i : ℤ))) = φ ⟨_, hgen i⟩
        rw [eval₂_C_mul_T_neg_n, hu]
        have h1 := congrArg φ (hzi i)
        rw [map_mul, map_pow] at h1
        show φ (algebraMap A R (z i)) * ((φ T1)⁻¹) ^ n i = _
        rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hφT, one_pow, mul_one]
    | algebraMap a =>
      show eval₂ f u (algebraMap A A[T;T⁻¹] a) = φ (algebraMap A R a)
      rw [← C_eq_algebraMap, eval₂_C]
      rfl
    | add y1 y2 hy1 hy2 ih1 ih2 =>
      show eval₂ f u (y1 + y2) = φ (⟨y1, hy1⟩ + ⟨y2, hy2⟩)
      rw [map_add, RingHom.map_add, ih1, ih2]
    | mul y1 y2 hy1 hy2 ih1 ih2 =>
      show eval₂ f u (y1 * y2) = φ (⟨y1, hy1⟩ * ⟨y2, hy2⟩)
      rw [map_mul, map_mul, ih1, ih2]
  have hpoly : ∀ P : Polynomial A, Polynomial.toLaurent P ∈ R := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P1 P2 h1 h2 => rw [map_add]; exact add_mem h1 h2
    | monomial m a =>
      rw [Polynomial.toLaurent_C_mul_T]
      refine mul_mem ?_ (hTpow m)
      rw [C_eq_algebraMap]
      exact Subalgebra.algebraMap_mem R a
  have hψinj : Function.Injective (eval₂ f u) := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    obtain ⟨N, P, hP⟩ := exists_T_pow F
    have h1 : φ ⟨_, hpoly P⟩ = 0 := by
      rw [← hψB]
      show eval₂ f u (Polynomial.toLaurent P) = 0
      rw [hP, map_mul, hF, zero_mul]
    have h2 : (⟨_, hpoly P⟩ : R) = 0 := (map_eq_zero_iff φ hφi).1 h1
    have h3 : Polynomial.toLaurent P = 0 := congrArg Subtype.val h2
    rw [hP] at h3
    exact (isUnit_T (N : ℤ)).mul_left_eq_zero.1 h3
  let ψ : A[T;T⁻¹] →ₐ[R] FractionRing R :=
    { eval₂ f u with commutes' := fun r => hψB r }
  set x : FractionRing R := f (g ^ q) * (φ T1 ^ p)⁻¹ with hxdef
  have hψx : ψ (C (g ^ q) * T (-(p : ℤ))) = x := by
    show eval₂ f u (C (g ^ q) * T (-(p : ℤ))) = x
    rw [eval₂_C_mul_T_neg_n, hu, inv_pow]
  have hx : ¬ IsIntegral R x := by
    intro h
    apply hnot
    rw [valuativeLevel_iff_isIntegral, ← isIntegral_algHom_iff ψ hψinj, hψx]
    exact h
  have hpb : φ T1 ^ p * x = φ (algebraMap A R (g ^ q)) := by
    rw [hxdef]
    field_simp
    rfl
  obtain ⟨w, hw0, hwx, c, hc0, hc, hγ⟩ := hcore x hx p _ hpb
  have hgR : algebraMap A R g ≠ 0 := fun h => hg (hAR (by rw [h, map_zero]))
  obtain ⟨j, hj⟩ := hγ (algebraMap A R g) hgR
  refine ⟨j, ?_, ?_⟩
  ·
    have hxt : w x ≠ ⊤ := ne_top_of_lt hwx
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hxt
    have h1 := congrArg w hpb
    rw [w.map_mul, w.map_pow, hc, ← hs, map_pow, map_pow, w.map_pow, hj, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, ← WithTop.coe_add] at h1
    have h2 : p • c + s = q • ((j : ℝ) / L * c) := by exact_mod_cast h1
    have h3 : s < 0 := by rw [← hs] at hwx; exact_mod_cast hwx
    rw [nsmul_eq_mul, nsmul_eq_mul] at h2
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [lt_div_iff₀ hq']
    by_contra hle
    push Not at hle
    have : (p : ℝ) * c ≤ (j / L * q) * c := mul_le_mul_of_nonneg_right hle hc0.le
    nlinarith
  · intro r hr hmem
    let v : RealValuation A := w.comap f
    have hv : ∀ a, v a = w (f a) := fun a => rfl
    have hfinj : Function.Injective f := hφi.comp hAR
    have hsupp : v.supp = ⊥ := by
      ext a
      rw [AddValuation.mem_supp_iff, hv, AddValuation.top_iff, Ideal.mem_bot]
      exact ⟨fun h => hfinj (by rw [map_zero]; exact h), fun h => by rw [h, map_zero]⟩
    have hvmin : v.supp ∈ minimalPrimes A := by
      rw [hsupp, IsDomain.minimalPrimes_eq_singleton_bot]
      rfl
    have hv0 : ∀ a : A, 0 ≤ v a := fun a => hw0 _
    have hz : ∀ i, (((n i : ℝ) * c : ℝ) : WithTop ℝ) ≤ v (z i) := by
      intro i
      rw [hv]
      show _ ≤ w (φ (algebraMap A R (z i)))
      rw [hzi i, map_mul, map_pow, w.map_mul, w.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]
      have := hw0 ⟨_, hgen i⟩
      calc (((n i : ℝ) * c : ℝ) : WithTop ℝ) = 0 + (((n i : ℝ) * c : ℝ) : WithTop ℝ) := by
            rw [zero_add]
        _ ≤ _ := add_le_add this le_rfl
    have h1 := hmem v hvmin hv0 c hc0.le hz
    rw [hv] at h1
    have e : f g = φ (algebraMap A R g) := rfl
    rw [e, hj] at h1
    have h2 : r * c ≤ j / L * c := by exact_mod_cast h1
    have h3 : r ≤ j / L := le_of_mul_le_mul_right h2 hc0
    linarith

end DiscreteRees

section DiscreteFinal

open IsLocalRing

private theorem discrete_mem_of_pow_mem {R : Type*} [CommRing R] {s : ℕ} (z : Fin s → R)
    (ω : Fin s → ℝ) {g : R} {a : ℝ} {q : ℕ} (hq : 0 < q)
    (h : g ^ q ∈ valuativeLevel z ω (q * a)) : g ∈ valuativeLevel z ω a := by
  intro v hv h0 r hr hz
  have h1 := h v hv h0 r hr hz
  rw [v.map_pow] at h1
  by_cases ht : v g = ⊤
  · rw [ht]
    exact le_top
  obtain ⟨t, htt⟩ := WithTop.ne_top_iff_exists.1 ht
  rw [← htt, ← WithTop.coe_nsmul, nsmul_eq_mul] at h1
  rw [← htt]
  have h2 : q * a * r ≤ q * t := by exact_mod_cast h1
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h3 : a * r ≤ t := le_of_mul_le_mul_left (by linarith) hq'
  exact_mod_cast h3

private theorem discrete_level_iff_quot {R : Type*} [CommRing R] {s : ℕ} (z : Fin s → R)
    (ω : Fin s → ℝ) (a : ℝ) (g : R) :
    g ∈ valuativeLevel z ω a ↔ ∀ P ∈ minimalPrimes R,
      Ideal.Quotient.mk P g ∈ valuativeLevel (fun i => Ideal.Quotient.mk P (z i)) ω a := by
  constructor
  · intro hg P hPmin v hv h0 r hr hz
    have hPp : P.IsPrime := hPmin.1.1
    have hv0 : v.supp = ⊥ := by
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at hv
      exact hv
    have hsupp : (v.comap (Ideal.Quotient.mk P)).supp = P := by
      ext y
      rw [AddValuation.mem_supp_iff]
      show v (Ideal.Quotient.mk P y) = ⊤ ↔ y ∈ P
      rw [← AddValuation.mem_supp_iff, hv0, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hg (v.comap (Ideal.Quotient.mk P)) (by rw [hsupp]; exact hPmin)
      (fun h => h0 (Ideal.Quotient.mk P h)) r hr hz
  · intro hg v hv h0 r hr hz
    set P := v.supp
    have hPp : P.IsPrime := hv.1.1
    let v' := v.onQuot (le_refl P)
    have hc : ∀ y, v' (Ideal.Quotient.mk P y) = v y := by
      intro y
      show (v'.comap (Ideal.Quotient.mk P)) y = v y
      rw [AddValuation.onQuot_comap_eq]
    have hsupp : v'.supp = ⊥ := by
      ext q
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [AddValuation.mem_supp_iff, hc, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem,
        ← AddValuation.mem_supp_iff]
    have hv'min : v'.supp ∈ minimalPrimes (R ⧸ P) := by
      rw [hsupp, IsDomain.minimalPrimes_eq_singleton_bot]
      rfl
    have h0' : ∀ q : R ⧸ P, 0 ≤ v' q := by
      intro q
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hc]
      exact h0 y
    have := hg P hv v' hv'min h0' r hr (fun i => by rw [hc]; exact hz i)
    rwa [hc] at this

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] {k : ℕ}

private theorem discrete_domain (hA : IsUniversallyCatenaryRing A) (z : Fin k → A)
    (hz : ∀ i, z i ∈ maximalIdeal A) (hz0 : ∀ i, z i ≠ 0) (n : Fin k → ℕ) {g : A} (hg : g ≠ 0) :
    ∃ a : ℚ, 0 ≤ a ∧ ∀ r : ℝ, g ∈ valuativeLevel z (fun i => (n i : ℝ)) r ↔ r ≤ a := by
  classical
  set S : Set ℝ := {r | g ∈ valuativeLevel z (fun i => (n i : ℝ)) r} with hSdef
  have hdown : ∀ r r' : ℝ, r' ≤ r → r ∈ S → r' ∈ S := by
    intro r r' hle hr v hv h0 ρ hρ hzρ
    exact le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right hle hρ))
      (hr v hv h0 ρ hρ hzρ)
  have h0S : (0 : ℝ) ∈ S := by
    intro v _ h0 ρ _ _
    simpa using h0 g
  obtain ⟨v, hvsupp, hv0, hvpos⟩ := logLocal_exists_dominating A
  have hvmin : v.supp ∈ minimalPrimes A := by
    rw [hvsupp, IsDomain.minimalPrimes_eq_singleton_bot]
    rfl
  have hfin : ∀ y : A, y ≠ 0 → v y ≠ ⊤ := by
    intro y hy h
    have : y ∈ v.supp := (AddValuation.mem_supp_iff v y).2 h
    rw [hvsupp, Ideal.mem_bot] at this
    exact hy this
  have hs : ∀ i, ∃ s : ℝ, 0 < s ∧ v (z i) = s := by
    intro i
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hfin _ (hz0 i))
    refine ⟨s, ?_, hs.symm⟩
    have := hvpos _ (hz i)
    rw [← hs] at this
    exact_mod_cast this
  choose s hs0 hsv using hs
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hfin g hg)
  set sig : ℝ := ∑ i, ((n i : ℝ) + 1) / s i with hsigdef
  have hsig0 : 0 ≤ sig := Finset.sum_nonneg fun i _ => div_nonneg (by positivity) (hs0 i).le
  set ρ : ℝ := (1 + sig)⁻¹ with hρdef
  have hρ0 : 0 < ρ := inv_pos.2 (by linarith)
  have hρi : ∀ i, (n i : ℝ) * ρ ≤ s i := by
    intro i
    have hsum : ((n i : ℝ) + 1) / s i ≤ sig := Finset.single_le_sum
      (f := fun j => ((n j : ℝ) + 1) / s j) (fun j _ => div_nonneg (by positivity) (hs0 j).le)
      (Finset.mem_univ i)
    have h1 : (n i : ℝ) + 1 ≤ s i * sig := by
      rwa [div_le_iff₀ (hs0 i), mul_comm] at hsum
    rw [hρdef, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith [hs0 i]
  have hzρ : ∀ i, (((n i : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v (z i) := fun i => by
    rw [hsv i]
    exact_mod_cast hρi i
  have hbdd : BddAbove S := by
    refine ⟨t / ρ, fun r hr => ?_⟩
    have h1 := hr v hvmin hv0 ρ hρ0.le hzρ
    rw [← ht] at h1
    have h2 : r * ρ ≤ t := by exact_mod_cast h1
    rwa [le_div_iff₀ hρ0]
  set a := sSup S with hadef
  have ha0 : 0 ≤ a := le_csSup hbdd h0S
  have haS : a ∈ S := by
    show g ∈ valuativeLevel z (fun i => (n i : ℝ)) a
    rw [valuativeLevel_eq_iInf]
    simp only [Submodule.mem_iInf]
    intro a' ha'
    obtain ⟨b, hb, hab⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ ha'
    exact hdown b a' hab.le hb
  obtain ⟨L, hL, hrees⟩ := discrete_rees hA z n hg
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set m := ⌈(L : ℝ) * a⌉₊ with hmdef
  have ham : a = (m : ℝ) / L := by
    by_cases hm : g ∈ valuativeLevel z (fun i => (n i : ℝ)) ((m : ℝ) / L)
    · have h1 : (m : ℝ) / L ≤ a := le_csSup hbdd hm
      have h2 : (L : ℝ) * a ≤ m := Nat.le_ceil _
      apply le_antisymm _ h1
      rw [le_div_iff₀ hL']
      linarith
    · exfalso
      have hnot : g ^ L ∉ valuativeLevel z (fun i => (n i : ℝ)) (m : ℕ) := by
        intro h
        apply hm
        refine discrete_mem_of_pow_mem z _ hL ?_
        rwa [mul_div_cancel₀ _ hL'.ne']
      obtain ⟨j, hj, hj'⟩ := hrees m L hL hnot
      have h1 : a ≤ (j : ℝ) / L := by
        by_contra h
        push Not at h
        exact hj' a h haS
      have h2 : (L : ℝ) * a ≤ j := by rwa [le_div_iff₀ hL', mul_comm] at h1
      have h3 : m ≤ j := Nat.ceil_le.2 h2
      have h4 : (j : ℝ) < m := by rwa [div_lt_div_iff_of_pos_right hL'] at hj
      have h5 : (m : ℝ) ≤ j := by exact_mod_cast h3
      linarith
  refine ⟨(m : ℚ) / L, by positivity, fun r => ?_⟩
  have e : (((m : ℚ) / L : ℚ) : ℝ) = (m : ℝ) / L := by push_cast; ring
  rw [e, ← ham]
  exact ⟨fun h => le_csSup hbdd h, fun h => hdown a r h haS⟩

end DiscreteFinal

theorem logLevel_discrete {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [IsReduced D] [IsAdicComplete (maximalIdeal D) D] {k : ℕ} (z : Fin k → D)
    (hz : ∀ i, z i ∈ maximalIdeal D) (hzmin : ∀ i, ∀ P ∈ minimalPrimes D, z i ∉ P)
    (n : Fin k → ℕ) {g : D} (hg : g ≠ 0) :
    ∃ a : ℚ, 0 ≤ a ∧ ∀ r : ℝ, g ∈ valuativeLevel z (fun i => (n i : ℝ)) r ↔ r ≤ a := by
  classical
  have hUC := completeCatenary_isUniversallyCatenaryRing D
  have hP : ∀ P : Ideal D, ∃ a : ℚ, P ∈ minimalPrimes D → g ∉ P →
      0 ≤ a ∧ ∀ r : ℝ, Ideal.Quotient.mk P g ∈
        valuativeLevel (fun i => Ideal.Quotient.mk P (z i)) (fun i => (n i : ℝ)) r ↔ r ≤ a := by
    intro P
    by_cases hPg : P ∈ minimalPrimes D ∧ g ∉ P
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hPg⟩
    obtain ⟨hPmin, hgP⟩ := hPg
    have hPp : P.IsPrime := hPmin.1.1
    have hPm : P ≤ maximalIdeal D := IsLocalRing.le_maximalIdeal hPp.ne_top
    have : IsLocalRing (D ⧸ P) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    have hA : IsUniversallyCatenaryRing (D ⧸ P) :=
      Excellent.finiteTypeStable_universallyCatenary hUC
    have hz' : ∀ i, Ideal.Quotient.mk P (z i) ∈ maximalIdeal (D ⧸ P) := by
      intro i
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (D ⧸ P)ˣ) : D ⧸ P)
      have h1 : Ideal.Quotient.mk P (z i * y) = Ideal.Quotient.mk P 1 := by
        rw [map_mul, hy, ← hu, Units.mul_inv, map_one]
      have h2 : z i * y - 1 ∈ P := Ideal.Quotient.eq.1 h1
      have h3 : z i * y - (z i * y - 1) ∈ maximalIdeal D :=
        Ideal.sub_mem _ (Ideal.mul_mem_right y _ (hz i)) (hPm h2)
      rw [sub_sub_cancel] at h3
      exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 h3)
    have hz0 : ∀ i, Ideal.Quotient.mk P (z i) ≠ 0 := fun i h =>
      hzmin i P hPmin (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have hg0 : Ideal.Quotient.mk P g ≠ 0 := fun h => hgP (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨a, ha0, ha⟩ := discrete_domain hA _ hz' hz0 n hg0
    exact ⟨a, fun _ _ => ⟨ha0, ha⟩⟩
  choose aP haP using hP
  have hfin := minimalPrimes.finite_of_isNoetherianRing D
  set S := hfin.toFinset.filter (fun P => g ∉ P) with hSdef
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have hmem : g ∈ sInf (minimalPrimes D) := by
      refine Ideal.mem_sInf.2 fun P hP => ?_
      exact not_not.1 (h ((Set.Finite.mem_toFinset hfin).2 hP))
    have h2 : sInf (minimalPrimes D) = ⊥ := by
      show sInf (Ideal.minimalPrimes (⊥ : Ideal D)) = ⊥
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]
    rw [h2, Ideal.mem_bot] at hmem
    exact hg hmem
  obtain ⟨P0, hP0S, hmin⟩ := S.exists_min_image aP hSne
  rw [hSdef, Finset.mem_filter, Set.Finite.mem_toFinset] at hP0S
  obtain ⟨hP0min, hgP0⟩ := hP0S
  obtain ⟨ha0, ha⟩ := haP P0 hP0min hgP0
  refine ⟨aP P0, ha0, fun r => ?_⟩
  rw [discrete_level_iff_quot]
  constructor
  · intro h
    exact (ha r).1 (h P0 hP0min)
  · intro hr P hPmin
    by_cases hgP : g ∈ P
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 hgP]
      exact zero_mem _
    · have hPS : P ∈ S := by
        rw [hSdef, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hPmin, hgP⟩
      exact ((haP P hPmin hgP).2 r).2 (hr.trans (by exact_mod_cast hmin P hPS))

end LargeCharacteristic.Mixed

end
