import LargeCharacteristic.Mixed.LogDescent.GenericLogDefs
import LargeCharacteristic.Mixed.LogGerm.BasicMu
import LargeCharacteristic.Mixed.ValuativeLevel
import LargeCharacteristic.Excellent.UnmixedAux
import LargeCharacteristic.Foundations.FormalFibreTransfer
import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogDescent.Completion

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section MonomialIdeals

variable {O O' : Type*} [CommRing O] [CommRing O'] {a : ℕ} {ι : Type} [Fintype ι]

theorem logGenSpread_monomial_map (φ : O →+* O') (Y : Fin a → O) (w : Fin a → ℚ) (e : ι → O)
    (ε : ι → ℚ) (r : ℝ) :
    (logMonomialIdeal Y w e ε r).map φ = logMonomialIdeal (fun j => φ (Y j)) w (fun j => φ (e j)) ε r := by
  unfold logMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨g', ⟨b, c, hr, rfl⟩, rfl⟩
    exact ⟨b, c, hr, by simp [map_prod, map_pow]⟩
  · rintro ⟨b, c, hr, rfl⟩
    exact ⟨_, ⟨b, c, hr, rfl⟩, by simp [map_prod, map_pow]⟩

theorem logGenSpread_monomial_le_of_mul (Y Y' : Fin a → O) (w : Fin a → ℚ) (e : ι → O) (ε : ι → ℚ) (r : ℝ)
    (h : ∀ j, ∃ v : O, Y' j = v * Y j) :
    logMonomialIdeal Y' w e ε r ≤ logMonomialIdeal Y w e ε r := by
  choose v hv using h
  unfold logMonomialIdeal
  rw [Ideal.span_le]
  rintro _ ⟨b, c, hr, rfl⟩
  have : (∏ j, Y' j ^ b j) * ∏ j, e j ^ c j =
      (∏ j, v j ^ b j) * ((∏ j, Y j ^ b j) * ∏ j, e j ^ c j) := by
    simp only [hv, mul_pow, Finset.prod_mul_distrib]
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, c, hr, rfl⟩)

theorem logGenSpread_monomial_eq_of_units (Y Y' : Fin a → O) (w : Fin a → ℚ) (e : ι → O) (ε : ι → ℚ) (r : ℝ)
    (v : Fin a → Oˣ) (h : ∀ j, Y' j = v j * Y j) :
    logMonomialIdeal Y' w e ε r = logMonomialIdeal Y w e ε r := by
  refine le_antisymm (logGenSpread_monomial_le_of_mul Y Y' w e ε r fun j => ⟨v j, h j⟩)
    (logGenSpread_monomial_le_of_mul Y' Y w e ε r fun j => ⟨((v j)⁻¹ : Oˣ), ?_⟩)
  rw [h j, ← mul_assoc, Units.inv_mul, one_mul]

theorem logGenSpread_monomial_le_span (Y : Fin a → O) (w : Fin a → ℚ) (e : ι → O) (ε : ι → ℚ) {r : ℝ}
    (hr : 0 < r) :
    logMonomialIdeal Y w e ε r ≤ Ideal.span (Set.range Y ∪ Set.range e) := by
  unfold logMonomialIdeal
  rw [Ideal.span_le]
  rintro _ ⟨b, c, hrb, rfl⟩
  by_cases hb : ∃ j, b j ≠ 0
  · obtain ⟨j, hj⟩ := hb
    refine Ideal.mul_mem_right _ _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
  · push Not at hb
    by_cases hc : ∃ j, c j ≠ 0
    · obtain ⟨j, hj⟩ := hc
      refine Ideal.mul_mem_left _ _ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      refine Ideal.mul_mem_right _ _ ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [hk, pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
    · push Not at hc
      simp [hb, hc] at hrb
      linarith

theorem logGenSpread_mem_radical (Y : Fin a → O) (w : Fin a → ℚ) (e : ι → O) (ε : ι → ℚ) (x : O) (n : ℕ)
    (c : ℕ → O) (_hn : 1 ≤ n) (hc : ∀ l : ℕ, c l ∈ logMonomialIdeal Y w e ε (l : ℝ))
    (heq : x ^ n + ∑ l ∈ Finset.Icc 1 n, c l * x ^ (n - l) = 0) :
    x ∈ (Ideal.span (Set.range Y ∪ Set.range e)).radical := by
  refine ⟨n, ?_⟩
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
  have hl1 : (0 : ℝ) < l := by
    have := (Finset.mem_Icc.1 hl).1
    exact_mod_cast this
  exact logGenSpread_monomial_le_span Y w e ε hl1 (hc l)

end MonomialIdeals

section Spread

theorem logGenSpread_common_den {a : ℕ} (w : Fin a → ℚ) (hw : ∀ j, 0 ≤ w j) :
    ∃ N : ℕ, 0 < N ∧ ∃ k : Fin a → ℕ, ∀ j, (k j : ℚ) = N * w j := by
  classical
  refine ⟨∏ j, (w j).den, Finset.prod_pos fun j _ => (w j).den_pos, fun j =>
    ((∏ i ∈ Finset.univ.erase j, (w i).den : ℕ) * (w j).num).toNat, fun j => ?_⟩
  have hnum : 0 ≤ (w j).num := Rat.num_nonneg.2 (hw j)
  have h0 : (0 : ℤ) ≤ (∏ i ∈ Finset.univ.erase j, (w i).den : ℕ) * (w j).num :=
    mul_nonneg (by positivity) hnum
  have h1 : ((((∏ i ∈ Finset.univ.erase j, (w i).den : ℕ) * (w j).num).toNat : ℤ) : ℚ) =
      (((∏ i ∈ Finset.univ.erase j, (w i).den : ℕ) * (w j).num : ℤ) : ℚ) := by
    rw [Int.toNat_of_nonneg h0]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have h2 : (((((∏ i ∈ Finset.univ.erase j, (w i).den : ℕ) * (w j).num).toNat : ℕ) : ℤ) : ℚ) =
      ((((∏ i ∈ Finset.univ.erase j, (w i).den : ℕ) * (w j).num).toNat : ℕ) : ℚ) := by
    push_cast; rfl
  rw [← h2, h1]
  push_cast
  rw [← Rat.mul_den_eq_num (w j)]
  ring

theorem logGenSpread_spread_root {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (J : ℕ → Ideal R) (y : S) (n : ℕ) (c : ℕ → S)
    (hc : ∀ l, c l ∈ (J l).map (algebraMap R S))
    (h : y ^ n + ∑ l ∈ Finset.Icc 1 n, c l * y ^ (n - l) = 0) :
    ∃ (b : R) (t : M) (c' : ℕ → R), (∀ l, c' l ∈ J l) ∧ algebraMap R S b = algebraMap R S t * y ∧
      ∃ t' : M, (t' : R) * (b ^ n + ∑ l ∈ Finset.Icc 1 n, c' l * b ^ (n - l)) = 0 := by
  classical
  choose pr hpr using fun l => (IsLocalization.mem_map_algebraMap_iff M S).1 (hc l)
  obtain ⟨⟨b₀, t₀⟩, hb₀⟩ := IsLocalization.surj M y
  set P : R := ∏ l ∈ Finset.range (n + 1), ((pr l).2 : R) with hP
  have hPM : P ∈ M := Submonoid.prod_mem _ fun l _ => (pr l).2.2
  set T : R := (t₀ : R) * P with hT
  have hTM : T ∈ M := M.mul_mem t₀.2 hPM
  let c' : ℕ → R := fun l => if l ∈ Finset.range (n + 1) then
    ((pr l).1 : R) * (((t₀ : R) * ∏ k ∈ (Finset.range (n + 1)).erase l, ((pr k).2 : R)) * T ^ (l - 1)) else 0
  have hc' : ∀ l, c' l ∈ J l := by
    intro l
    simp only [c']
    split_ifs
    · exact Ideal.mul_mem_right _ _ (pr l).1.2
    · exact Ideal.zero_mem _
  have hkey : ∀ l ∈ Finset.Icc 1 n, algebraMap R S (c' l) = c l * algebraMap R S T ^ l := by
    intro l hl
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.1 hl
    have hlr : l ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    simp only [c', if_pos hlr, map_mul, map_pow]
    rw [← hpr l]
    have hsplit : ((pr l).2 : R) * ∏ k ∈ (Finset.range (n + 1)).erase l, ((pr k).2 : R) = P := by
      rw [hP]; exact Finset.mul_prod_erase _ (fun k => ((pr k).2 : R)) hlr
    have hTl : algebraMap R S T ^ l = algebraMap R S T * algebraMap R S T ^ (l - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hTl, hT, ← hsplit]
    simp only [map_mul]
    ring
  have hb : algebraMap R S (b₀ * P) = algebraMap R S T * y := by
    rw [hT, map_mul, map_mul, ← hb₀]; ring
  refine ⟨b₀ * P, ⟨T, hTM⟩, c', hc', hb, ?_⟩
  have hzero : algebraMap R S ((b₀ * P) ^ n + ∑ l ∈ Finset.Icc 1 n, c' l * (b₀ * P) ^ (n - l)) = 0 := by
    rw [map_add, map_sum, map_pow, hb]
    have : ∀ l ∈ Finset.Icc 1 n, algebraMap R S (c' l * (b₀ * P) ^ (n - l)) =
        algebraMap R S T ^ n * (c l * y ^ (n - l)) := by
      intro l hl
      rw [map_mul, map_pow, hb, hkey l hl]
      obtain ⟨-, hln⟩ := Finset.mem_Icc.1 hl
      have : algebraMap R S T ^ n = algebraMap R S T ^ l * algebraMap R S T ^ (n - l) := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_pow]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    linear_combination (algebraMap R S T ^ n) * h
  obtain ⟨t', ht'⟩ := (IsLocalization.map_eq_zero_iff M S _).1 hzero
  exact ⟨t', ht'⟩

end Spread

section Level

variable {D : Type*} [CommRing D] {a : ℕ} {ι : Type} [Fintype ι]

theorem logGenSpread_monomial_map_quot_le (I : Ideal D) (Y : Fin a → D) (w : Fin a → ℚ) (e : ι → D) (ε : ι → ℚ)
    (he : ∀ j, e j ∈ I) (N : ℕ) (k : Fin a → ℕ) (hk : ∀ j, (k j : ℚ) = N * w j) (l : ℕ) :
    (logMonomialIdeal Y w e ε (l : ℝ)).map (Ideal.Quotient.mk I) ≤
      valuativeMonomialIdeal (fun j => Ideal.Quotient.mk I (Y j)) k (l * N) := by
  rw [logMonomialIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨b, c, hr, rfl⟩, rfl⟩
  by_cases hc : ∃ j, c j ≠ 0
  · obtain ⟨j, hj⟩ := hc
    have : Ideal.Quotient.mk I (∏ j, e j ^ c j) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      refine Ideal.mul_mem_right _ _ ?_
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [ht, pow_succ]
      exact Ideal.mul_mem_left _ _ (he j)
    simp only [SetLike.mem_coe]
    rw [map_mul, this, mul_zero]
    exact Ideal.zero_mem _
  · push Not at hc
    simp only [hc, pow_zero, Finset.prod_const_one, mul_one, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero] at hr ⊢
    refine Ideal.subset_span ⟨b, ?_, by simp [map_prod, map_pow]⟩
    have h1 : ((l * N : ℕ) : ℚ) ≤ ((∑ j, k j * b j : ℕ) : ℚ) := by
      push_cast
      simp_rw [hk]
      have hr' : (l : ℚ) ≤ ∑ j, (b j : ℚ) * w j := by exact_mod_cast hr
      calc (l : ℚ) * N ≤ (∑ j, (b j : ℚ) * w j) * N :=
            mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg N)
        _ = ∑ j, (N : ℚ) * w j * b j := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    exact_mod_cast h1

theorem logGenSpread_mem_level_quot (I : Ideal D) [IsReduced (D ⧸ I)] [IsNoetherianRing (D ⧸ I)]
    (Y : Fin a → D) (w : Fin a → ℚ) (e : ι → D) (ε : ι → ℚ) (he : ∀ j, e j ∈ I) (hw : ∀ j, 0 ≤ w j)
    (x : D) (n : ℕ) (c : ℕ → D) (hn : 1 ≤ n) (hc : ∀ l : ℕ, c l ∈ logMonomialIdeal Y w e ε (l : ℝ))
    (heq : x ^ n + ∑ l ∈ Finset.Icc 1 n, c l * x ^ (n - l) = 0) :
    Ideal.Quotient.mk I x ∈ valuativeLevel (fun j => Ideal.Quotient.mk I (Y j)) (fun j => (w j : ℝ)) 1 := by
  obtain ⟨N, hN, k, hk⟩ := logGenSpread_common_den w hw
  have hlev : Ideal.Quotient.mk I x ∈
      valuativeLevel (fun j => Ideal.Quotient.mk I (Y j)) (fun j => (k j : ℝ)) N := by
    rw [valuativeLevel_iff_equation]
    refine ⟨n, fun l => Ideal.Quotient.mk I (c l), hn, fun l => ?_, ?_⟩
    · exact logGenSpread_monomial_map_quot_le I Y w e ε he N k hk l (Ideal.mem_map_of_mem _ (hc l))
    · have := congrArg (Ideal.Quotient.mk I) heq
      simpa [map_add, map_sum, map_mul, map_pow] using this
  have hw' : (fun j => (k j : ℝ)) = (N : ℝ) • fun j => (w j : ℝ) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hk j
  rw [hw', valuativeLevel_smul_weights _ _ _ (by exact_mod_cast hN), div_self (by positivity)] at hlev
  exact hlev

end Level

section Centre

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

private theorem logGenSpread_quot_local (c : Ideal O) (hc : c ≠ ⊤) :
    Nontrivial (O ⧸ c) ∧ IsLocalRing (O ⧸ c) := by
  have : Nontrivial (O ⧸ c) := Ideal.Quotient.nontrivial_iff.mpr hc
  exact ⟨this, IsLocalRing.of_surjective' (Ideal.Quotient.mk c) Ideal.Quotient.mk_surjective⟩

private theorem logGenSpread_quot_maximalIdeal (c : Ideal O) (_hc : c ≠ ⊤) [IsLocalRing (O ⧸ c)] {f : ℕ}
    (u : Fin f → O) (hm : c ⊔ Ideal.span (Set.range u) = maximalIdeal O) :
    maximalIdeal (O ⧸ c) = Ideal.span (Set.range fun i => Ideal.Quotient.mk c (u i)) := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk c) Ideal.Quotient.mk_surjective, ← hm,
    Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp]
  rfl

theorem logGenSpread_centre [IsDomain O] (hcat : IsCatenaryRing O) {m a f : ℕ} {ι : Type} [Fintype ι]
    (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (e : ι → O)
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal O)
    (hdim : ringKrullDim O = ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞))
    (hrad : ∀ i, x i ∈ (Ideal.span (Set.range Y ∪ Set.range e)).radical) :
    (Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range e)).IsPrime ∧
      (Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range e)).height = ((a + Fintype.card ι : ℕ) : ℕ∞) ∧
      IsRegularLocalRing (O ⧸ Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range e)) ∧
      ringKrullDim (O ⧸ Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range e)) = (f : WithBot ℕ∞) := by
  classical
  set c := Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range e) with hcdef
  have hsplit : c ⊔ Ideal.span (Set.range u) = maximalIdeal O := by
    rw [← hm, hcdef, ← Ideal.span_union]
    congr 1
    ext z; simp only [Set.mem_union]; tauto
  have hcm : c ≤ maximalIdeal O := hsplit ▸ le_sup_left
  have hctop : c ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) hcm
  obtain ⟨hnt, hloc⟩ := logGenSpread_quot_local c hctop
  have hmax := logGenSpread_quot_maximalIdeal c hctop u hsplit
  have hsf : Submodule.spanFinrank (maximalIdeal (O ⧸ c)) ≤ f := by
    rw [hmax]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  have hmf : (maximalIdeal (O ⧸ c)).height ≤ f :=
    (Ideal.height_le_spanFinrank _ (Ideal.IsPrime.ne_top inferInstance)).trans (by exact_mod_cast hsf)

  obtain ⟨P, hPmin, -⟩ := Ideal.exists_minimalPrimes_le hcm
  have hPp : P.IsPrime := hPmin.1.1
  have hcP : c ≤ P := hPmin.1.2
  have hYe : Ideal.span (Set.range Y ∪ Set.range e) ≤ c := by
    rw [hcdef]; refine Ideal.span_mono ?_
    intro z hz; rcases hz with hz | hz
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz
  have hPmin' : P ∈ (Ideal.span (Set.range Y ∪ Set.range e)).minimalPrimes := by
    refine ⟨⟨hPp, hYe.trans hcP⟩, fun Q ⟨hQ, hYQ⟩ hQP => hPmin.2 ⟨hQ, ?_⟩ hQP⟩
    rw [hcdef, Ideal.span_le]
    intro z hz
    rcases hz with (⟨i, rfl⟩ | hz) | hz
    · exact (hQ.radical_le_iff.mpr hYQ) (hrad i)
    · exact hYQ (Ideal.subset_span (Or.inl hz))
    · exact hYQ (Ideal.subset_span (Or.inr hz))
  have hhtP : P.height ≤ ((a + Fintype.card ι : ℕ) : ℕ∞) := by
    have h1 : P ∈ (Ideal.span ((Finset.univ.image Y ∪ Finset.univ.image e : Finset O) : Set O)).minimalPrimes := by
      convert hPmin' using 3
      simp [Set.image_univ]
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset h1).trans ?_
    exact_mod_cast (Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))

  have hcatP := Excellent.unmixedAux_height_le_of_isCatenary hcat P (maximalIdeal O)
    (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
  obtain ⟨hntP, hlocP⟩ := logGenSpread_quot_local P (Ideal.IsPrime.ne_top inferInstance)
  rw [map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective] at hcatP
  have hPc : (maximalIdeal (O ⧸ P)).height ≤ (maximalIdeal (O ⧸ c)).height := by
    have h1 := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hcP) (Ideal.Quotient.factor_surjective hcP)
    rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim] at h1
    exact_mod_cast h1
  have hdimO : (maximalIdeal O).height = ((a + f + Fintype.card ι : ℕ) : ℕ∞) := by
    have h1 : ((maximalIdeal O).height : WithBot ℕ∞) = ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞) := by
      rw [maximalIdeal_height_eq_ringKrullDim, hdim]
    exact_mod_cast h1
  rw [hdimO] at hcatP
  obtain ⟨hP', hhP⟩ : ∃ k : ℕ, P.height = k :=
    ⟨P.height.toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hhtP)).symm⟩
  obtain ⟨hc', hhc⟩ : ∃ k : ℕ, (maximalIdeal (O ⧸ c)).height = k :=
    ⟨(maximalIdeal (O ⧸ c)).height.toNat,
      (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hmf)).symm⟩
  obtain ⟨hq', hhq⟩ : ∃ k : ℕ, (maximalIdeal (O ⧸ P)).height = k :=
    ⟨(maximalIdeal (O ⧸ P)).height.toNat,
      (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hPc.trans hmf))).symm⟩
  rw [hhP, hhq] at hcatP
  rw [hhP] at hhtP
  rw [hhq, hhc] at hPc
  rw [hhc] at hmf
  have n1 : a + f + Fintype.card ι ≤ hP' + hq' := by exact_mod_cast hcatP
  have n2 : hP' ≤ a + Fintype.card ι := by exact_mod_cast hhtP
  have n3 : hq' ≤ hc' := by exact_mod_cast hPc
  have n4 : hc' ≤ f := by exact_mod_cast hmf
  have hdimc : ringKrullDim (O ⧸ c) = (f : WithBot ℕ∞) := by
    rw [← maximalIdeal_height_eq_ringKrullDim, hhc]
    have : hc' = f := by omega
    rw [this]; rfl
  have hreg : IsRegularLocalRing (O ⧸ c) := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    rw [hdimc]; exact_mod_cast hsf
  have hdom : IsDomain (O ⧸ c) := IsRegularLocalRing.isDomain _
  have hcprime : c.IsPrime := (Ideal.Quotient.isDomain_iff_prime c).mp hdom
  have hcP' : c = P := le_antisymm hcP (hPmin.2 ⟨hcprime, le_rfl⟩ hcP)
  refine ⟨hcprime, ?_, hreg, hdimc⟩
  rw [hcP', hhP]
  congr 1
  omega

theorem logGenSpread_params [IsDomain O] (hcat : IsCatenaryRing O) (S : Set O) [(Ideal.span S).IsPrime]
    [IsRegularLocalRing (O ⧸ Ideal.span S)] :
    ∃ (f : ℕ) (u : Fin f → O), Ideal.span (S ∪ Set.range u) = maximalIdeal O ∧
      ringKrullDim O = ((Ideal.span S).height : WithBot ℕ∞) + (f : WithBot ℕ∞) := by
  classical
  set c := Ideal.span S with hcdef
  have hfg : (maximalIdeal (O ⧸ c)).FG := (IsNoetherian.noetherian _)
  obtain ⟨T, hTcard, hTspan⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hfg
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  set F := hTfin.toFinset
  let v : Fin F.card → O ⧸ c := fun i => (F.equivFin.symm i : O ⧸ c)
  have hvr : Set.range v = T := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact (Set.Finite.mem_toFinset hTfin).1 (F.equivFin.symm i).2
    · intro hz
      exact ⟨F.equivFin ⟨z, (Set.Finite.mem_toFinset hTfin).2 hz⟩, by simp [v]⟩
  choose u hu using fun i => Ideal.Quotient.mk_surjective (I := c) (v i)
  have hmaxq : maximalIdeal (O ⧸ c) = (Ideal.span (Set.range u)).map (Ideal.Quotient.mk c) := by
    rw [Ideal.map_span, ← Set.range_comp]
    have : (⇑(Ideal.Quotient.mk c) ∘ u) = v := funext hu
    rw [this, hvr]
    exact hTspan.symm
  refine ⟨F.card, u, ?_, ?_⟩
  · have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk c)) hmaxq
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h1
    have h2 : (maximalIdeal (O ⧸ c)).comap (Ideal.Quotient.mk c) = maximalIdeal O :=
      IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    rw [h2] at h1
    rw [h1, Ideal.span_union, sup_comm]
  · rw [← logBasicMu_height_add_ringKrullDim hcat c]
    congr 1
    have h1 : Submodule.spanFinrank (maximalIdeal (O ⧸ c)) = F.card := by
      have := hTcard
      rw [hTfin.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this.symm
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, h1]

end Centre

section QuotLoc

variable {B : Type*} [CommRing B]

theorem logGenSpread_regular_quot_iff (p z : Ideal B) [z.IsPrime] (hpz : p ≤ z)
    [(z.map (Ideal.Quotient.mk p)).IsPrime] :
    IsRegularLocalRing (Localization.AtPrime z ⧸ p.map (algebraMap B (Localization.AtPrime z))) ↔
      IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk p))) := by
  set Z := z.map (Ideal.Quotient.mk p)
  have hcomap : Z.comap (Ideal.Quotient.mk p) = z := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.2 hpz]
  obtain ⟨e, -⟩ := formalFibreTransfer_equiv (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective Z p
    (by rw [Ideal.mk_ker])
  have h0 : ((p.map (Ideal.Quotient.mk p)).map (algebraMap (B ⧸ p) (Localization.AtPrime Z))) = ⊥ := by
    rw [Ideal.map_quotient_self, Ideal.map_bot]
  let e' := e.trans ((Ideal.quotEquivOfEq h0).trans (RingEquiv.quotientBot _))
  have hloc : IsLocalization z.primeCompl (Localization.AtPrime (Z.comap (Ideal.Quotient.mk p))) := by
    have : z.primeCompl = (Z.comap (Ideal.Quotient.mk p)).primeCompl := by
      ext b; rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    rw [this]; infer_instance
  let φ : Localization.AtPrime z ≃ₐ[B] Localization.AtPrime (Z.comap (Ideal.Quotient.mk p)) :=
    IsLocalization.algEquiv z.primeCompl _ _
  have hmap : (p.map (algebraMap B (Localization.AtPrime z))).map (φ.toRingEquiv : Localization.AtPrime z →+* _) =
      p.map (algebraMap B (Localization.AtPrime (Z.comap (Ideal.Quotient.mk p)))) := by
    rw [Ideal.map_map]
    congr 1
    ext b
    exact φ.commutes b
  let ψ := Ideal.quotientEquiv _ _ φ.toRingEquiv hmap.symm
  constructor
  · intro h
    exact IsRegularLocalRing.of_ringEquiv (ψ.trans e')
  · intro h
    exact IsRegularLocalRing.of_ringEquiv (ψ.trans e').symm

theorem logGenSpread_span_range_units {R : Type*} [CommRing R] {n : ℕ} (x x' : Fin n → R)
    (h : ∀ i, ∃ v : R, IsUnit v ∧ x' i = v * x i) :
    Ideal.span (Set.range x') = Ideal.span (Set.range x) := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    obtain ⟨v, -, hv⟩ := h i
    rw [hv]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    obtain ⟨v, hvu, hv⟩ := h i
    obtain ⟨v', hv'⟩ := hvu.exists_left_inv
    have : x i = v' * x' i := by rw [hv, ← mul_assoc, hv', one_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end QuotLoc

section SpreadLift

variable {B : Type*} [CommRing B]

def logGenSpread_centreAt (z : Ideal B) [z.IsPrime] {m a : ℕ} {ι : Type} (x' : Fin m → B) (Y' : Fin a → B)
    (e : ι → B) : Ideal (Localization.AtPrime z) :=
  (Ideal.span (Set.range x' ∪ Set.range Y' ∪ Set.range e)).map (algebraMap B (Localization.AtPrime z))

theorem logGenSpread_centreAt_eq_span (z : Ideal B) [z.IsPrime] {m a : ℕ} {ι : Type} (x' : Fin m → B)
    (Y' : Fin a → B) (e : ι → B) :
    logGenSpread_centreAt z x' Y' e = Ideal.span (Set.range (fun i => algebraMap B (Localization.AtPrime z) (x' i)) ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime z) (e j))) := by
  rw [logGenSpread_centreAt, Ideal.map_span, Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp]
  rfl

private theorem logGenSpread_not_mem_of_mul {z : Ideal B} [z.IsPrime] {g h : B} (hg : g * h ∉ z) : h ∉ z :=
  fun hh => hg (Ideal.mul_mem_left _ _ hh)

private theorem logGenSpread_not_mem_of_mul' {z : Ideal B} [z.IsPrime] {g h : B} (hg : g * h ∉ z) : g ∉ z :=
  fun hh => hg (Ideal.mul_mem_right _ _ hh)

private theorem logGenSpread_not_mem_of_prod {z : Ideal B} [z.IsPrime] {κ : Type*} [DecidableEq κ] (s : Finset κ) (t : κ → B)
    (h : ∏ k ∈ s, t k ∉ z) {k : κ} (hk : k ∈ s) : t k ∉ z := by
  rw [← Finset.mul_prod_erase _ _ hk] at h
  exact logGenSpread_not_mem_of_mul' h

theorem logGenSpread_spread_prime (hB : IsExcellentRing B) {ι : Type} [Fintype ι] (e : ι → B) (q : Ideal B) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] (hcatq : IsCatenaryRing (Localization.AtPrime q))
    {m a f : ℕ} (x : Fin m → Localization.AtPrime q) (Y : Fin a → Localization.AtPrime q)
    (u : Fin f → Localization.AtPrime q) (w : Fin a → ℚ) (ε : ι → ℚ)
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime q) (e j))) = maximalIdeal (Localization.AtPrime q))
    (hdim : ringKrullDim (Localization.AtPrime q) = ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞))
    (heqn : ∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime q), 1 ≤ n ∧
      (∀ l : ℕ, c l ∈ logMonomialIdeal Y w (fun j => algebraMap B (Localization.AtPrime q) (e j)) ε (l : ℝ)) ∧
      x i ^ n + ∑ l ∈ Finset.Icc 1 n, c l * x i ^ (n - l) = 0) :
    ∃ (g : B) (x' : Fin m → B) (Y' : Fin a → B) (p : Ideal B), p.IsPrime ∧ p ≤ q ∧ g ∉ q ∧
      (∀ i, ∃ t ∈ q.primeCompl, algebraMap B (Localization.AtPrime q) (x' i) =
        algebraMap B (Localization.AtPrime q) t * x i) ∧
      (∀ j, ∃ t ∈ q.primeCompl, algebraMap B (Localization.AtPrime q) (Y' j) =
        algebraMap B (Localization.AtPrime q) t * Y j) ∧
      (Ideal.span (Set.range x' ∪ Set.range Y' ∪ Set.range e)).map (algebraMap B (Localization.Away g)) =
        p.map (algebraMap B (Localization.Away g)) ∧
      ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        (∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime z), 1 ≤ n ∧
          (∀ l : ℕ, c l ∈ logMonomialIdeal (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) w
            (fun j => algebraMap B (Localization.AtPrime z) (e j)) ε (l : ℝ)) ∧
          algebraMap B (Localization.AtPrime z) (x' i) ^ n +
            ∑ l ∈ Finset.Icc 1 n, c l * algebraMap B (Localization.AtPrime z) (x' i) ^ (n - l) = 0) ∧
        logGenSpread_centreAt z x' Y' e = p.map (algebraMap B (Localization.AtPrime z)) ∧
        (logGenSpread_centreAt z x' Y' e).IsPrime ∧
        (logGenSpread_centreAt z x' Y' e).height = ((a + Fintype.card ι : ℕ) : ℕ∞) ∧
        IsRegularLocalRing (Localization.AtPrime z ⧸ logGenSpread_centreAt z x' Y' e) := by
  classical
  have : IsNoetherianRing B := hB.1
  have : IsNoetherianRing (Localization.AtPrime q) := IsLocalization.isNoetherianRing q.primeCompl _ hB.1

  have hrad : ∀ i, x i ∈ (Ideal.span (Set.range Y ∪ Set.range (fun j => algebraMap B (Localization.AtPrime q) (e j)))).radical := fun i => by
    obtain ⟨n, c, hn, hc, he⟩ := heqn i
    exact logGenSpread_mem_radical Y w _ ε (x i) n c hn hc he
  obtain ⟨hcp, hcht, hcreg, -⟩ := logGenSpread_centre hcatq x Y u _ hm hdim hrad
  set cq := Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range (fun j => algebraMap B (Localization.AtPrime q) (e j))) with hcqdef

  have hYs : ∀ j, ∃ (b t : B), t ∈ q.primeCompl ∧ algebraMap B (Localization.AtPrime q) b = algebraMap B (Localization.AtPrime q) t * Y j := fun j => by
    obtain ⟨⟨b, t⟩, h⟩ := IsLocalization.surj q.primeCompl (Y j)
    exact ⟨b, t, t.2, by rw [← h]; ring⟩
  choose Y' tY htY hY' using hYs
  have hmonq : ∀ l : ℝ, logMonomialIdeal Y w (fun j => algebraMap B (Localization.AtPrime q) (e j)) ε l = (logMonomialIdeal Y' w e ε l).map (algebraMap B (Localization.AtPrime q)) := by
    intro l
    rw [logGenSpread_monomial_map]
    exact (logGenSpread_monomial_eq_of_units Y (fun j => algebraMap B (Localization.AtPrime q) (Y' j)) w _ ε l
      (fun j => (IsLocalization.map_units (Localization.AtPrime q) (⟨tY j, htY j⟩ : q.primeCompl)).unit)
      (fun j => by rw [hY' j, IsUnit.unit_spec])).symm

  have hxs : ∀ i, ∃ (b : B) (t : q.primeCompl) (n : ℕ) (c' : ℕ → B), 1 ≤ n ∧
      (∀ l : ℕ, c' l ∈ logMonomialIdeal Y' w e ε (l : ℝ)) ∧ algebraMap B (Localization.AtPrime q) b = algebraMap B (Localization.AtPrime q) t * x i ∧
      ∃ t' : q.primeCompl, (t' : B) * (b ^ n + ∑ l ∈ Finset.Icc 1 n, c' l * b ^ (n - l)) = 0 := by
    intro i
    obtain ⟨n, c, hn, hc, he⟩ := heqn i
    obtain ⟨b, t, c', hc', hb, t', ht'⟩ := logGenSpread_spread_root q.primeCompl
      (fun l => logMonomialIdeal Y' w e ε (l : ℝ)) (x i) n c (fun l => by rw [← hmonq]; exact hc l) he
    exact ⟨b, t, n, c', hn, hc', hb, t', ht'⟩
  choose x' tx nx cx hnx hcx hx' tx' htx' using hxs

  set p : Ideal B := cq.comap (algebraMap B (Localization.AtPrime q)) with hpdef
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hpmap : p.map (algebraMap B (Localization.AtPrime q)) = cq :=
    IsLocalization.map_under q.primeCompl (Localization.AtPrime q) cq
  have hcqm : cq ≤ maximalIdeal (Localization.AtPrime q) := le_maximalIdeal hcp.ne_top
  have hpq : p ≤ q := fun b hb =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q b).1 (hcqm hb)
  set X : Set B := Set.range x' ∪ Set.range Y' ∪ Set.range e with hXdef
  have hunit : ∀ t : q.primeCompl, IsUnit (algebraMap B (Localization.AtPrime q) t) := fun t =>
    IsLocalization.map_units _ t
  have hXp : Ideal.span X ≤ p := by
    rw [Ideal.span_le]
    rintro b ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · show algebraMap B (Localization.AtPrime q) (x' i) ∈ cq
      rw [hx' i]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
    · show algebraMap B (Localization.AtPrime q) (Y' j) ∈ cq
      rw [hY' j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hXmap : (Ideal.span X).map (algebraMap B (Localization.AtPrime q)) = cq := by
    refine le_antisymm (hpmap ▸ Ideal.map_mono hXp) ?_
    rw [hcqdef, Ideal.span_le]
    have hinv : ∀ (t : B) (ht : t ∈ q.primeCompl) (y : Localization.AtPrime q) (b : B),
        algebraMap B (Localization.AtPrime q) b = algebraMap B (Localization.AtPrime q) t * y → b ∈ X →
        y ∈ (Ideal.span X).map (algebraMap B (Localization.AtPrime q)) := by
      intro t ht y b hb hbX
      obtain ⟨v, hv⟩ := (hunit ⟨t, ht⟩).exists_left_inv
      have : y = v * algebraMap B (Localization.AtPrime q) b := by rw [hb, ← mul_assoc, hv, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hbX))
    rintro y ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact hinv (tx i) (tx i).2 _ (x' i) (hx' i) (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact hinv (tY j) (htY j) _ (Y' j) (hY' j) (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian p : p.FG)
  have hσ : ∀ γ ∈ p, ∃ σ : q.primeCompl, (σ : B) * γ ∈ Ideal.span X := by
    intro γ hγ
    have h1 : algebraMap B (Localization.AtPrime q) γ ∈ (Ideal.span X).map (algebraMap B (Localization.AtPrime q)) := by
      rw [hXmap]; exact hγ
    obtain ⟨⟨⟨b, hb⟩, s⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl _).1 h1
    have h2 : algebraMap B (Localization.AtPrime q) (γ * s - b) = 0 := by
      rw [map_sub, map_mul, hbs, sub_self]
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) _).1 h2
    refine ⟨t * s, ?_⟩
    have h3 : ((t * s : q.primeCompl) : B) * γ = t * b := by
      push_cast
      linear_combination ht
    rw [h3]
    exact Ideal.mul_mem_left _ _ hb
  choose! σ hσ' using hσ

  have hopen := hB.2.2.1 (B ⧸ p)
  have hQ₀p : (q.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hpq)
  have hQ₀ : (⟨q.map (Ideal.Quotient.mk p), hQ₀p⟩ : PrimeSpectrum (B ⧸ p)) ∈
      {Z : PrimeSpectrum (B ⧸ p) | IsRegularLocalRing (Localization.AtPrime Z.asIdeal)} := by
    show IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk p)))
    refine (logGenSpread_regular_quot_iff p q hpq).1 ?_
    rw [hpmap]; exact hcreg
  obtain ⟨V, ⟨hbar, rfl⟩, hQV, hVU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hQ₀ hopen
  obtain ⟨h₀, rfl⟩ := Ideal.Quotient.mk_surjective hbar
  have hh₀ : ∀ z : Ideal B, p ≤ z → (h₀ ∈ z ↔ Ideal.Quotient.mk p h₀ ∈ z.map (Ideal.Quotient.mk p)) := by
    intro z hpz
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.2 hpz]
  have hh₀q : h₀ ∉ q := by
    rw [hh₀ q hpq]
    exact (PrimeSpectrum.mem_basicOpen _ _).1 hQV

  set g : B := h₀ * (∏ i, (tx' i : B)) * ∏ γ ∈ G, (σ γ : B) with hgdef
  have hgq : g ∉ q :=
    q.primeCompl.mul_mem (q.primeCompl.mul_mem hh₀q (Submonoid.prod_mem _ fun i _ => (tx' i).2))
      (Submonoid.prod_mem _ fun γ _ => (σ γ).2)
  have hAway : (Ideal.span X).map (algebraMap B (Localization.Away g)) =
      p.map (algebraMap B (Localization.Away g)) := by
    refine le_antisymm (Ideal.map_mono hXp) ?_
    rw [← hG, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    have hγp : γ ∈ p := hG ▸ Ideal.subset_span hγ
    have h1 : algebraMap B (Localization.Away g) ((σ γ : B) * γ) ∈
        (Ideal.span X).map (algebraMap B (Localization.Away g)) :=
      Ideal.mem_map_of_mem _ (hσ' γ hγp)
    rw [map_mul] at h1
    have hgu : IsUnit (algebraMap B (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
    have hdvd : (σ γ : B) ∣ g := by
      rw [hgdef]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hγ) _
    have hσu : IsUnit (algebraMap B (Localization.Away g) (σ γ)) :=
      isUnit_of_dvd_unit (map_dvd _ hdvd) hgu
    obtain ⟨v, hv⟩ := hσu.exists_left_inv
    have : algebraMap B (Localization.Away g) γ =
        v * (algebraMap B (Localization.Away g) (σ γ) * algebraMap B (Localization.Away g) γ) := by
      rw [← mul_assoc, hv, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ h1
  refine ⟨g, x', Y', p, hp, hpq, hgq, fun i => ⟨tx i, (tx i).2, hx' i⟩,
    fun j => ⟨tY j, htY j, hY' j⟩, hAway, ?_⟩
  intro z _ hqz hgz
  have hpz : p ≤ z := hpq.trans hqz
  have hdisj : Disjoint (z.primeCompl : Set B) (p : Set B) :=
    Set.disjoint_left.2 fun b hb hbp => hb (hpz hbp)
  have hunitz : ∀ t : B, t ∉ z → IsUnit (algebraMap B (Localization.AtPrime z) t) := fun t ht =>
    IsLocalization.map_units (Localization.AtPrime z) (⟨t, ht⟩ : z.primeCompl)
  have hh₀z : h₀ ∉ z := logGenSpread_not_mem_of_mul' (logGenSpread_not_mem_of_mul' hgz)
  have htx'z : ∀ i, (tx' i : B) ∉ z := fun i =>
    logGenSpread_not_mem_of_prod _ _ (logGenSpread_not_mem_of_mul (logGenSpread_not_mem_of_mul' hgz)) (Finset.mem_univ i)
  have hσz : ∀ γ ∈ G, (σ γ : B) ∉ z := fun γ hγ =>
    logGenSpread_not_mem_of_prod _ _ (logGenSpread_not_mem_of_mul hgz) hγ

  have hcz : logGenSpread_centreAt z x' Y' e = p.map (algebraMap B (Localization.AtPrime z)) := by
    refine le_antisymm (Ideal.map_mono hXp) ?_
    rw [← hG, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    have hγp : γ ∈ p := hG ▸ Ideal.subset_span hγ
    have h1 : algebraMap B (Localization.AtPrime z) ((σ γ : B) * γ) ∈ logGenSpread_centreAt z x' Y' e :=
      Ideal.mem_map_of_mem _ (hσ' γ hγp)
    rw [map_mul] at h1
    obtain ⟨v, hv⟩ := (hunitz _ (hσz γ hγ)).exists_left_inv
    have : algebraMap B (Localization.AtPrime z) γ =
        v * (algebraMap B (Localization.AtPrime z) (σ γ) * algebraMap B (Localization.AtPrime z) γ) := by
      rw [← mul_assoc, hv, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ h1
  have hhtp : p.height = ((a + Fintype.card ι : ℕ) : ℕ∞) := by
    rw [← hcht, ← hpmap, IsLocalization.height_map_of_disjoint q.primeCompl p
      (Set.disjoint_left.2 fun b hb hbp => hb (hpq hbp))]
  refine ⟨fun i => ?_, hcz, ?_, ?_, ?_⟩
  · refine ⟨nx i, fun l => algebraMap B (Localization.AtPrime z) (cx i l), hnx i, fun l => ?_, ?_⟩
    · rw [← logGenSpread_monomial_map]
      exact Ideal.mem_map_of_mem _ (hcx i l)
    · have h1 := congrArg (algebraMap B (Localization.AtPrime z)) (htx' i)
      rw [map_mul, map_zero] at h1
      have h2 := (hunitz _ (htx'z i)).mul_right_eq_zero.1 h1
      simpa [map_add, map_sum, map_mul, map_pow] using h2
  · rw [hcz]
    exact IsLocalization.isPrime_of_isPrime_disjoint z.primeCompl _ p hp hdisj
  · rw [hcz, IsLocalization.height_map_of_disjoint z.primeCompl p hdisj, hhtp]
  · rw [hcz]
    have hZp : (z.map (Ideal.Quotient.mk p)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hpz)
    refine (logGenSpread_regular_quot_iff p z hpz).2 ?_
    have hZ : (⟨z.map (Ideal.Quotient.mk p), hZp⟩ : PrimeSpectrum (B ⧸ p)) ∈
        (PrimeSpectrum.basicOpen (Ideal.Quotient.mk p h₀) : Set (PrimeSpectrum (B ⧸ p))) := by
      show Ideal.Quotient.mk p h₀ ∉ z.map (Ideal.Quotient.mk p)
      rw [← hh₀ z hpz]; exact hh₀z
    exact hVU hZ

theorem logGenSpread_spread (hB : IsExcellentRing B) {ι : Type} [Fintype ι] (e : ι → B) (q : Ideal B) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] (hcatq : IsCatenaryRing (Localization.AtPrime q))
    {m a f : ℕ} (x : Fin m → Localization.AtPrime q) (Y : Fin a → Localization.AtPrime q)
    (u : Fin f → Localization.AtPrime q) (w : Fin a → ℚ) (ε : ι → ℚ)
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime q) (e j))) = maximalIdeal (Localization.AtPrime q))
    (hdim : ringKrullDim (Localization.AtPrime q) = ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞))
    (heqn : ∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime q), 1 ≤ n ∧
      (∀ l : ℕ, c l ∈ logMonomialIdeal Y w (fun j => algebraMap B (Localization.AtPrime q) (e j)) ε (l : ℝ)) ∧
      x i ^ n + ∑ l ∈ Finset.Icc 1 n, c l * x i ^ (n - l) = 0) :
    ∃ (g : B) (x' : Fin m → B) (Y' : Fin a → B), g ∉ q ∧
      (∀ i, ∃ t ∈ q.primeCompl, algebraMap B (Localization.AtPrime q) (x' i) =
        algebraMap B (Localization.AtPrime q) t * x i) ∧
      (∀ j, ∃ t ∈ q.primeCompl, algebraMap B (Localization.AtPrime q) (Y' j) =
        algebraMap B (Localization.AtPrime q) t * Y j) ∧
      ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        (∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime z), 1 ≤ n ∧
          (∀ l : ℕ, c l ∈ logMonomialIdeal (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) w
            (fun j => algebraMap B (Localization.AtPrime z) (e j)) ε (l : ℝ)) ∧
          algebraMap B (Localization.AtPrime z) (x' i) ^ n +
            ∑ l ∈ Finset.Icc 1 n, c l * algebraMap B (Localization.AtPrime z) (x' i) ^ (n - l) = 0) ∧
        (logGenSpread_centreAt z x' Y' e).IsPrime ∧
        (logGenSpread_centreAt z x' Y' e).height = ((a + Fintype.card ι : ℕ) : ℕ∞) ∧
        IsRegularLocalRing (Localization.AtPrime z ⧸ logGenSpread_centreAt z x' Y' e) := by
  have h := logGenSpread_spread_prime hB e q hcatq x Y u w ε hm hdim heqn
  obtain ⟨g, x', Y', p, -, -, hgq, hx', hY', -, hz⟩ := h
  exact ⟨g, x', Y', hgq, hx', hY', fun z _ hqz hgz => by
    obtain ⟨h1, -, h2, h3, h4⟩ := hz z hqz hgz
    exact ⟨h1, h2, h3, h4⟩⟩

end SpreadLift

section Reduction

variable {R : Type*} [CommRing R]

theorem logGenSpread_pow_le_single (I : Ideal R) (y : R) (k : ℕ) :
    (I ⊔ Ideal.span {y}) ^ (k + 1) ≤ I * (I ⊔ Ideal.span {y}) ^ k ⊔ Ideal.span {y ^ (k + 1)} := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hI : I ≤ I ⊔ Ideal.span {y} := le_sup_left
    have hy : Ideal.span {y} ≤ I ⊔ Ideal.span {y} := le_sup_right
    calc (I ⊔ Ideal.span {y}) ^ (k + 1 + 1) = (I ⊔ Ideal.span {y}) * (I ⊔ Ideal.span {y}) ^ (k + 1) := pow_succ' _ _
      _ ≤ (I ⊔ Ideal.span {y}) * (I * (I ⊔ Ideal.span {y}) ^ k ⊔ Ideal.span {y ^ (k + 1)}) :=
          Ideal.mul_mono_right ih
      _ = I * (I * (I ⊔ Ideal.span {y}) ^ k) ⊔ I * Ideal.span {y ^ (k + 1)} ⊔
            (Ideal.span {y} * (I * (I ⊔ Ideal.span {y}) ^ k) ⊔ Ideal.span {y} * Ideal.span {y ^ (k + 1)}) := by
          rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      _ ≤ I * (I ⊔ Ideal.span {y}) ^ (k + 1) ⊔ Ideal.span {y ^ (k + 1 + 1)} := by
          have e2 : (I ⊔ Ideal.span {y}) ^ (k + 1) = (I ⊔ Ideal.span {y}) * (I ⊔ Ideal.span {y}) ^ k := pow_succ' _ k
          refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
          · refine le_sup_of_le_left (Ideal.mul_mono_right ?_)
            rw [e2]
            exact Ideal.mul_mono_left hI
          · refine le_sup_of_le_left (Ideal.mul_mono_right ?_)
            rw [← Ideal.span_singleton_pow]
            exact Ideal.pow_right_mono hy _
          · refine le_sup_of_le_left ?_
            rw [← mul_assoc, mul_comm (Ideal.span {y}) I, mul_assoc, e2]
            exact Ideal.mul_mono_right (Ideal.mul_mono_left hy)
          · refine le_sup_of_le_right ?_
            rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ']

theorem logGenSpread_reduction_single (I : Ideal R) (y : R) (n : ℕ) (hn : 1 ≤ n)
    (hy : y ^ n ∈ I * (I ⊔ Ideal.span {y}) ^ (n - 1)) :
    (I ⊔ Ideal.span {y}) ^ n = I * (I ⊔ Ideal.span {y}) ^ (n - 1) := by
  apply le_antisymm
  · have h := logGenSpread_pow_le_single I y (n - 1)
    rw [Nat.sub_add_cancel hn] at h
    refine h.trans (sup_le le_rfl ?_)
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hy
  · conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    exact Ideal.mul_mono_left le_sup_left

theorem logGenSpread_pow_mem_of_equation (I : Ideal R) (y : R) (n : ℕ) (hn : 1 ≤ n) (c : ℕ → R)
    (hc : ∀ l ∈ Finset.Icc 1 n, c l ∈ I ^ l)
    (heq : y ^ n + ∑ l ∈ Finset.Icc 1 n, c l * y ^ (n - l) = 0) :
    y ^ n ∈ I * (I ⊔ Ideal.span {y}) ^ (n - 1) := by
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.1 hl
  have h1 : c l ∈ I * (I ⊔ Ideal.span {y}) ^ (l - 1) := by
    have h := hc l hl
    have e : I ^ l = I * I ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e] at h
    exact Ideal.mul_mono_right (Ideal.pow_right_mono le_sup_left _) h
  have h2 : y ^ (n - l) ∈ (I ⊔ Ideal.span {y}) ^ (n - l) :=
    Ideal.pow_mem_pow (le_sup_right (a := I) (Ideal.mem_span_singleton_self y)) _
  have h3 := Ideal.mul_mem_mul h1 h2
  rw [mul_assoc, ← pow_add] at h3
  have : l - 1 + (n - l) = n - 1 := by omega
  rwa [this] at h3

theorem logGenSpread_reduction_trans (J I I' : Ideal R) (hJI : J ≤ I) (hII' : I ≤ I') (r s : ℕ)
    (hr : I ^ (r + 1) = J * I ^ r) (hs : I' ^ (s + 1) = I * I' ^ s) :
    I' ^ (r + s + 1) = J * I' ^ (r + s) := by
  have key : ∀ t : ℕ, I' ^ (s + t) = I ^ t * I' ^ s := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show s + (t + 1) = (s + 1) + t by omega, pow_add, hs, mul_assoc, ← pow_add, ih, ← mul_assoc,
        mul_comm I, ← pow_succ]
  apply le_antisymm
  · rw [show r + s + 1 = s + (r + 1) by omega, key, hr, mul_assoc]
    refine Ideal.mul_mono_right ?_
    rw [show r + s = r + s by rfl, pow_add]
    exact Ideal.mul_mono_left (Ideal.pow_right_mono hII' _)
  · rw [pow_succ']
    exact Ideal.mul_mono_left (hJI.trans hII')

theorem logGenSpread_reduction {m : ℕ} (J : Ideal R) (x : Fin m → R)
    (hx : ∀ i, ∃ (n : ℕ) (c : ℕ → R), 1 ≤ n ∧ (∀ l ∈ Finset.Icc 1 n, c l ∈ J ^ l) ∧
      x i ^ n + ∑ l ∈ Finset.Icc 1 n, c l * x i ^ (n - l) = 0) :
    ∃ M : ℕ, (J ⊔ Ideal.span (Set.range x)) ^ (M + 1) = J * (J ⊔ Ideal.span (Set.range x)) ^ M := by
  have main : ∀ s : Finset (Fin m), ∃ M : ℕ,
      (J ⊔ Ideal.span (x '' s)) ^ (M + 1) = J * (J ⊔ Ideal.span (x '' s)) ^ M := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i s hi ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨n, c, hn, hc, heq⟩ := hx i
      set I := J ⊔ Ideal.span (x '' s)
      have hJI : J ≤ I := le_sup_left
      have hins : J ⊔ Ideal.span (x '' ↑(insert i s)) = I ⊔ Ideal.span {x i} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
        simp only [I]
        rw [sup_comm (Ideal.span {x i}), sup_assoc]
      rw [hins]
      have hy := logGenSpread_pow_mem_of_equation I (x i) n hn c
        (fun l hl => Ideal.pow_right_mono hJI l (hc l hl)) heq
      have hs := logGenSpread_reduction_single I (x i) n hn hy
      have hs' : (I ⊔ Ideal.span {x i}) ^ (n - 1 + 1) = I * (I ⊔ Ideal.span {x i}) ^ (n - 1) := by
        rw [Nat.sub_add_cancel hn]; exact hs
      exact ⟨M + (n - 1), logGenSpread_reduction_trans J I _ hJI le_sup_left M (n - 1) hM hs'⟩
  obtain ⟨M, hM⟩ := main Finset.univ
  rw [Finset.coe_univ, Set.image_univ] at hM
  exact ⟨M, hM⟩

end Reduction

section ConeData

variable {D : Type*} [CommRing D] {a : ℕ} {ι : Type} [Fintype ι]

theorem logGenSpread_monomial_map_quot_le_pow (I : Ideal D) (Y : Fin a → D) (w : Fin a → ℚ) (e : ι → D)
    (ε : ι → ℚ) (he : ∀ j, e j ∈ I) (hw : ∀ j, w j ≤ 1) (l : ℕ) :
    (logMonomialIdeal Y w e ε (l : ℝ)).map (Ideal.Quotient.mk I) ≤
      Ideal.span (Set.range fun j => Ideal.Quotient.mk I (Y j)) ^ l := by
  rw [logMonomialIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨b, c, hr, rfl⟩, rfl⟩
  by_cases hc : ∃ j, c j ≠ 0
  · obtain ⟨j, hj⟩ := hc
    have : Ideal.Quotient.mk I (∏ j, e j ^ c j) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      refine Ideal.mul_mem_right _ _ ?_
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [ht, pow_succ]
      exact Ideal.mul_mem_left _ _ (he j)
    simp only [SetLike.mem_coe]
    rw [map_mul, this, mul_zero]
    exact Ideal.zero_mem _
  · push Not at hc
    simp only [hc, pow_zero, Finset.prod_const_one, mul_one, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero] at hr ⊢
    have hsum : l ≤ ∑ j, b j := by
      have h1 : (l : ℝ) ≤ ∑ j, (b j : ℝ) := hr.trans (Finset.sum_le_sum fun j _ => by
        have := hw j
        have h2 : ((w j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast this
        nlinarith [(Nat.cast_nonneg (b j) : (0 : ℝ) ≤ b j)])
      exact_mod_cast h1
    simp only [SetLike.mem_coe, map_prod, map_pow]
    refine Ideal.pow_le_pow_right hsum ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) _

theorem logGenSpread_monomial_le_valuative (Y : Fin a → D) (w : Fin a → ℚ) (e : ι → D) (ε : ι → ℚ) (N : ℕ)
    (nY : Fin a → ℕ) (hnY : ∀ j, (nY j : ℚ) = N * w j) (nE : ι → ℕ) (hnE : ∀ j, (N : ℚ) * ε j ≤ nE j) (l : ℕ) :
    logMonomialIdeal Y w e ε (l : ℝ) ≤
      valuativeMonomialIdeal (Fin.append Y fun k => e ((Fintype.equivFin ι).symm k))
        (Fin.append nY fun k => nE ((Fintype.equivFin ι).symm k)) (l * N) := by
  rw [logMonomialIdeal, Ideal.span_le]
  rintro _ ⟨b, c, hr, rfl⟩
  refine Ideal.subset_span ?_
  rw [Set.mem_ofPred_eq]
  refine ⟨Fin.append b fun k => c ((Fintype.equivFin ι).symm k), ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun j => nE j * c j)]
    have hr' : (l : ℚ) ≤ ∑ j, (b j : ℚ) * w j + ∑ j, (c j : ℚ) * ε j := by exact_mod_cast hr
    have h1 : ((l * N : ℕ) : ℚ) ≤ ((∑ i, nY i * b i + ∑ j, nE j * c j : ℕ) : ℚ) := by
      push_cast
      calc (l : ℚ) * N ≤ (∑ j, (b j : ℚ) * w j + ∑ j, (c j : ℚ) * ε j) * N :=
            mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg N)
        _ = ∑ j, (N * w j) * b j + ∑ j, (N * ε j) * c j := by
            rw [add_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i, (nY i : ℚ) * b i + ∑ j, (nE j : ℚ) * c j := by
            refine add_le_add (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [hnY j]))
              (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hnE j) (Nat.cast_nonneg _))
    exact_mod_cast h1
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Equiv.prod_comp (Fintype.equivFin ι).symm (fun j => e j ^ c j)]

private theorem logGenSpread_fin_append_cast {s : ℕ} (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) = fun i => ((Fin.append nY nE i : ℕ) : ℝ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

end ConeData

section ConeDataLocal

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {ι : Type} [Fintype ι]

theorem logGenSpread_isLogConeData {p₀ d : ℕ} {e : ι → O} (hO : LogLocal p₀ d O e) {m a f : ℕ}
    (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ) (ε : ι → ℚ)
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal O)
    (hdim : ringKrullDim O = ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞))
    (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (heqn : ∀ i, ∃ (n : ℕ) (c : ℕ → O), 1 ≤ n ∧ (∀ l : ℕ, c l ∈ logMonomialIdeal Y w e ε (l : ℝ)) ∧
      x i ^ n + ∑ l ∈ Finset.Icc 1 n, c l * x i ^ (n - l) = 0)
    (N : ℕ) (hN : 0 < N) (nY : Fin a → ℕ) (hnY : ∀ j, (nY j : ℚ) = N * w j) (nE : ι → ℕ)
    (hnE : ∀ j, 0 < nE j ∧ (N : ℚ) * ε j ≤ nE j) :
    IsLogConeData (e := logOFamily O e) p₀ (d + 2) (fun i => algebraMap O (logCompletion O) (x i))
      (fun j => algebraMap O (logCompletion O) (Y j)) (fun k => algebraMap O (logCompletion O) (u k)) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k)) := by
  obtain ⟨hD, -⟩ := logLocal_completion_isLogGerm hO
  have hDn : IsNoetherianRing (logCompletion O) := hD.isNoetherianRing
  have hDr : IsReduced (logCompletion O) := hD.isReduced
  set φ := algebraMap O (logCompletion O) with hφ
  have hfam : logOFamily O e = fun k => φ (e ((Fintype.equivFin ι).symm k)) := rfl
  have hrange : Set.range (logOFamily O e) = Set.range fun j => φ (e j) := by
    show Set.range ((fun j => φ (e j)) ∘ (Fintype.equivFin ι).symm) = _
    exact (Fintype.equivFin ι).symm.surjective.range_comp _
  have hgen : Ideal.span (Set.range (fun i => φ (x i)) ∪ Set.range (fun j => φ (Y j)) ∪
      Set.range (fun k => φ (u k)) ∪ Set.range (logOFamily O e)) = maximalIdeal (logCompletion O) := by
    have h := congrArg (Ideal.map φ) hm
    rw [Ideal.map_span] at h
    rw [AdicCompletion.maximalIdeal_eq_map]
    refine Eq.trans ?_ h
    rw [hrange, Set.image_union, Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp,
      ← Set.range_comp, ← Set.range_comp]
    rfl
  have hdimD : ringKrullDim (logCompletion O) = ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞) := by
    rw [Excellent.completionFacts_ringKrullDim, hdim]

  set I := (Ideal.span (Set.range (logOFamily O e))).radical with hIdef
  have heI : ∀ j, φ (e j) ∈ I := fun j =>
    Ideal.le_radical (Ideal.subset_span (hrange ▸ ⟨j, rfl⟩))
  set J := Ideal.span (Set.range (fun j => Ideal.Quotient.mk I (φ (Y j))) ∪
    Set.range (fun k => Ideal.Quotient.mk I (φ (u k)))) with hJdef
  have hmS : (maximalIdeal (logCompletion O)).map (Ideal.Quotient.mk I) =
      J ⊔ Ideal.span (Set.range fun i => Ideal.Quotient.mk I (φ (x i))) := by
    rw [← hgen]
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨v, (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | hv), rfl⟩
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
      · exact Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
      · exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨k, rfl⟩))
      · have : Ideal.Quotient.mk I v = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.subset_span hv))
        simp only [SetLike.mem_coe, this]
        exact Ideal.zero_mem _
    · refine sup_le ?_ ?_
      · rw [hJdef, Ideal.span_le]
        rintro _ (⟨j, rfl⟩ | ⟨k, rfl⟩)
        · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
        · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩)))
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
  have hred : ∃ M : ℕ, (maximalIdeal (logCompletion O)).map (Ideal.Quotient.mk I) ^ (M + 1) =
      J * (maximalIdeal (logCompletion O)).map (Ideal.Quotient.mk I) ^ M := by
    rw [hmS]
    refine logGenSpread_reduction J _ fun i => ?_
    obtain ⟨n, c, hn, hc, heq⟩ := heqn i
    refine ⟨n, fun l => Ideal.Quotient.mk I (φ (c l)), hn, fun l _ => ?_, ?_⟩
    · have h1 : φ (c l) ∈ logMonomialIdeal (fun j => φ (Y j)) w (fun j => φ (e j)) ε (l : ℝ) := by
        rw [← logGenSpread_monomial_map]; exact Ideal.mem_map_of_mem _ (hc l)
      have h2 := logGenSpread_monomial_map_quot_le_pow I (fun j => φ (Y j)) w (fun j => φ (e j)) ε heI
        (fun j => (hw j).2) l (Ideal.mem_map_of_mem _ h1)
      refine Ideal.pow_right_mono ?_ l h2
      rw [hJdef]
      exact Ideal.span_mono Set.subset_union_left
    · have := congrArg (fun v => Ideal.Quotient.mk I (φ v)) heq
      simpa [map_add, map_sum, map_mul, map_pow] using this
  have hpre : IsLogPreLift (e := logOFamily O e) (fun i => φ (x i)) (fun j => φ (Y j)) (fun k => φ (u k)) :=
    ⟨hgen, hdimD, hred⟩
  refine ⟨hD, hpre, hN, fun j => ?_, fun i => ?_, ?_⟩
  · have h1 : (0 : ℚ) < nY j := by rw [hnY j]; exact mul_pos (by exact_mod_cast hN) (hw j).1
    exact_mod_cast h1
  · rw [logGenSpread_fin_append_cast, valuativeLevel_iff_equation]
    obtain ⟨n, c, hn, hc, heq⟩ := heqn i
    refine ⟨n, fun l => φ (c l), hn, fun l => ?_, ?_⟩
    · have h1 : φ (c l) ∈ logMonomialIdeal (fun j => φ (Y j)) w (fun j => φ (e j)) ε (l : ℝ) := by
        rw [← logGenSpread_monomial_map]; exact Ideal.mem_map_of_mem _ (hc l)
      have h3 := logGenSpread_monomial_le_valuative (fun j => φ (Y j)) w (fun j => φ (e j)) ε N nY hnY nE
        (fun j => (hnE j).2) l h1
      rw [hfam]
      exact h3
    · have h2 := congrArg φ heq
      simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h2
      exact h2
  · obtain ⟨j₀⟩ := hO.nonempty
    refine Or.inl ⟨Fintype.equivFin ι j₀, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (hnE j₀).1

end ConeDataLocal

end LargeCharacteristic.Mixed

end
