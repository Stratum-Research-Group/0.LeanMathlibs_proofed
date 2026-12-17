import LargeCharacteristic.Mixed.ValuativeLevel
import LargeCharacteristic.Mixed.LogGerm.SpecialBase
import LargeCharacteristic.Mixed.LogGerm.MuDecomposition
import LargeCharacteristic.Mixed.LogGerm.SpecialConverseDD
import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogGerm.BasicMu
import LargeCharacteristic.Mixed.CompleteCatenary

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logConverse_natWeights {ι : Type*} [Fintype ι] (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ (N : ℕ) (n : ι → ℕ), 0 < N ∧ ∀ i, (n i : ℝ) = (N : ℝ) * (q i : ℝ) := by
  classical
  refine ⟨∏ i, (q i).den, fun i => ((∏ j, (q j).den) / (q i).den) * (q i).num.toNat,
    Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  have hdvd : (q i).den ∣ ∏ j, (q j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := hdvd
  have hden : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_nz
  have hnum : (((q i).num.toNat : ℕ) : ℚ) = ((q i).num : ℚ) := by
    rw [show (((q i).num.toNat : ℕ) : ℚ) = (((q i).num.toNat : ℤ) : ℚ) by norm_cast,
      Int.toNat_of_nonneg (Rat.num_nonneg.2 (hq i))]
  have h1 : (((∏ j, (q j).den) / (q i).den : ℕ) : ℚ) = c := by
    rw [hc, Nat.mul_div_cancel_left _ (q i).den_pos]
  have key : ((((∏ j, (q j).den) / (q i).den) * (q i).num.toNat : ℕ) : ℚ) =
      ((∏ j, (q j).den : ℕ) : ℚ) * q i := by
    rw [Nat.cast_mul, h1, hnum, hc, Nat.cast_mul]
    rw [← Rat.mul_den_eq_num]
    ring
  exact_mod_cast key

theorem logConverse_level_map {D R : Type*} [CommRing D] [IsReduced D] [IsNoetherianRing D]
    [CommRing R] [IsReduced R] [IsNoetherianRing R] (π : D →+* R) {a s : ℕ} (Y : Fin a → D)
    (e : Fin s → D) (w : Fin a → ℚ) (ε : Fin s → ℚ) (hw : ∀ j, 0 ≤ w j) (hε : ∀ j, 0 ≤ ε j)
    (hπ : ∀ j, 0 < ε j → π (e j) = 0) {g : D}
    (hg : g ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) (fun j => (ε j : ℝ))) 1) :
    π g ∈ valuativeLevel (fun j => π (Y j)) (fun j => (w j : ℝ)) 1 := by
  classical
  set q : Fin (a + s) → ℚ := Fin.append w ε with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i => by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simp only [q, Fin.append_left]; exact hw j
    · simp only [q, Fin.append_right]; exact hε k
  obtain ⟨N, n, hN, hn⟩ := logConverse_natWeights q hq0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have happ : Fin.append (fun j => (w j : ℝ)) (fun j => (ε j : ℝ)) = fun i => (q i : ℝ) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simp [q]
    · simp [q]
  have hg' : g ∈ valuativeLevel (Fin.append Y e) (fun i => (n i : ℝ)) N := by
    have e1 : (fun i => (n i : ℝ)) = (N : ℝ) • (fun i => (q i : ℝ)) := by
      funext i; rw [hn i, Pi.smul_apply, smul_eq_mul]
    rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne', ← happ]
    exact hg
  obtain ⟨m, c, hm, hc, heq⟩ := (valuativeLevel_iff_equation _ n N g).1 hg'
  set nY : Fin a → ℕ := fun j => n (Fin.castAdd s j) with hnY
  have hnE : ∀ k, ε k = 0 → n (Fin.natAdd a k) = 0 := fun k hk => by
    have h := hn (Fin.natAdd a k)
    simp only [q, Fin.append_right, hk, Rat.cast_zero, mul_zero] at h
    exact_mod_cast h
  have hmap : ∀ k : ℕ, ∀ h ∈ valuativeMonomialIdeal (Fin.append Y e) n k,
      π h ∈ valuativeMonomialIdeal (fun j => π (Y j)) nY k := by
    intro k h hh
    have hle : (valuativeMonomialIdeal (Fin.append Y e) n k).map π ≤
        valuativeMonomialIdeal (fun j => π (Y j)) nY k := by
      rw [valuativeMonomialIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      rw [Fin.prod_univ_add, map_mul]
      simp only [Fin.append_left, Fin.append_right, map_prod, map_pow]
      by_cases hk : ∃ k, 0 < ε k ∧ β (Fin.natAdd a k) ≠ 0
      · obtain ⟨k, hk1, hk2⟩ := hk
        have h0 : ∏ k, π (e k) ^ β (Fin.natAdd a k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hπ k hk1, zero_pow hk2])
        rw [h0, mul_zero]
        exact zero_mem _
      · push Not at hk
        refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨fun j => β (Fin.castAdd s j), ?_, rfl⟩)
        have hsplit : ∑ i, n i * β i = ∑ j, nY j * β (Fin.castAdd s j) := by
          rw [Fin.sum_univ_add]
          have h2 : ∑ k, n (Fin.natAdd a k) * β (Fin.natAdd a k) = 0 :=
            Finset.sum_eq_zero fun k _ => by
              rcases (hε k).lt_or_eq with hlt | heq0
              · rw [hk k hlt, mul_zero]
              · rw [hnE k heq0.symm, zero_mul]
          rw [h2, add_zero]
        rw [← hsplit]
        exact hβ
    exact hle (Ideal.mem_map_of_mem π hh)
  have hR : π g ∈ valuativeLevel (fun j => π (Y j)) (fun j => (nY j : ℝ)) N := by
    refine (valuativeLevel_iff_equation _ nY N (π g)).2 ⟨m, fun l => π (c l), hm,
      fun l => hmap _ _ (hc l), ?_⟩
    have := congrArg π heq
    simpa [map_add, map_sum, map_mul, map_pow] using this
  have e2 : (fun j => (nY j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, hnY]
    simp only
    rw [hn (Fin.castAdd s j)]
    simp [q]
  rw [e2, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne'] at hR
  exact hR

section Converse

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

private theorem logConverse_pow_mem {R : Type*} [CommRing R] [IsReduced R] [IsNoetherianRing R]
    {a : ℕ} (z : Fin a → R) (w : Fin a → ℚ) (hw : ∀ j, 0 < w j) {g : R}
    (hg : g ∈ valuativeLevel z (fun j => (w j : ℝ)) 1) :
    ∃ k : ℕ, g ^ k ∈ Ideal.span (Set.range z) := by
  obtain ⟨N, n, hN, hn⟩ := logConverse_natWeights w fun j => (hw j).le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hnpos : ∀ j, 0 < n j := fun j => by
    have h1 : (0 : ℝ) < (N : ℝ) * (w j : ℝ) := mul_pos hNpos (by exact_mod_cast hw j)
    rw [← hn j] at h1
    exact_mod_cast h1
  have hg' : g ∈ valuativeLevel z (fun j => (n j : ℝ)) N := by
    have e1 : (fun j => (n j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
      funext j; rw [hn j, Pi.smul_apply, smul_eq_mul]
    rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
    exact hg
  obtain ⟨m, c, -, hc, heq⟩ := (valuativeLevel_iff_equation z n N g).1 hg'
  refine ⟨m, ?_⟩
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
  have hl1 : 1 ≤ l * N := Nat.mul_pos (Finset.mem_Icc.1 hl).1 hN
  refine (show valuativeMonomialIdeal z n (l * N) ≤ Ideal.span (Set.range z) from ?_) (hc l)
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  have hpos : 0 < ∑ i, n i * β i := lt_of_lt_of_le hl1 hβ
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hbi : β i ≠ 0 := (mul_ne_zero_iff.1 hi).2
  obtain ⟨c', hc'⟩ := (dvd_pow_self (z i) hbi).trans
    (Finset.dvd_prod_of_mem (fun j => z j ^ β j) (Finset.mem_univ i))
  rw [SetLike.mem_coe, hc']
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem logConverse_component_le [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) {N : ℕ}
    (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w) (y : Ideal D) [y.IsPrime] (hJ : ∃ j, e j ∈ y)
    {M : ℕ} (hM : 0 < M)
    (hMΩ : (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w)
    (hx : ∀ i, x i ∈ y) (hY : ∀ j, Y j ∈ y) {W : Ideal D}
    (hW : (Ideal.span (e '' ↑(logSupportIn e y))).IsMinimalPrime W) : W ≤ y := by
  classical
  have hWp : W.IsPrime := hW.isPrime
  have : IsLocalRing (D ⧸ W) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsReduced D := hD.isReduced
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  have hWe : ∀ j, e j ∈ y → e j ∈ W := fun j hj =>
    hW.le (Ideal.subset_span ⟨j, by simp [logSupportIn, hj], rfl⟩)
  obtain ⟨-, hPprime, -, hPdim, -⟩ := logOmega_centre_isPrime g hD hL hMΩ
  set P := Ideal.span (Set.range x ∪ Set.range Y ∪
    {z | ∃ j, 0 < (fun j => if e j ∈ y then (M : ℝ) else 0) j ∧ z = e j}) with hPdef
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hεpos : ∀ j, 0 < (fun j => if e j ∈ y then (M : ℝ) else 0) j ↔ e j ∈ y := fun j => by
    by_cases h : e j ∈ y <;> simp [h, hMpos]
  have hPy : P ≤ y := by
    rw [hPdef, Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact hx i
    · exact hY j
    · exact (hεpos j).1 hj
  have hxW : ∀ i, Ideal.Quotient.mk W (x i) ∈
      valuativeLevel (fun j => Ideal.Quotient.mk W (Y j)) (fun j => (w j : ℝ)) 1 := fun i => by
    refine logConverse_level_map (Ideal.Quotient.mk W) Y e w
      (fun j => if e j ∈ y then (M : ℚ) else 0) (fun j => (hL.2.2.1 j).1.le)
      (fun j => by split_ifs <;> simp) (fun j hj => ?_) ?_
    · have hj' : e j ∈ y := by
        by_contra h; simp [h] at hj
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hWe j hj')
    · have h2 := hMΩ.2 i
      convert h2 using 3
      funext j
      split_ifs <;> simp
  have hYmax : Ideal.span (Set.range fun j => Ideal.Quotient.mk W (Y j)) ≤
      maximalIdeal (D ⧸ W) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have hYm : Y j ∈ maximalIdeal D := by
      rw [← hL.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    show Ideal.Quotient.mk W (Y j) ∈ maximalIdeal (D ⧸ W)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk W), Ideal.Quotient.eq] at hv
    have hWm : W ≤ maximalIdeal D := IsLocalRing.le_maximalIdeal hWp.ne_top
    have h1 : Y j * v - 1 ∈ maximalIdeal D := hWm hv
    have h2 : Y j * v ∈ maximalIdeal D := Ideal.mul_mem_right _ _ hYm
    have h3 : (1 : D) ∈ maximalIdeal D := by
      have := sub_mem h2 h1
      rwa [sub_sub_cancel] at this
    exact (IsLocalRing.maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨Qb, hQb, -⟩ := Ideal.exists_minimalPrimes_le hYmax
  have hQbp : Qb.IsPrime := hQb.1.1
  set Q := Qb.comap (Ideal.Quotient.mk W) with hQdef
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hWQ : W ≤ Q := fun z hz => by
    show Ideal.Quotient.mk W z ∈ Qb
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
    exact zero_mem _
  have hPQ : P ≤ Q := by
    rw [hPdef, Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · obtain ⟨k, hk⟩ := logConverse_pow_mem _ w (fun j => (hL.2.2.1 j).1) (hxW i)
      exact hQbp.mem_of_pow_mem k (hQb.1.2 hk)
    · exact hQb.1.2 (Ideal.subset_span ⟨j, rfl⟩)
    · exact hWQ (hWe j ((hεpos j).1 hj))
  have hcat : IsCatenaryRing (D ⧸ W) := completeCatenary_isUniversallyCatenaryRing D (D ⧸ W)
  have hsum := logBasicMu_height_add_ringKrullDim hcat Qb
  have hht : Qb.height ≤ a := by
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset
      (s := Finset.univ.image fun j => Ideal.Quotient.mk W (Y j)) (by simpa using hQb)
    exact h1.trans (by exact_mod_cast (Finset.card_image_le.trans (by simp)))
  have hWdim := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD (logSupportIn e y) hW
  have hDdim := hL.2.1
  have hQbmap : Qb = Q.map (Ideal.Quotient.mk W) :=
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Qb).symm
  have hQdim : ringKrullDim ((D ⧸ W) ⧸ Qb) = ringKrullDim (D ⧸ Q) := by
    rw [hQbmap]
    exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hWQ)
  obtain ⟨dW, hdW, hdW'⟩ := logBasicMu_withBot_add_eq (hWdim.trans hDdim)
  have hhtop : Qb.height ≠ ⊤ := ne_top_of_le_ne_top (by simp) hht
  set h := Qb.height.toNat with hh
  have hhc : (h : ℕ∞) = Qb.height := ENat.natCast_toNat hhtop
  have hha : h ≤ a := by
    have : (h : ℕ∞) ≤ a := hhc ▸ hht
    exact_mod_cast this
  rw [← hhc, hQdim, hdW, add_comm] at hsum
  obtain ⟨dQ, hdQ, hdQ'⟩ := logBasicMu_withBot_add_eq (c := h) (n := dW) (by exact_mod_cast hsum)
  have hJs : (logSupportIn e y).card ≤ s := by
    simpa using Finset.card_le_univ (logSupportIn e y)
  have hfilt : (Finset.univ.filter fun j => (fun j => if e j ∈ y then (M : ℝ) else 0) j = 0) =
      (logSupportIn e y)ᶜ := by
    ext j
    by_cases hj : e j ∈ y <;> simp [logSupportIn, hj, hMpos.ne']
  rw [hfilt, Finset.card_compl, Fintype.card_fin] at hPdim

  have hPQeq : P = Q := by
    by_contra hne
    obtain ⟨r, hrQ, hrP⟩ : ∃ r ∈ Q, r ∉ P := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hPQ hall)
    have : P.IsPrime := hPprime
    have hr0 : Ideal.Quotient.mk P r ≠ 0 := fun h0 => hrP (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hrnz : Ideal.Quotient.mk P r ∈ nonZeroDivisors (D ⧸ P) := mem_nonZeroDivisors_of_ne_zero hr0
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hrnz
    let φ : (D ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P r} →+* D ⧸ Q :=
      Ideal.Quotient.lift _ (Ideal.Quotient.factor hPQ) (fun z hz => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hrQ, mul_zero])
    have hφ : Function.Surjective φ := by
      intro z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk P z), rfl⟩
    have h2 := ringKrullDim_le_of_surjective φ hφ
    rw [hdQ] at h2
    rw [hPdim] at h1
    have h3 : ((dQ : ℕ) : WithBot ℕ∞) + 1 ≤ ((f + (s - (logSupportIn e y).card) : ℕ) : WithBot ℕ∞) :=
      (add_le_add h2 le_rfl).trans h1
    have h4 : dQ + 1 ≤ f + (s - (logSupportIn e y).card) := by exact_mod_cast h3
    omega
  exact hWQ.trans (hPQeq ▸ hPy)

private theorem logConverseNcv_mul_sup_pow_le {R : Type*} [CommRing R] (L X : Ideal R) :
    ∀ (n : ℕ) (M T : Ideal R), (∀ a b, a + b = n → M * X ^ a * L ^ b ≤ T) →
      M * (L ⊔ X) ^ n ≤ T := by
  intro n
  induction n with
  | zero =>
    intro M T h
    simpa using h 0 0 rfl
  | succ n ih =>
    intro M T h
    rw [pow_succ', ← mul_assoc, Ideal.mul_sup, Ideal.sup_mul]
    refine sup_le (ih (M * L) T fun a b hab => ?_) (ih (M * X) T fun a b hab => ?_)
    · calc M * L * X ^ a * L ^ b = M * X ^ a * L ^ (b + 1) := by ring
        _ ≤ T := h a (b + 1) (by omega)
    · calc M * X * X ^ a * L ^ b = M * X ^ (a + 1) * L ^ b := by ring
        _ ≤ T := h (a + 1) b (by omega)

private theorem logConverseNcv_step {R : Type*} [CommRing R] {P K L : Ideal R} {x : R}
    {n μ : ℕ} (hμ : 1 ≤ μ) (hL : L ≤ P) (hx : x ∈ P) (hxμ : x ^ μ ∈ K * P ^ (μ - 1))
    (hLn : L ^ (n + 1) ≤ K * P ^ n) :
    (L ⊔ Ideal.span {x}) ^ (n + μ) ≤ K * P ^ (n + μ - 1) := by
  have h := logConverseNcv_mul_sup_pow_le L (Ideal.span {x}) (n + μ) ⊤ (K * P ^ (n + μ - 1))
  rw [Ideal.top_mul] at h
  refine h fun a b hab => ?_
  rw [Ideal.top_mul, Ideal.span_singleton_pow]
  have hxa : ∀ c, Ideal.span {x ^ c} ≤ P ^ c := fun c =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow hx c)
  rcases le_or_gt μ a with ha | ha
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
    have h1 : Ideal.span {x ^ (μ + c)} ≤ K * P ^ (μ - 1) * P ^ c := by
      rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).2 hxμ) (hxa c)
    calc Ideal.span {x ^ (μ + c)} * L ^ b ≤ K * P ^ (μ - 1) * P ^ c * P ^ b :=
          Ideal.mul_mono h1 (Ideal.pow_right_mono hL b)
      _ = K * P ^ (μ - 1 + c + b) := by rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_assoc]
      _ = K * P ^ (n + μ - 1) := by congr 2; omega
  · obtain ⟨c, rfl⟩ : ∃ c, b = n + 1 + c := ⟨b - (n + 1), by omega⟩
    calc Ideal.span {x ^ a} * L ^ (n + 1 + c) = L ^ (n + 1) * (Ideal.span {x ^ a} * L ^ c) := by
          rw [pow_add]; ring
      _ ≤ K * P ^ n * (P ^ a * P ^ c) :=
          Ideal.mul_mono hLn (Ideal.mul_mono (hxa a) (Ideal.pow_right_mono hL c))
      _ = K * P ^ (n + a + c) := by rw [mul_assoc, ← pow_add, ← pow_add, add_assoc]
      _ = K * P ^ (n + μ - 1) := by congr 2; omega

private theorem logConverseNcv_reduction {R : Type*} [CommRing R] {P K : Ideal R} {m ν : ℕ}
    (hK : K ≤ P) (xs : Fin m → R) (hxs : ∀ i, xs i ∈ P)
    (hP : P = K ⊔ Ideal.span (Set.range xs)) (hxν : ∀ i, xs i ^ (ν + 1) ∈ K * P ^ ν) :
    ∃ N : ℕ, P ^ (N + 1) = K * P ^ N := by
  have key : ∀ S : Finset (Fin m), (K ⊔ Ideal.span (xs '' (S : Set (Fin m)))) ^
      (S.card * ν + 1) ≤ K * P ^ (S.card * ν) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have hL : K ⊔ Ideal.span (xs '' (S : Set (Fin m))) ≤ P :=
        sup_le hK (Ideal.span_le.2 (by rintro _ ⟨j, -, rfl⟩; exact hxs j))
      have h := logConverseNcv_step (μ := ν + 1) (by omega) hL (hxs i)
        (by rw [Nat.add_sub_cancel]; exact hxν i) ih
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert,
        Finset.card_insert_of_notMem hi, sup_comm (Ideal.span {xs i}), ← sup_assoc]
      have e1 : (S.card + 1) * ν + 1 = S.card * ν + (ν + 1) := by ring
      have e2 : (S.card + 1) * ν = S.card * ν + (ν + 1) - 1 := by
        rw [← add_assoc, Nat.add_sub_cancel]; ring
      rw [e1, e2]
      exact h
  refine ⟨(Finset.univ : Finset (Fin m)).card * ν, le_antisymm ?_ ?_⟩
  · have h := key Finset.univ
    rwa [Finset.coe_univ, Set.image_univ, ← hP] at h
  · rw [pow_succ']
    exact Ideal.mul_mono_left hK

private theorem logConverseNcv_liftReduction (hD : IsLogGerm D e p₀ N₀) {m a f : ℕ}
    {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hxS : ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1) :
    ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range fun i => logStratumMk D e (Fin.append Y u i)) *
        (maximalIdeal D).map (logStratumMk D e) ^ M := by
  classical
  have := hD.isNoetherianRing
  have : IsReduced (logStratum D e) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  set π := logStratumMk D e with hπ
  set P := (maximalIdeal D).map π with hP
  set K := Ideal.span (Set.range fun i => π (Fin.append Y u i)) with hK
  have hmemD : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e,
      z ∈ maximalIdeal D := fun z hz => hspan ▸ Ideal.subset_span hz
  have hYK : ∀ j, π (Y j) ∈ K := fun j =>
    Ideal.subset_span ⟨Fin.castAdd f j, by simp⟩
  have huK : ∀ k, π (u k) ∈ K := fun k =>
    Ideal.subset_span ⟨Fin.natAdd a k, by simp⟩
  have hKP : K ≤ P := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    show π (Fin.append Y u i) ∈ P
    refine Ideal.mem_map_of_mem _ ?_
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hmemD _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]; exact hmemD _ (Or.inl (Or.inr ⟨k, rfl⟩)))
  have hxP : ∀ i, π (x i) ∈ P := fun i =>
    Ideal.mem_map_of_mem _ (hmemD _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
  have hPeq : P = K ⊔ Ideal.span (Set.range fun i => π (x i)) := by
    refine le_antisymm ?_ (sup_le hKP (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hxP i)))
    rw [hP, ← hspan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    · exact Ideal.mem_sup_left (hYK j)
    · exact Ideal.mem_sup_left (huK k)
    · have h0 : π (e j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩))
      rw [SetLike.mem_coe, h0]
      exact zero_mem _
  obtain ⟨N, n, hN, hn⟩ := logConverse_natWeights w (fun j => (hw j).1.le)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hnN : ∀ j, n j ≤ N := fun j => by
    have h1 : ((w j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (hw j).2
    have h2 : (n j : ℝ) ≤ N := by
      rw [hn j]
      calc (N : ℝ) * (w j : ℝ) ≤ N * 1 := mul_le_mul_of_nonneg_left h1 hNpos.le
        _ = N := mul_one _
    exact_mod_cast h2
  have hmono : ∀ l, valuativeMonomialIdeal (fun j => π (Y j)) n (l * N) ≤ K ^ l := by
    intro l
    rw [valuativeMonomialIdeal, Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    have hl : l ≤ ∑ j, β j := by
      have h1 : ∑ j, n j * β j ≤ ∑ j, N * β j :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hnN j)
      rw [← Finset.mul_sum] at h1
      have h2 : N * l ≤ N * ∑ j, β j := by rw [mul_comm N l]; exact hβ.trans h1
      exact Nat.le_of_mul_le_mul_left h2 hN
    have hmem : ∏ j, π (Y j) ^ β j ∈ K ^ (∑ j, β j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (hYK j) _
    exact Ideal.pow_le_pow_right hl hmem
  have hrel : ∀ i, ∃ μ, 1 ≤ μ ∧ π (x i) ^ μ ∈ K * P ^ (μ - 1) := by
    intro i
    have hg : π (x i) ∈ valuativeLevel (fun j => π (Y j)) (fun j => (n j : ℝ)) N := by
      have e1 : (fun j => (n j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
        funext j; rw [hn j, Pi.smul_apply, smul_eq_mul]
      rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
      exact hxS i
    obtain ⟨μ, c, hμ, hc, heq⟩ := (valuativeLevel_iff_equation _ n N _).1 hg
    refine ⟨μ, hμ, ?_⟩
    rw [eq_neg_of_add_eq_zero_left heq]
    refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
    obtain ⟨hl1, hlμ⟩ := Finset.mem_Icc.1 hl
    have h1 : c l ∈ K * P ^ (l - 1) := by
      have h3 := hmono l (hc l)
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [pow_succ'] at h3
      rw [Nat.add_sub_cancel]
      exact Ideal.mul_mono_right (Ideal.pow_right_mono hKP l') h3
    have h2 := Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow (hxP i) (μ - l))
    rw [mul_assoc, ← pow_add] at h2
    rwa [show l - 1 + (μ - l) = μ - 1 by omega] at h2
  choose μ hμ1 hμ using hrel
  have hνx : ∀ i, π (x i) ^ ((∑ j, μ j) + 1) ∈ K * P ^ (∑ j, μ j) := fun i => by
    have hle : μ i ≤ (∑ j, μ j) + 1 := by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
      omega
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
    rw [hc, pow_add]
    have h4 := Ideal.mul_mem_mul (hμ i) (Ideal.pow_mem_pow (hxP i) c)
    rw [mul_assoc, ← pow_add] at h4
    have e3 : ∑ j, μ j = μ i - 1 + c := by have := hμ1 i; omega
    rw [e3]
    exact h4
  exact logConverseNcv_reduction hKP _ hxP hPeq hνx

private theorem logConverseNcv_maximal_le {n M : ℕ} (t : Fin n → D)
    (hred : (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range fun i => logStratumMk D e (t i)) *
        (maximalIdeal D).map (logStratumMk D e) ^ M)
    (Q : Ideal D) [hQ : Q.IsPrime] (hQt : ∀ i, t i ∈ Q) (hQe : ∀ k, e k ∈ Q) :
    maximalIdeal D ≤ Q := by
  intro z hz
  have h1 := Ideal.pow_mem_pow (Ideal.mem_map_of_mem (logStratumMk D e) hz) (M + 1)
  rw [hred] at h1
  have h2 : logStratumMk D e (z ^ (M + 1)) ∈
      (Ideal.span (Set.range t)).map (logStratumMk D e) := by
    rw [map_pow, Ideal.map_span, ← Set.range_comp]
    exact (Ideal.mul_le_left (I := Ideal.span (Set.range fun i => logStratumMk D e (t i)))
      (J := (maximalIdeal D).map (logStratumMk D e) ^ M)) h1
  obtain ⟨z', hz', hzz⟩ := (Ideal.mem_map_iff_of_surjective (logStratumMk D e)
    Ideal.Quotient.mk_surjective).1 h2
  have h3 : z ^ (M + 1) - z' ∈ (Ideal.span (Set.range e)).radical :=
    Ideal.Quotient.eq.1 hzz.symm
  have hradQ : (Ideal.span (Set.range e)).radical ≤ Q :=
    hQ.radical_le_iff.2 (Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hQe k))
  have hz'Q : z' ∈ Q := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hQt i) hz'
  refine hQ.mem_of_pow_mem (M + 1) ?_
  have h4 := Q.add_mem (hradQ h3) hz'Q
  rwa [sub_add_cancel] at h4

private theorem logConverseNcv_cancel {z : WithBot ℕ∞} {m : ℕ}
    (h : z + 1 = ((m + 1 : ℕ) : WithBot ℕ∞)) : z = (m : WithBot ℕ∞) := by
  induction z using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h.symm (WithBot.natCast_ne_bot _)
  | coe z =>
    induction z using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) = (((m + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add, WithBot.coe_one]
        exact_mod_cast h
      rw [top_add] at h2
      exact ENat.top_ne_natCast _ (WithBot.coe_injective h2)
    | coe z =>
      have h2 : ((z + 1 : ℕ) : WithBot ℕ∞) = ((m + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
      have h3 : z + 1 = m + 1 := by exact_mod_cast h2
      have h4 : z = m := by omega
      subst h4
      rfl

theorem logConverse_liftProjection [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) {N : ℕ}
    (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w) (j₀ : Fin s) :
    ∃ (κ : Type u) (_ : Field κ)
      (ψ : MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀}),
      ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞) ∧ Function.Injective ψ ∧ ψ.Finite ∧
      (∀ z : D ⧸ Ideal.span {e j₀}, ∃! c : κ,
        z - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)) ∧
      (∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)) ∧
      (∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k)) ∧
      (∀ j, ψ (MvPowerSeries.X (Sum.inl (Fin.castAdd f j))) = Ideal.Quotient.mk _ (Y j)) ∧
      (∀ k, ψ (MvPowerSeries.X (Sum.inl (Fin.natAdd a k))) = Ideal.Quotient.mk _ (u k)) ∧
      (letI := ψ.toModule;
        genericRank (MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ)
          (D ⧸ Ideal.span {e j₀})) = logMu D e := by
  have := hD.isAdicComplete
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  obtain ⟨hspan, hdim, hw, -, hxS⟩ := hL
  have hmemD : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e,
      z ∈ maximalIdeal D := fun z hz => hspan ▸ Ideal.subset_span hz
  obtain ⟨M, hred⟩ := logConverseNcv_liftReduction hD hspan hw hxS
  set t : Fin (a + f) → D := Fin.append Y u with htdef
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · rw [htdef, Fin.append_left]; exact hmemD _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [htdef, Fin.append_right]; exact hmemD _ (Or.inl (Or.inr ⟨k, rfl⟩))

  have hne : Ideal.span {e j₀} ≠ ⊤ := fun h =>
    (mem_maximalIdeal _).1 (hD.mem_maximalIdeal j₀) (Ideal.span_singleton_eq_top.1 h)
  letI : IsLocalRing (D ⧸ Ideal.span {e j₀}) := sepFinite_quotient_isLocalRing _ hne
  have : IsAdicComplete (maximalIdeal (D ⧸ Ideal.span {e j₀})) (D ⧸ Ideal.span {e j₀}) :=
    sepFinite_quotient_isAdicComplete _ hne
  have hmA : (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j₀})) =
      maximalIdeal (D ⧸ Ideal.span {e j₀}) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hpA : ((p : ℕ) : D) ∈ Ideal.span {e j₀} := by
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h]; exact Ideal.zero_mem _
    · exact h j₀
  have : CharP (D ⧸ Ideal.span {e j₀}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact hpA)
  have : CharP (ResidueField (D ⧸ Ideal.span {e j₀})) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (residue _), ← map_natCast (Ideal.Quotient.mk _),
        Ideal.Quotient.eq_zero_iff_mem.mpr hpA, map_zero])
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D ⧸ Ideal.span {e j₀})

  let σ := Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}
  let m' := Fintype.card σ
  let eσ : σ ≃ Fin m' := Fintype.equivFin σ
  let yσ : σ → D ⧸ Ideal.span {e j₀} :=
    Sum.elim (fun i => Ideal.Quotient.mk _ (t i)) (fun k => Ideal.Quotient.mk _ (e k.1))
  have hyσ : ∀ v, yσ v ∈ maximalIdeal (D ⧸ Ideal.span {e j₀}) := by
    rw [← hmA]
    rintro (i | k)
    · exact Ideal.mem_map_of_mem _ (htm i)
    · exact Ideal.mem_map_of_mem _ (hD.mem_maximalIdeal k.1)
  let yv : Fin m' → D ⧸ Ideal.span {e j₀} := fun i => yσ (eσ.symm i)
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ :=
    substitution_existsUnique ι (maximalIdeal (D ⧸ Ideal.span {e j₀})) yv (fun i => hyσ _)
  have hm' : m' = (a + f) + (s - 1) := by
    simp only [m', σ, Fintype.card_sum, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hn : ringKrullDim (D ⧸ Ideal.span {e j₀}) = (m' : WithBot ℕ∞) := by
    have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (logBasicMu_mem_nonZeroDivisors hD j₀) (hD.mem_maximalIdeal j₀)
    have hs := j₀.pos
    rw [hdim, show a + f + s = m' + 1 by omega] at h1
    exact logConverseNcv_cancel (by exact_mod_cast h1)
  have hrad : (Ideal.span (Set.range yv)).radical = maximalIdeal (D ⧸ Ideal.span {e j₀}) := by
    refine le_antisymm ((maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hyσ _))) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hPy, hP⟩ => ?_
    have hmemP : ∀ v, yσ v ∈ P := fun v =>
      hPy (Ideal.subset_span ⟨eσ v, by simp [yv]⟩)
    have hQ : (P.comap (Ideal.Quotient.mk (Ideal.span {e j₀}))).IsPrime := Ideal.IsPrime.comap _
    have hQe : ∀ k, e k ∈ P.comap (Ideal.Quotient.mk (Ideal.span {e j₀})) := by
      intro k
      by_cases hk : k = j₀
      · rw [hk, Ideal.mem_comap,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
        exact P.zero_mem
      · exact hmemP (Sum.inr ⟨k, hk⟩)
    have hQt : ∀ i, t i ∈ P.comap (Ideal.Quotient.mk (Ideal.span {e j₀})) :=
      fun i => hmemP (Sum.inl i)
    have hmQ := logConverseNcv_maximal_le t hred _ hQt hQe
    rw [← hmA, Ideal.map_le_iff_le_comap]
    exact hmQ
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn yv (fun i => hyσ _) hrad Φ hΦC hΦX
  let ψ : MvPowerSeries σ (ResidueField (D ⧸ Ideal.span {e j₀})) →+* D ⧸ Ideal.span {e j₀} :=
    Φ.comp (MvPowerSeries.renameEquiv _ eσ).toRingEquiv.toRingHom
  have hψC : ∀ c, ψ (MvPowerSeries.C c) = ι c := fun c => by
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.C c)) = ι c
    rw [MvPowerSeries.rename_C]
    exact RingHom.congr_fun hΦC c
  have hψX : ∀ v, ψ (MvPowerSeries.X v) = yσ v := fun v => by
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.X v)) = yσ v
    rw [MvPowerSeries.rename_X, hΦX]
    simp only [yv, Equiv.symm_apply_apply]
  have hψinj : Function.Injective ψ := hinj.comp (MvPowerSeries.renameEquiv _ eσ).injective
  have hψfin : ψ.Finite :=
    hfin.comp (RingHom.Finite.of_surjective _ (MvPowerSeries.renameEquiv _ eσ).surjective)
  have hCl : ∀ z : D ⧸ Ideal.span {e j₀}, ∃! c : ResidueField (D ⧸ Ideal.span {e j₀}),
      z - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _) := by
    intro z
    refine ⟨residue _ z, ?_, fun c hc => ?_⟩
    · beta_reduce
      rw [hψC, hmA, ← residue_eq_zero_iff, map_sub, hι, sub_self]
    · beta_reduce at hc
      rw [hψC, hmA, ← residue_eq_zero_iff, map_sub, hι, sub_eq_zero] at hc
      exact hc.symm
  have hXm : ∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈
      (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j₀})) := fun i => by
    rw [hψX]
    exact Ideal.mem_map_of_mem _ (htm i)
  have hXe : ∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k) := fun k => by
    rw [hψX]
    rfl
  have hmem : (letI := ψ.toModule;
      genericRank (MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀})
        (ResidueField (D ⧸ Ideal.span {e j₀}))) (D ⧸ Ideal.span {e j₀})) ∈ logMuRanks D e :=
    ⟨j₀, _, inferInstance, a + f, ψ, hdim, hψinj, hψfin, hCl, hXm, hXe,
      ⟨t, fun i => (hψX (Sum.inl i)).symm, M, hred⟩, rfl⟩
  refine ⟨ResidueField (D ⧸ Ideal.span {e j₀}), inferInstance, ψ, hdim, hψinj, hψfin, hCl, hXm,
    hXe, fun j => ?_, fun k => ?_, logMu_eq_of_mem hD j₀.pos hmem⟩
  · rw [hψX]
    simp [yσ, t]
  · rw [hψX]
    simp [yσ, t]

private theorem logConverseNcv_eval_surjective {A R : Type*} [CommRing A] [IsLocalRing A]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (φ : A →+* R) (hfin : φ.Finite) {m : ℕ}
    (xs : Fin m → R) (hxs : ∀ i, xs i ∈ maximalIdeal R)
    (hres : ∀ r : R, ∃ c : A, r - φ c ∈ maximalIdeal R)
    (hmax : maximalIdeal R ≤ Ideal.span (Set.range xs) ⊔ (maximalIdeal A).map φ)
    (hrad : maximalIdeal R ≤ ((maximalIdeal A).map φ).radical) :
    Function.Surjective (MvPolynomial.eval₂Hom φ xs) := by
  letI := φ.toAlgebra
  have : Module.Finite A R := hfin
  set I := (maximalIdeal A).map φ with hI
  set N := Algebra.adjoin A (Set.range xs) with hN
  let Q : ℕ → Submodule A R := fun j =>
    Subalgebra.toSubmodule N ⊔ (maximalIdeal R ^ j).restrictScalars A ⊔ I.restrictScalars A
  have hNQ : ∀ j, ∀ z ∈ N, z ∈ Q j := fun j z hz =>
    Submodule.mem_sup_left (Submodule.mem_sup_left hz)
  have hPQ : ∀ j, ∀ z ∈ maximalIdeal R ^ j, z ∈ Q j := fun j z hz =>
    Submodule.mem_sup_left (Submodule.mem_sup_right hz)
  have hIQ : ∀ j, ∀ z ∈ I, z ∈ Q j := fun j z hz => Submodule.mem_sup_right hz
  have hdec : ∀ j, ∀ z ∈ Q j, ∃ n ∈ N, ∃ r ∈ maximalIdeal R ^ j, ∃ c ∈ I, z = n + r + c := by
    intro j z hz
    obtain ⟨y1, hy1, c, hc, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨n, hn, r, hr, rfl⟩ := Submodule.mem_sup.1 hy1
    exact ⟨n, hn, r, hr, c, hc, rfl⟩
  have hxN : ∀ i, xs i ∈ N := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hmulx : ∀ j, ∀ z ∈ Q j, ∀ i, z * xs i ∈ Q (j + 1) := by
    intro j z hz i
    obtain ⟨n, hn, r, hr, c, hc, rfl⟩ := hdec j z hz
    rw [add_mul, add_mul]
    refine add_mem (add_mem (hNQ _ _ (N.mul_mem hn (hxN i))) (hPQ _ _ ?_))
      (hIQ _ _ (I.mul_mem_right _ hc))
    rw [pow_succ]
    exact Ideal.mul_mem_mul hr (hxs i)
  have step : ∀ j, ∀ z ∈ maximalIdeal R ^ j, z ∈ Q (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro z _
      obtain ⟨c, hc⟩ := hres z
      rw [← sub_add_cancel z (φ c)]
      exact add_mem (hPQ _ _ (by simpa using hc)) (hNQ _ _ (N.algebraMap_mem c))
    | succ j ih =>
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun u v hu hv => add_mem hu hv)
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 (hmax hb)
      rw [mul_add]
      refine add_mem ?_ (hIQ _ _ (I.mul_mem_left _ hb2))
      clear hb
      induction hb1 using Submodule.span_induction generalizing a with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        exact hmulx _ _ (ih a ha) i
      | zero => rw [mul_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [mul_add]; exact add_mem (hu a ha) (hv a ha)
      | smul c u _ hu =>
        rw [smul_eq_mul, ← mul_assoc]
        exact hu (a * c) (Ideal.mul_mem_right _ _ ha)
  have hall : ∀ j, ∀ z : R, z ∈ Q j := by
    intro j
    induction j with
    | zero => intro z; exact hPQ 0 z (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    | succ j ih =>
      intro z
      obtain ⟨n, hn, r, hr, c, hc, rfl⟩ := hdec j z (ih z)
      exact add_mem (add_mem (hNQ _ _ hn) (step j r hr)) (hIQ _ _ hc)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hrad
    (IsNoetherian.noetherian _)
  have htop : (⊤ : Submodule A R) ≤ Subalgebra.toSubmodule N ⊔ (maximalIdeal A) • ⊤ := by
    intro z _
    obtain ⟨n, hn, r, hr, c, hc, rfl⟩ := hdec k z (hall k z)
    rw [Ideal.smul_top_eq_map]
    exact add_mem (add_mem (Submodule.mem_sup_left hn) (Submodule.mem_sup_right (hk hr)))
      (Submodule.mem_sup_right hc)
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) htop
  intro z
  have hz : z ∈ N := hle (Submodule.mem_top : z ∈ (⊤ : Submodule A R))
  rw [hN, Algebra.adjoin_range_eq_range_aeval] at hz
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 hz
  exact ⟨q, hq⟩

private def logConverseNcv_seriesEquiv {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) : MvPowerSeries τ κ' ≃+* MvPowerSeries σ κ :=
  (RingEquiv.ofRingHom (MvPowerSeries.map (lk : κ' →+* κ)) (MvPowerSeries.map (lk.symm : κ →+* κ'))
    (by ext f d; simp) (by ext f d; simp)).trans (MvPowerSeries.renameEquiv κ eσ).toRingEquiv

private theorem logConverseNcv_seriesEquiv_C {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) (c : κ') :
    logConverseNcv_seriesEquiv lk eσ (MvPowerSeries.C c) = MvPowerSeries.C (lk c) := by
  simp [logConverseNcv_seriesEquiv, MvPowerSeries.map_C]

private theorem logConverseNcv_seriesEquiv_X {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) (i : τ) :
    logConverseNcv_seriesEquiv lk eσ (MvPowerSeries.X i) = MvPowerSeries.X (eσ i) := by
  simp [logConverseNcv_seriesEquiv, MvPowerSeries.map_X]

private theorem logConverseNcv_cancelAdd {z : WithBot ℕ∞} {m c : ℕ}
    (h : z + (c : WithBot ℕ∞) = ((m + c : ℕ) : WithBot ℕ∞)) : z = (m : WithBot ℕ∞) := by
  induction z using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h.symm (WithBot.natCast_ne_bot _)
  | coe z =>
    induction z using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : (((⊤ : ℕ∞) + (c : ℕ∞) : ℕ∞) : WithBot ℕ∞) = (((m + c : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add]
        exact_mod_cast h
      rw [top_add] at h2
      exact ENat.top_ne_natCast _ (WithBot.coe_injective h2)
    | coe z =>
      have h3 : z + c = m + c := by exact_mod_cast h
      have h4 : z = m := by omega
      subst h4
      rfl

theorem logConverse_localMu_eq [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) {N : ℕ}
    (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w) (y : Ideal D) [y.IsPrime] {j₀ : Fin s}
    (hj₀ : j₀ ∈ logSupportIn e y) {M : ℕ} (hM : 0 < M)
    (hMΩ : (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w)
    (hx : ∀ i, x i ∈ y) (hY : ∀ j, Y j ∈ y) {κ : Type u} [Field κ]
    (ψ : MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀})
    (hψinj : Function.Injective ψ) (hψfin : ψ.Finite)
    (hψC : ∀ z : D ⧸ Ideal.span {e j₀}, ∃! c : κ,
      z - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _))
    (hψe : ∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    (hψY : ∀ j, ψ (MvPowerSeries.X (Sum.inl (Fin.castAdd f j))) = Ideal.Quotient.mk _ (Y j))
    (hψu : ∀ k, ψ (MvPowerSeries.X (Sum.inl (Fin.natAdd a k))) = Ideal.Quotient.mk _ (u k))
    {W : Ideal D} (hW : (Ideal.span (e '' ↑(logSupportIn e y))).IsMinimalPrime W) (hWy : W ≤ y) :
    muDecompLocalMu D y W hWy = muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) := by
  classical
  have := hW.isPrime
  have := muDecomp_quot_isLocalRing D W
  have := hD.isAdicComplete
  have := hD.infinite_residueField
  have := hD.isReduced
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  obtain ⟨hspan, hdim, hw, -, -⟩ := hL
  set J := logSupportIn e y with hJdef
  have hJy : ∀ k, k ∈ J ↔ e k ∈ y := fun k => by simp [hJdef, logSupportIn]
  have hsp : Ideal.span {e j₀} ≤ W := muDecomp_span_le D e hj₀ hW
  have hJW : ∀ k ∈ J, e k ∈ W := fun k hk =>
    hW.le (Ideal.subset_span (Set.mem_image_of_mem e hk))
  have hmemD : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e,
      z ∈ maximalIdeal D := fun z hz => hspan ▸ Ideal.subset_span hz

  set S := D ⧸ W with hSdef
  have : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing _
  have : IsAdicComplete (maximalIdeal S) S :=
    sepFinite_quotient_isAdicComplete W (Ideal.IsPrime.ne_top inferInstance)
  have : IsDomain S := Ideal.Quotient.isDomain W
  have hmS : (maximalIdeal D).map (Ideal.Quotient.mk W) = maximalIdeal S :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmemS : ∀ d ∈ maximalIdeal D, Ideal.Quotient.mk W d ∈ maximalIdeal S := fun d hd =>
    hmS ▸ Ideal.mem_map_of_mem _ hd
  set φ := muDecompSubMap D e hj₀ ψ W hsp with hφdef
  have hfac : ∀ z ∈ (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j₀})),
      Ideal.Quotient.factor hsp z ∈ maximalIdeal S := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
    rw [Ideal.Quotient.factor_mk]
    exact hmemS d hd
  have hφC : ∀ c, φ (MvPowerSeries.C c) = Ideal.Quotient.factor hsp (ψ (MvPowerSeries.C c)) := by
    intro c
    simp [hφdef, muDecompSubMap]
  have hφX : ∀ v, φ (MvPowerSeries.X v) =
      Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (muDecompVarEmb (n := a + f) hj₀ v))) := by
    intro v
    simp [hφdef, muDecompSubMap]
  have hφY : ∀ j, φ (MvPowerSeries.X (Sum.inl (Fin.castAdd f j))) = Ideal.Quotient.mk W (Y j) := by
    intro j
    rw [hφX]
    simp only [muDecompVarEmb, Sum.map_inl, id]
    rw [hψY, Ideal.Quotient.factor_mk]
  have hφU : ∀ k, φ (MvPowerSeries.X (Sum.inl (Fin.natAdd a k))) = Ideal.Quotient.mk W (u k) := by
    intro k
    rw [hφX]
    simp only [muDecompVarEmb, Sum.map_inl, id]
    rw [hψu, Ideal.Quotient.factor_mk]
  have hφE : ∀ k (hk : k ∉ J), φ (MvPowerSeries.X (Sum.inr ⟨k, hk⟩)) = Ideal.Quotient.mk W (e k) := by
    intro k hk
    rw [hφX]
    simp only [muDecompVarEmb, Sum.map_inr]
    rw [hψe, Ideal.Quotient.factor_mk]
  have hφm : ∀ v, φ (MvPowerSeries.X v) ∈ maximalIdeal S := by
    rintro (i | ⟨k, hk⟩)
    · refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · rw [hφY]; exact hmemS _ (hmemD _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
      · rw [hφU]; exact hmemS _ (hmemD _ (Or.inl (Or.inr ⟨k, rfl⟩)))
    · rw [hφE]; exact hmemS _ (hD.mem_maximalIdeal k)

  let f0 : κ →+* ResidueField S := (residue S).comp (φ.comp MvPowerSeries.C)
  have hf0 : Function.Bijective f0 := by
    refine ⟨f0.injective, fun b => ?_⟩
    obtain ⟨z, rfl⟩ := residue_surjective b
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc, -⟩ := hψC (Ideal.Quotient.mk _ d)
    refine ⟨c, ?_⟩
    have h1 := hfac _ hc
    rw [map_sub, Ideal.Quotient.factor_mk] at h1
    simp only [f0, RingHom.comp_apply]
    rw [hφC c, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact h1
  let lam : κ ≃+* ResidueField S := RingEquiv.ofBijective f0 hf0

  let σ' := Fin (a + f) ⊕ {k : Fin s // k ∉ J}
  let m' := Fintype.card σ'
  let eσ : Fin m' ≃ σ' := (Fintype.equivFin σ').symm
  let θ : MvPowerSeries (Fin m') (ResidueField S) ≃+* MvPowerSeries σ' κ :=
    logConverseNcv_seriesEquiv lam.symm eσ
  let Φ : MvPowerSeries (Fin m') (ResidueField S) →+* S := φ.comp (θ : _ →+* _)
  have hΦC : ∀ c, residue S (Φ (MvPowerSeries.C c)) = c := by
    intro c
    simp only [Φ, RingHom.comp_apply, RingEquiv.coe_toRingHom, θ, logConverseNcv_seriesEquiv_C]
    exact lam.apply_symm_apply c
  have hΦX : ∀ i, Φ (MvPowerSeries.X i) = φ (MvPowerSeries.X (eσ i)) := by
    intro i
    simp only [Φ, RingHom.comp_apply, RingEquiv.coe_toRingHom, θ, logConverseNcv_seriesEquiv_X]
  have hΦv : ∀ v, Φ (MvPowerSeries.X (eσ.symm v)) = φ (MvPowerSeries.X v) := by
    intro v
    rw [hΦX, Equiv.apply_symm_apply]
  let tt : Fin m' → S := fun i => Φ (MvPowerSeries.X i)
  have htt : ∀ i, tt i ∈ maximalIdeal S := fun i => by
    simp only [tt]
    rw [hΦX]
    exact hφm _

  have hJs : J.card ≤ s := by simpa using Finset.card_le_univ J
  have hcard : m' = (a + f) + (s - J.card) := by
    simp only [m', σ', Fintype.card_sum, Fintype.card_fin]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hn : ringKrullDim S = (m' : WithBot ℕ∞) := by
    have h1 := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD J hW
    rw [hdim, show a + f + s = m' + J.card by omega] at h1
    exact logConverseNcv_cancelAdd h1

  have hradS : (Ideal.span (Set.range tt)).radical = maximalIdeal S := by
    refine le_antisymm ((maximalIdeal.isMaximal S).isPrime.radical_le_iff.mpr
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact htt i))) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hPt, hP⟩ => ?_
    let χ : MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ →+* S :=
      (Ideal.Quotient.factor hsp).comp ψ
    have hχfin : χ.Finite :=
      (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hsp)).comp hψfin
    have hmemP : ∀ v, φ (MvPowerSeries.X v) ∈ P := fun v => by
      rw [← hΦv]
      exact hPt (Ideal.subset_span ⟨eσ.symm v, rfl⟩)
    have hcomap : P.comap χ = maximalIdeal _ := by
      refine le_antisymm (le_maximalIdeal (Ideal.IsPrime.comap χ (hK := hP)).ne_top) ?_
      rw [lengthBounds_maximalIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      show χ (MvPowerSeries.X v) ∈ P
      rcases v with i | ⟨k, hk⟩
      · have h := hmemP (Sum.inl i)
        rw [hφX] at h
        exact h
      · by_cases hkJ : k ∈ J
        · show Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (Sum.inr ⟨k, hk⟩))) ∈ P
          rw [hψe, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (hJW k hkJ)]
          exact P.zero_mem
        · have h := hmemP (Sum.inr ⟨k, hkJ⟩)
          rw [hφX] at h
          exact h
    have hPmax : P.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' χ hχfin.to_isIntegral P ?_
      rw [hcomap]
      exact maximalIdeal.isMaximal _
    exact le_of_eq (IsLocalRing.eq_maximalIdeal hPmax).symm
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective (Φ.comp MvPowerSeries.C) hΦC hn tt htt hradS Φ rfl
    (fun _ => rfl)
  have hproj : IsProjection S Φ :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := hΦC
      finite := hfin }

  have hrank : projectionRank S Φ = muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) := by
    have hφfin : φ.Finite := by
      have h : φ = Φ.comp (θ.symm : _ →+* _) := by
        ext z
        simp [Φ]
      rw [h]
      exact hfin.comp (RingHom.Finite.of_surjective _ θ.symm.surjective)
    unfold projectionRank muDecompSubRank
    exact logTransport_genericRank_base θ φ hφfin

  have hinfS : Infinite (ResidueField S) := by
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
    exact Infinite.of_injective _ (IsLocalRing.ResidueField.map (Ideal.Quotient.mk W)).injective
  have hDD : IsClassDD S :=
    { isNoetherianRing := inferInstance
      isAdicComplete := inferInstance
      infinite_residueField := hinfS
      exists_projection := ⟨m', Φ, hproj, fun v d hvd => by
        rcases mul_eq_zero.mp hvd with h | h
        · exact Or.inl (hinj (by rw [h, map_zero]))
        · exact Or.inr h⟩ }
  have hpW : ((p : ℕ) : D) ∈ W := by
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h]; exact W.zero_mem
    · exact hsp (h j₀)
  have : CharP (ResidueField S) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue S), ← map_natCast (Ideal.Quotient.mk W),
      Ideal.Quotient.eq_zero_iff_mem.2 hpW, map_zero])

  let xS : Fin m → S := fun i => Ideal.Quotient.mk W (x i)
  have hxm : ∀ i, xS i ∈ maximalIdeal S := fun i =>
    hmemS _ (hmemD _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
  let Yv : Fin a → Fin m' := fun j => eσ.symm (Sum.inl (Fin.castAdd f j))
  have hΦY : (fun j => Φ (MvPowerSeries.X (Yv j))) = fun j => Ideal.Quotient.mk W (Y j) := by
    funext j
    simp only [Yv]
    rw [hΦv, hφY]

  have hlev : ∀ i, xS i ∈ valuativeLevel (fun j => Φ (MvPowerSeries.X (Yv j)))
      (fun j => (w j : ℝ)) 1 := by
    intro i
    rw [hΦY]
    let ε : Fin s → ℚ := fun j => if e j ∈ y then (M : ℚ) else 0
    have hεR : (fun j => ((ε j : ℚ) : ℝ)) = fun j => if e j ∈ y then (M : ℝ) else 0 := by
      funext j
      simp only [ε]
      split_ifs <;> simp
    have hε0 : ∀ j, 0 ≤ ε j := fun j => by
      simp only [ε]
      split_ifs
      · exact_mod_cast Nat.zero_le M
      · exact le_rfl
    have hπ : ∀ j, 0 < ε j → Ideal.Quotient.mk W (e j) = 0 := by
      intro j hj
      have hjy : e j ∈ y := by
        by_contra hn
        simp only [ε, if_neg hn, lt_self_iff_false] at hj
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hJW j ((hJy j).2 hjy))
    have hg : x i ∈ valuativeLevel (Fin.append Y e)
        (Fin.append (fun j => (w j : ℝ)) (fun j => (ε j : ℝ))) 1 := by
      rw [hεR]
      exact hMΩ.2 i
    exact logConverse_level_map (Ideal.Quotient.mk W) Y e w ε (fun j => (hw j).1.le) hε0 hπ hg

  have hXmax : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin m') (ResidueField S)) ∈
      maximalIdeal (MvPowerSeries (Fin m') (ResidueField S)) := fun i => by
    rw [lengthBounds_maximalIdeal_eq_span]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hΦI : ∀ v, φ (MvPowerSeries.X v) ∈
      (maximalIdeal (MvPowerSeries (Fin m') (ResidueField S))).map Φ := fun v => by
    rw [← hΦv]
    exact Ideal.mem_map_of_mem _ (hXmax _)
  have hgen : Function.Surjective (MvPolynomial.eval₂Hom Φ xS) := by
    refine logConverseNcv_eval_surjective Φ hfin xS hxm (fun r => ?_) ?_ ?_
    · refine ⟨MvPowerSeries.C (residue S r), ?_⟩
      rw [← residue_eq_zero_iff, map_sub, hΦC, sub_self]
    · rw [← hmS, ← hspan, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, ← hφY]
        exact Ideal.mem_sup_right (hΦI _)
      · rw [SetLike.mem_coe, ← hφU]
        exact Ideal.mem_sup_right (hΦI _)
      · by_cases hkJ : k ∈ J
        · rw [SetLike.mem_coe, Ideal.Quotient.eq_zero_iff_mem.2 (hJW k hkJ)]
          exact zero_mem _
        · rw [SetLike.mem_coe, ← hφE k hkJ]
          exact Ideal.mem_sup_right (hΦI _)
    · rw [← hradS]
      refine Ideal.radical_mono (Ideal.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (hXmax i)

  have : (y.map (Ideal.Quotient.mk W)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hyY : ∀ j, Φ (MvPowerSeries.X (Yv j)) ∈ y.map (Ideal.Quotient.mk W) := fun j => by
    rw [show Φ (MvPowerSeries.X (Yv j)) = Ideal.Quotient.mk W (Y j) from congrFun hΦY j]
    exact Ideal.mem_map_of_mem _ (hY j)
  have hyx : ∀ i, xS i ∈ y.map (Ideal.Quotient.mk W) := fun i => Ideal.mem_map_of_mem _ (hx i)
  have key := logConverseDD_mu_eq hDD p hproj xS hgen Yv w hw hlev (y.map (Ideal.Quotient.mk W))
    hyY hyx
  unfold muDecompLocalMu
  exact key.trans hrank

end Converse

end LargeCharacteristic.Mixed

end
