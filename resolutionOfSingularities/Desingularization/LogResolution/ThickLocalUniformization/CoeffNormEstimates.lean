import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma

section
variable {R : Type u} [CommRing R]

theorem coeff_mem_of_coeff_mul_mem_of_coeff_notMem {N : ℕ} (m I : Ideal R) (hm : ∀ r, r ∉ m → IsUnit r) (n : ℕ) (hI : m ^ n ≤ I)
    (H M : MvPolynomial (Fin N) R) (d₀ : Fin N →₀ ℕ) (h0 : H.coeff d₀ ∉ m) (h : ∀ d, (M * H).coeff d ∈ I) (d : Fin N →₀ ℕ) :
    M.coeff d ∈ I := by
  classical
  let q := Ideal.Quotient.mk I
  let Hu : MvPolynomial (Fin N) R := ∑ c ∈ H.support.filter (fun c => H.coeff c ∉ m), monomial c (H.coeff c)
  have hu : ∀ c, Hu.coeff c = if H.coeff c ∉ m then H.coeff c else 0 := fun c => by
    simp only [Hu, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
    by_cases h1 : H.coeff c ∈ m
    · simp [h1]
    · have : H.coeff c ≠ 0 := fun e => h1 (e ▸ m.zero_mem)
      simp [h1, this]
  have hz : ∀ p : MvPolynomial (Fin N) R, map q p = 0 ↔ ∀ d, p.coeff d ∈ I := fun p => by
    rw [MvPolynomial.ext_iff]
    simp only [coeff_map, MvPolynomial.coeff_zero_apply, q, Ideal.Quotient.eq_zero_iff_mem]
  have hnil : map q ((Hu - H) ^ n) = 0 := by
    rw [hz, ← mem_map_C_iff]
    refine Ideal.map_mono hI ?_
    rw [Ideal.map_pow]
    refine Ideal.pow_mem_pow (mem_map_C_iff.2 fun c => ?_) n
    rw [AddMonoidAlgebra.coeff_sub_apply, hu]
    by_cases h1 : H.coeff c ∈ m
    · simpa [h1] using h1
    · simp [h1]
  have h1 : map q M * map q H = 0 := by rw [← map_mul, hz]; exact h
  have h2 : ∀ j : ℕ, map q M * map q Hu ^ j = map q M * map q (Hu - H) ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih, pow_succ, map_sub]
      linear_combination (map q Hu - map q H) ^ j * h1
  have h3 : map q M * map q Hu ^ n = 0 := by rw [h2, ← map_pow, hnil, mul_zero]
  refine (hz M).1 ?_ d
  rcases subsingleton_or_nontrivial (R ⧸ I) with hs | hs
  · exact Subsingleton.elim _ _
  let o : MonomialOrder (Fin N) := MonomialOrder.lex
  have hne : map q Hu ≠ 0 := fun e => by
    have := congrArg (coeff d₀) e
    rw [coeff_map, hu, if_pos h0, MvPolynomial.coeff_zero_apply] at this
    exact ((hm _ h0).map q).ne_zero this
  have hlc : IsUnit (o.leadingCoeff (map q Hu)) := by
    have h4 := MonomialOrder.leadingCoeff_ne_zero_iff (m := o) |>.2 hne
    unfold MonomialOrder.leadingCoeff at h4 ⊢
    rw [coeff_map, hu] at h4 ⊢
    split_ifs at h4 ⊢ with h5
    · exact absurd (map_zero q) h4
    · exact (hm _ h5).map q
  have hreg : ∀ g : MvPolynomial (Fin N) (R ⧸ I), g * map q Hu = 0 → g = 0 := fun g hg => by
    have := MonomialOrder.leadingCoeff_mul_of_isRegular_right (m := o) (f := g) hlc.isRegular
    rw [hg, MonomialOrder.leadingCoeff_zero] at this
    exact MonomialOrder.leadingCoeff_eq_zero_iff.1 (hlc.mul_left_eq_zero.1 this.symm)
  clear h2 hnil hI
  induction n with
  | zero => simpa using h3
  | succ j ih => exact ih (hreg _ (by rw [mul_assoc, ← pow_succ]; exact h3))

theorem coeff_mul_mem_of_coeff_mem {σ : Type} (I : Ideal R) (U G : MvPowerSeries σ R) (h : ∀ d, MvPowerSeries.coeff d G ∈ I) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (U * G) ∈ I := by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact I.sum_mem fun p _ => I.mul_mem_left _ (h _)

theorem mem_of_forall_mem_sup_pow [IsNoetherianRing R] [IsLocalRing R] (m I : Ideal R) (hm : m ≠ ⊤) (g : R) (h : ∀ n, g ∈ I ⊔ m ^ n) : g ∈ I := by
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ I) m hm
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R, ← hb, Submodule.mem_iInf]
  intro n
  obtain ⟨a, ha, b, hb', e⟩ := Submodule.mem_sup.1 (h n)
  have e' : Ideal.Quotient.mk I g = b • (1 : R ⧸ I) := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, ← e, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  rw [e']
  exact Submodule.smul_mem_smul hb' trivial
end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {A : Type u} [CommRing A]

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc h

theorem norm_eval₂_le_of_norm_coeff_le {σ : Type} (ψ : A →+* Ω) (a : σ → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (p : MvPolynomial σ A) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d, ‖ψ (p.coeff d)‖ ≤ c) : ‖eval₂ ψ a p‖ ≤ c := by
  rw [eval₂_eq]
  refine norm_sum_le_of_forall_le _ _ hc fun d _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h d)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem norm_coeff_mul_le_mul {σ : Type} (ψ : A →+* Ω) (F G : MvPowerSeries σ A) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hF : ∀ d, ‖ψ (MvPowerSeries.coeff d F)‖ ≤ α) (hG : ∀ d, ‖ψ (MvPowerSeries.coeff d G)‖ ≤ β) (d : σ →₀ ℕ) :
    ‖ψ (MvPowerSeries.coeff d (F * G))‖ ≤ α * β := by
  classical
  rw [MvPowerSeries.coeff_mul, map_sum]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg hα hβ) fun p _ => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul (hF _) (hG _) (norm_nonneg _) hα

theorem exists_not_norm_coeff_lt_one {σ : Type} (ψ : A →+* Ω) (a : σ → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (H : MvPolynomial σ A)
    (h : ‖eval₂ ψ a H‖ = 1) : ∃ d, ¬ ‖ψ (H.coeff d)‖ < 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨c, h0, h1, h2⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ d ∈ H.support, ‖ψ (H.coeff d)‖ ≤ c := by
    classical
    induction H.support using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, zero_lt_one, by simp⟩
    | insert x s _ ih =>
      obtain ⟨c, h0, h1, h2⟩ := ih
      refine ⟨max c ‖ψ (H.coeff x)‖, le_max_of_le_left h0, max_lt h1 (hc x), fun d hd => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      exacts [le_max_right _ _, (h2 d hd).trans (le_max_left _ _)]
  have := norm_eval₂_le_of_norm_coeff_le ψ a ha H h0 fun d => by
    by_cases hd : d ∈ H.support
    · exact h2 d hd
    · rw [notMem_support_iff.1 hd, map_zero, norm_zero]; exact h0
  linarith

theorem dvd_coeff_of_forall_approximation [IsNoetherianRing A] [IsLocalRing A] {σ : Type} {N : ℕ} (ψ : A →+* Ω) (m : Ideal A)
    (hle : ∀ r, ‖ψ r‖ ≤ 1) (hm : ∀ r, r ∈ m ↔ ‖ψ r‖ < 1) (hu : ∀ r, r ∉ m → IsUnit r)
    (hch : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ r, ‖ψ r‖ < ε → r ∈ m ^ n)
    (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (hG : ∀ (p : MvPolynomial (Fin N) A) d, ‖ψ (p.coeff d)‖ ≤ ‖eval₂ ψ a p‖)
    (e : σ ↪ Fin N) (F : MvPowerSeries σ A) (z : Ω) (t : A) (ht : t ∈ m)
    (hF : ∀ n : ℕ, ∃ (Q P : MvPolynomial σ A) (G : MvPowerSeries σ A), Q.coeff 0 = 1 ∧
      (Q : MvPowerSeries σ A) * F - (P : MvPowerSeries σ A) = MvPowerSeries.C (t ^ n) * G ∧
      ‖z * eval₂ ψ (fun i => a (e i)) Q - eval₂ ψ (fun i => a (e i)) P‖ ≤ ‖ψ t‖ ^ n)
    (b : A) (hb : ψ b ≠ 0)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ B H : MvPolynomial (Fin N) A, ‖eval₂ ψ a H‖ = 1 ∧
      ‖z / ψ b - eval₂ ψ a B / eval₂ ψ a H‖ < ε) (d : σ →₀ ℕ) : b ∣ MvPowerSeries.coeff d F := by
  classical
  have hm1 : m ≠ ⊤ := fun h => by have := (hm 1).1 (h ▸ trivial); simp at this
  rw [← Ideal.mem_span_singleton]
  refine mem_of_forall_mem_sup_pow m _ hm1 _ fun n => ?_
  set I := Ideal.span {b} ⊔ m ^ n
  obtain ⟨ε, hε, hch⟩ := hch n
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε ((hm t).1 ht)
  obtain ⟨Q, P, G, hQ, hE, hv⟩ := hF (max j n)
  have hv' := (hv.trans (pow_le_pow_of_le_one (norm_nonneg _) (hle t) (le_max_left j n))).trans_lt hj
  obtain ⟨B, H, hH, hB⟩ := hz ε hε
  have hH0 : eval₂ ψ a H ≠ 0 := fun h => by rw [h] at hH; simp at hH
  have hr : ∀ p : MvPolynomial σ A, eval₂ ψ a (rename e p) = eval₂ ψ (fun i => a (e i)) p := fun p => eval₂_rename _ _ _ _
  have hQ1 : ‖eval₂ ψ (fun i => a (e i)) Q‖ ≤ 1 := norm_eval₂_le_of_norm_coeff_le ψ _ (fun i => ha _) Q zero_le_one fun _ => hle _
  have hD : ‖eval₂ ψ a (rename e P * H - C b * (B * rename e Q))‖ < ε := by
    have : eval₂ ψ a (rename e P * H - C b * (B * rename e Q)) =
        (z / ψ b - eval₂ ψ a B / eval₂ ψ a H) * (ψ b * eval₂ ψ a H * eval₂ ψ (fun i => a (e i)) Q) -
        (z * eval₂ ψ (fun i => a (e i)) Q - eval₂ ψ (fun i => a (e i)) P) * eval₂ ψ a H := by
      rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, hr, hr]; field_simp; ring
    rw [this]
    refine (norm_sub_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt hB
      rw [norm_mul, norm_mul, hH, mul_one]
      exact mul_le_one₀ (hle b) (norm_nonneg _) hQ1
    · rw [norm_mul, hH, mul_one]; exact hv'
  obtain ⟨d₀, hd₀⟩ := exists_not_norm_coeff_lt_one ψ a ha H hH
  have hP : ∀ c, (rename e P).coeff c ∈ I := coeff_mem_of_coeff_mul_mem_of_coeff_notMem m I hu n le_sup_right H _ d₀ (fun h => hd₀ ((hm _).1 h)) fun c => by
    have h1 : (rename e P * H - C b * (B * rename e Q)).coeff c ∈ I :=
      Ideal.mem_sup_right (hch _ ((hG _ c).trans_lt hD))
    have h2 : (C b * (B * rename e Q)).coeff c ∈ I := by
      rw [coeff_C_mul]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
    have := I.add_mem h1 h2
    rwa [AddMonoidAlgebra.coeff_sub_apply, sub_add_cancel] at this
  have hU := MvPowerSeries.mul_invOfUnit (Q : MvPowerSeries σ A) 1 (by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, hQ]; rfl)
  have hFe : F = MvPowerSeries.invOfUnit (Q : MvPowerSeries σ A) 1 *
      ((P : MvPowerSeries σ A) + MvPowerSeries.C (t ^ max j n) * G) := by
    rw [← hE]; linear_combination (-F) * hU
  rw [hFe]
  refine coeff_mul_mem_of_coeff_mem I _ _ (fun c => ?_) d
  rw [map_add, MvPowerSeries.coeff_C_mul, MvPolynomial.coeff_coe]
  refine I.add_mem ?_ (I.mul_mem_right _ (Ideal.mem_sup_right
    (Ideal.pow_le_pow_right (le_max_right j n) (Ideal.pow_mem_pow ht _))))
  have := hP (c.mapDomain e)
  rwa [coeff_rename_mapDomain _ e.injective] at this

theorem norm_mul_eval₂_sub_eval₂_le_of_coeff_le {σ : Type} (ψ : A →+* Ω) (a : σ → Ω) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hG : ∀ (p : MvPolynomial σ A) d, ‖ψ (p.coeff d)‖ ≤ ‖eval₂ ψ a p‖) (F : MvPowerSeries σ A) (z : Ω)
    (hR : ∀ ε : ℝ, 0 < ε → ∃ N Q : MvPolynomial σ A, Q.coeff 0 = 1 ∧
      (∀ d, ‖ψ (MvPowerSeries.coeff d (F * (Q : MvPowerSeries σ A) - (N : MvPowerSeries σ A)))‖ ≤ ε) ∧
      ‖z * eval₂ ψ a Q - eval₂ ψ a N‖ ≤ ε)
    (Q' N' : MvPolynomial σ A) (hQ' : ∀ d, ‖ψ (Q'.coeff d)‖ ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (h' : ∀ d, ‖ψ (MvPowerSeries.coeff d ((Q' : MvPowerSeries σ A) * F - (N' : MvPowerSeries σ A)))‖ ≤ θ) :
    ‖z * eval₂ ψ a Q' - eval₂ ψ a N'‖ ≤ θ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, Q, hQ, h1, h2⟩ := hR ε hε
  set q := ‖eval₂ ψ a Q‖
  have hq : 1 ≤ q := by have := hG Q 0; rwa [hQ, map_one, norm_one] at this
  have hD : ‖eval₂ ψ a (Q' * N - N' * Q)‖ ≤ max ε (q * θ) := by
    refine norm_eval₂_le_of_norm_coeff_le ψ a ha _ (le_max_of_le_left hε.le) fun d => ?_
    have e : ((Q' * N - N' * Q : MvPolynomial σ A) : MvPowerSeries σ A) =
        (Q : MvPowerSeries σ A) * ((Q' : MvPowerSeries σ A) * F - (N' : MvPowerSeries σ A)) -
        (Q' : MvPowerSeries σ A) * (F * (Q : MvPowerSeries σ A) - (N : MvPowerSeries σ A)) := by
      rw [← coeToMvPowerSeries.ringHom_apply, map_sub, map_mul, map_mul]
      simp only [coeToMvPowerSeries.ringHom_apply]; ring
    rw [← MvPolynomial.coeff_coe, e, map_sub, map_sub, max_comm]
    refine (norm_sub_le_max _ _).trans (max_le_max ?_ ?_)
    · exact norm_coeff_mul_le_mul ψ _ _ (norm_nonneg _) hθ (fun c => by rw [MvPolynomial.coeff_coe]; exact hG Q c) h' d
    · simpa using norm_coeff_mul_le_mul ψ _ _ zero_le_one hε.le (fun c => by rw [MvPolynomial.coeff_coe]; exact hQ' c) h1 d
  have hQ1 := norm_eval₂_le_of_norm_coeff_le ψ a ha Q' zero_le_one hQ'
  have e : eval₂ ψ a Q * (z * eval₂ ψ a Q' - eval₂ ψ a N') =
      eval₂ ψ a (Q' * N - N' * Q) - eval₂ ψ a Q' * (eval₂ ψ a N - z * eval₂ ψ a Q) := by
    rw [eval₂_sub, eval₂_mul, eval₂_mul]; ring
  have h3 : q * ‖z * eval₂ ψ a Q' - eval₂ ψ a N'‖ ≤ max ε (q * θ) := by
    rw [← norm_mul, e]
    refine (norm_sub_le_max _ _).trans (max_le hD (le_max_of_le_left ?_))
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hQ1).trans h2
  have h4 : max ε (q * θ) ≤ q * (θ + ε) := max_le (by nlinarith) (by nlinarith)
  exact le_of_mul_le_mul_left (h3.trans h4) (by linarith)
end

end Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma
