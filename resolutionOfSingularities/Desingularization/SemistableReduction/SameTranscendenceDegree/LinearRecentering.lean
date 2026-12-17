import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangeAndTaylorPrinciples
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
import Desingularization.SemistableReduction.SameTranscendenceDegree.TermsDominatedByEval
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.LinearChangeOfVariable
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem infDist_le (U : Ω) {E : IntermediateField k Ω} {c : Ω} (hc : c ∈ E) : infDist w U E ≤ w (U - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : E)

theorem le_infDist (U : Ω) {E : IntermediateField k Ω} {r : ℝ≥0} (h : ∀ c ∈ E, r ≤ w (U - c)) :
    r ≤ infDist w U E :=
  le_ciInf fun c => h c c.2

theorem coeffsMem_pow {l : IntermediateField k Ω} {Q : Polynomial Ω} (hQ : CoeffsMem l Q) (n : ℕ) : CoeffsMem l (Q ^ n) := by
  induction n with
  | zero =>
    intro i
    rw [pow_zero, coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  | succ n ih =>
    intro i
    rw [pow_succ, coeff_mul]
    exact sum_mem fun x _ => mul_mem (ih _) (hQ _)

theorem coeffsMem_comp {l : IntermediateField k Ω} {P Q : Polynomial Ω} (hP : CoeffsMem l P) (hQ : CoeffsMem l Q) :
    CoeffsMem l (P.comp Q) := by
  intro n
  rw [comp, eval₂_eq_sum_range, finsetSum_coeff]
  refine sum_mem fun i _ => ?_
  rw [coeff_C_mul]
  exact mul_mem (hP i) (coeffsMem_pow hQ i n)

theorem coeffsMem_linear {l : IntermediateField k Ω} {b c : Ω} (hb : b ∈ l) (hc : c ∈ l) :
    CoeffsMem l (C b * X + C c) := by
  intro n
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  refine add_mem (mul_mem hb ?_) ?_
  · split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    exacts [hc, zero_mem _]

theorem exists_center_near {l : IntermediateField k Ω} {U : Ω} {s ρ : ℝ≥0} {q : ℕ}
    (hρ : ρ = infDist w U l) (h0 : 0 < ρ) (hs : s < ρ ^ q) :
    ∃ c ∈ l, s * w (U - c) ^ q < ρ ^ (2 * q) ∧ ρ ≤ w (U - c) ∧
      ((c = 0 ∧ w U = ρ) ∨ w (U - c) < w U) := by
  have hlt : s * ρ ^ q < ρ ^ (2 * q) := by
    rw [two_mul, pow_add]
    exact mul_lt_mul_of_pos_right hs (pow_pos h0 q)
  have hcont : Continuous fun r : ℝ≥0 => s * r ^ q := by fun_prop
  have hev : ∀ᶠ r in nhds ρ, s * r ^ q < ρ ^ (2 * q) :=
    (hcont.tendsto ρ).eventually (gt_mem_nhds hlt)
  obtain ⟨r, hr, hrs⟩ := hev.exists_gt
  have hρU : ρ ≤ w U := by
    have := infDist_le (w := w) U (zero_mem l)
    rw [sub_zero] at this
    exact hρ ▸ this
  rcases hρU.eq_or_lt with h | h
  · refine ⟨0, zero_mem l, ?_, ?_, Or.inl ⟨rfl, h.symm⟩⟩
    · rw [sub_zero, ← h]; exact hlt
    · rwa [sub_zero]
  · have hinf : (⨅ c : l, w (U - c)) < min r (w U) := by
      have : infDist w U l < min r (w U) := hρ ▸ lt_min hr h
      exact this
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hinf
    refine ⟨c, c.2, ?_, hρ ▸ infDist_le U c.2, Or.inr (hc.trans_le (min_le_right _ _))⟩
    exact (mul_le_mul_right (pow_le_pow_left' (hc.le.trans (min_le_left _ _)) q) s).trans_lt hrs

theorem sub_div_pow_pow_sub_eq {p : ℕ} [ExpChar Ω p] {U a b c : Ω} (j : ℕ) :
    ((U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j = (U ^ p ^ j - a) / b ^ p ^ j := by
  rw [div_pow, sub_pow_expChar_pow, ← sub_div]
  ring

theorem pow_le_valuation_div_sub_pow {p : ℕ} [ExpChar Ω p] {l : IntermediateField k Ω} {a b c : Ω} {j : ℕ} {ρ : ℝ≥0}
    (hj : 0 < j) (h3 : ∀ e ∈ l, ρ ^ p ^ j ≤ w (a - e ^ p)) (hb : b ∈ l) (hb0 : b ≠ 0) (hc : c ∈ l) :
    ∀ d ∈ l, (ρ / w b) ^ p ^ j ≤ w ((a - c ^ p ^ j) / b ^ p ^ j - d ^ p) := by
  intro d hd
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hq : b ^ p ^ (i + 1) ≠ 0 := pow_ne_zero _ hb0
  have key : (a - c ^ p ^ (i + 1)) / b ^ p ^ (i + 1) - d ^ p =
      (a - (c ^ p ^ i + b ^ p ^ i * d) ^ p) / b ^ p ^ (i + 1) := by
    rw [add_pow_expChar, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ]
    field_simp
    ring
  rw [key, map_div₀, map_pow, div_pow]
  gcongr
  exact h3 _ (add_mem (pow_mem hc _) (mul_mem (pow_mem hb _) hd))

theorem infDist_le_valuation_sub_root {p : ℕ} (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (hI : ImmediateExtensions.HenselizationIsConjugateIsometric k Ω w) (h2 : ImmediateExtensions.InfDistLeRootOfPPowApprox k Ω w p)
    {l : IntermediateField k Ω} {U a : Ω} {j : ℕ} (ha : a ∈ l)
    (hs : w (U ^ p ^ j - a) < infDist w U l ^ p ^ j)
    (hmin : ∀ i < j, ∀ b ∈ l, infDist w U l ^ p ^ i ≤ w (U ^ p ^ i - b)) (G : Polynomial Ω) (hG : G ≠ 0)
    (hcf : CoeffsMem l G) (hdeg : G.natDegree < p ^ j) (τ : Ω) (hτ : G.eval τ = 0) :
    infDist w U l ≤ w (U - τ) := by
  obtain ⟨⟨E, hE⟩, hsub, -, h4⟩ := hB l
  obtain ⟨-, -, hd⟩ := h4 E hE
  have hlE : l ≤ E := fun x hx => by
    have := hsub hx
    rw [← hE] at this
    exact this
  rw [← hd U]
  refine h2 E U a j (hI l E hE) (hlE ha) (by rw [hd]; exact hs) ?_ G hG (fun i => hlE (hcf i)) hdeg τ hτ
  intro i hi b hb
  rw [hd U]
  have : infDist w U l ^ p ^ i ≤ infDist w (U ^ p ^ i) E := by
    rw [hd]
    exact le_infDist _ (hmin i hi)
  exact this.trans (infDist_le _ hb)

theorem exists_poly_eval_linear_root {l : IntermediateField k Ω} {b c : Ω} (hb : b ∈ l) (hb0 : b ≠ 0) (hc : c ∈ l)
    {P : Polynomial Ω} (hP : P ≠ 0) (hcf : CoeffsMem l P) {τ : Ω} (hτ : P.eval τ = 0) :
    ∃ G : Polynomial Ω, G ≠ 0 ∧ CoeffsMem l G ∧ G.natDegree = P.natDegree ∧ G.eval (b * τ + c) = 0 := by
  have hb1 : b⁻¹ ≠ 0 := inv_ne_zero hb0
  set L : Polynomial Ω := C b⁻¹ * X + C (-(b⁻¹ * c)) with hL
  have hLd : L.natDegree = 1 := natDegree_linear hb1
  refine ⟨P.comp L, ?_, coeffsMem_comp hcf (coeffsMem_linear (inv_mem hb) (neg_mem (mul_mem (inv_mem hb) hc))), ?_, ?_⟩
  · intro h
    rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
    · exact hP h
    · rw [h, natDegree_C] at hLd
      exact zero_ne_one hLd
  · rw [natDegree_comp, hLd, mul_one]
  · have : L.eval (b * τ + c) = τ := by
      simp only [hL, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    rw [eval_comp, this, hτ]

theorem rootCount_comp_linear_le {ψ : Polynomial Ω} {e b c : Ω} {P Q : Ω → Prop} (he : e ≠ 0) (hb : b ≠ 0)
    (h : ∀ τ, P τ → Q (b * τ + c)) : rootCount (C e * ψ.comp (C b * X + C c)) P ≤ rootCount ψ Q := by
  classical
  unfold rootCount
  rw [roots_C_mul _ he]
  have := map_roots_comp_C_mul_X_add_C ψ b c (isUnit_iff_ne_zero.2 hb)
  conv_rhs => rw [← this]
  rw [Multiset.filter_map, Multiset.card_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun x hx => h x hx)

theorem exists_scalar_valuation_coeff_le_one {l : IntermediateField k Ω} {φ : Polynomial Ω} (h : φ ≠ 0) (hcf : CoeffsMem l φ) :
    ∃ e ∈ l, e ≠ 0 ∧ ∀ i, w ((C e * φ).coeff i) ≤ 1 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image φ.support (fun i => w (φ.coeff i))
    (nonempty_support_iff.2 h)
  have hm0 : φ.coeff m ≠ 0 := mem_support_iff.1 hm
  refine ⟨(φ.coeff m)⁻¹, inv_mem (hcf m), inv_ne_zero hm0, fun i => ?_⟩
  rw [coeff_C_mul, map_mul, map_inv₀]
  by_cases hi : i ∈ φ.support
  · have hw0 : 0 < w (φ.coeff m) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).2 hm0
    rw [inv_mul_le_iff₀ hw0, mul_one]
    exact hmax i hi
  · rw [notMem_support_iff.1 hi]
    simp

theorem div_pow_lt_sq {s ρ R : ℝ≥0} {q : ℕ} (hR : 0 < R) (h : s * R ^ q < ρ ^ (2 * q)) :
    s / R ^ q < ((ρ / R) ^ q) ^ 2 := by
  have hq : 0 < R ^ q := pow_pos hR q
  have e : ((ρ / R) ^ q) ^ 2 * R ^ q * R ^ q = ρ ^ (2 * q) := by
    rw [div_pow, two_mul, pow_add]
    field_simp
  rw [div_lt_iff₀ hq]
  exact lt_of_mul_lt_mul_right (e ▸ h) zero_le

theorem exists_denominator_mem {l : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel w l A) {x : Ω}
    (hx : x ∈ l) : ∃ h ∈ A, h ≠ 0 ∧ h ∈ l ∧ x * h ∈ A := by
  by_cases h0 : x = 0
  · exact ⟨1, one_mem _, one_ne_zero, one_mem _, by simp [h0]⟩
  obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 x).1 hx
  have hh0 : h ≠ 0 := by rintro rfl; simp at h0
  exact ⟨h, hh, hh0, hA.le_toSubalgebra hh, by rwa [div_mul_cancel₀ _ hh0]⟩

theorem sup_adjoin_sub_div_eq {l : IntermediateField k Ω} {U b c : Ω} (hb : b ∈ l) (hb0 : b ≠ 0) (hc : c ∈ l) :
    (l ⊔ k⟮(U - c) / b⟯ : IntermediateField k Ω) = l ⊔ k⟮U⟯ := by
  have hl : ∀ {M : IntermediateField k Ω} {x : Ω}, x ∈ l → x ∈ (l ⊔ M : IntermediateField k Ω) :=
    fun hx => (le_sup_left : l ≤ _) hx
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [adjoin_simple_le_iff]
    have hU : U ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) :=
      (le_sup_right : k⟮U⟯ ≤ _) (mem_adjoin_simple_self k U)
    exact div_mem (sub_mem hU (hl hc)) (hl hb)
  · refine sup_le le_sup_left ?_
    rw [adjoin_simple_le_iff]
    have hT : (U - c) / b ∈ (l ⊔ k⟮(U - c) / b⟯ : IntermediateField k Ω) :=
      (le_sup_right : k⟮(U - c) / b⟯ ≤ _) (mem_adjoin_simple_self k _)
    have : U = b * ((U - c) / b) + c := by field_simp; ring
    have h := add_mem (mul_mem (hl hb) hT) (hl hc)
    rwa [← this] at h

theorem transcendental_sub_div {l : IntermediateField k Ω} {U b c : Ω} (hb : b ∈ l) (hb0 : b ≠ 0) (hc : c ∈ l)
    (hU : Transcendental l U) : Transcendental l ((U - c) / b) := by
  intro hT
  apply hU
  have : U = (⟨b, hb⟩ : l) • ((U - c) / b) + algebraMap l Ω ⟨c, hc⟩ := by
    change U = b * ((U - c) / b) + c
    field_simp
    ring
  rw [this]
  exact (hT.smul _).add (isAlgebraic_algebraMap _)

end Desingularization.SemistableReduction.GoodCharts.LinearChangeOfVariable
