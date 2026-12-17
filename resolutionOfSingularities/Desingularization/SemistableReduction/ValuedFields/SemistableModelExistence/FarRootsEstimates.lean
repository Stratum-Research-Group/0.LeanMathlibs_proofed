import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarRoots
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem dist_le (U : Ω) {E : IntermediateField k Ω} {c : Ω} (hc : c ∈ E) : dist w U E ≤ w (U - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : E)

theorem le_dist (U : Ω) {E : IntermediateField k Ω} {r : ℝ≥0} (h : ∀ c ∈ E, r ≤ w (U - c)) :
    r ≤ dist w U E :=
  le_ciInf fun c => h c c.2

theorem coeff_pow {l : IntermediateField k Ω} {Q : Polynomial Ω} (hQ : Coefficients l Q) (n : ℕ) : Coefficients l (Q ^ n) := by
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

theorem coeff_comp {l : IntermediateField k Ω} {P Q : Polynomial Ω} (hP : Coefficients l P) (hQ : Coefficients l Q) :
    Coefficients l (P.comp Q) := by
  intro n
  rw [comp, eval₂_eq_sum_range, finsetSum_coeff]
  refine sum_mem fun i _ => ?_
  rw [coeff_C_mul]
  exact mul_mem (hP i) (coeff_pow hQ i n)

theorem coeff_linear {l : IntermediateField k Ω} {b c : Ω} (hb : b ∈ l) (hc : c ∈ l) :
    Coefficients l (C b * X + C c) := by
  intro n
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  refine add_mem (mul_mem hb ?_) ?_
  · split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    exacts [hc, zero_mem _]

theorem exists_center {l : IntermediateField k Ω} {U : Ω} {s ρ : ℝ≥0} {q : ℕ}
    (hρ : ρ = dist w U l) (h0 : 0 < ρ) (hs : s < ρ ^ q) :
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
    have := dist_le (w := w) U (zero_mem l)
    rw [sub_zero] at this
    exact hρ ▸ this
  rcases hρU.eq_or_lt with h | h
  · refine ⟨0, zero_mem l, ?_, ?_, Or.inl ⟨rfl, h.symm⟩⟩
    · rw [sub_zero, ← h]; exact hlt
    · rwa [sub_zero]
  · have hinf : (⨅ c : l, w (U - c)) < min r (w U) := by
      have : dist w U l < min r (w U) := hρ ▸ lt_min hr h
      exact this
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hinf
    refine ⟨c, c.2, ?_, hρ ▸ dist_le U c.2, Or.inr (hc.trans_le (min_le_right _ _))⟩
    exact (mul_le_mul_right (pow_le_pow_left' (hc.le.trans (min_le_left _ _)) q) s).trans_lt hrs

theorem shift_pow {p : ℕ} [ExpChar Ω p] {U a b c : Ω} (j : ℕ) :
    ((U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j = (U ^ p ^ j - a) / b ^ p ^ j := by
  rw [div_pow, sub_pow_expChar_pow, ← sub_div]
  ring

theorem point_far {p : ℕ} [ExpChar Ω p] {l : IntermediateField k Ω} {a b c : Ω} {j : ℕ} {ρ : ℝ≥0}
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

theorem roots_far {p : ℕ} (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) (hI : ValuedFieldExtensions.HenselizationHasIsomorphicValueGroup k Ω w) (h2 : ValuedFieldExtensions.LocalUniformizationOfHasPositiveCorank k Ω w p)
    {l : IntermediateField k Ω} {U a : Ω} {j : ℕ} (ha : a ∈ l)
    (hs : w (U ^ p ^ j - a) < dist w U l ^ p ^ j)
    (hmin : ∀ i < j, ∀ b ∈ l, dist w U l ^ p ^ i ≤ w (U ^ p ^ i - b)) (G : Polynomial Ω) (hG : G ≠ 0)
    (hcf : Coefficients l G) (hdeg : G.natDegree < p ^ j) (τ : Ω) (hτ : G.eval τ = 0) :
    dist w U l ≤ w (U - τ) := by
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
  have : dist w U l ^ p ^ i ≤ dist w (U ^ p ^ i) E := by
    rw [hd]
    exact le_dist _ (hmin i hi)
  exact this.trans (dist_le _ hb)

theorem roots_linear {l : IntermediateField k Ω} {b c : Ω} (hb : b ∈ l) (hb0 : b ≠ 0) (hc : c ∈ l)
    {P : Polynomial Ω} (hP : P ≠ 0) (hcf : Coefficients l P) {τ : Ω} (hτ : P.eval τ = 0) :
    ∃ G : Polynomial Ω, G ≠ 0 ∧ Coefficients l G ∧ G.natDegree = P.natDegree ∧ G.eval (b * τ + c) = 0 := by
  have hb1 : b⁻¹ ≠ 0 := inv_ne_zero hb0
  set L : Polynomial Ω := C b⁻¹ * X + C (-(b⁻¹ * c)) with hL
  have hLd : L.natDegree = 1 := natDegree_linear hb1
  refine ⟨P.comp L, ?_, coeff_comp hcf (coeff_linear (inv_mem hb) (neg_mem (mul_mem (inv_mem hb) hc))), ?_, ?_⟩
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

theorem count_comp {ψ : Polynomial Ω} {e b c : Ω} {P Q : Ω → Prop} (he : e ≠ 0) (hb : b ≠ 0)
    (h : ∀ τ, P τ → Q (b * τ + c)) : count (C e * ψ.comp (C b * X + C c)) P ≤ count ψ Q := by
  classical
  unfold count
  rw [roots_C_mul _ he]
  have := map_roots_comp_C_mul_X_add_C ψ b c (isUnit_iff_ne_zero.2 hb)
  conv_rhs => rw [← this]
  rw [Multiset.filter_map, Multiset.card_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun x hx => h x hx)

theorem exists_scale {l : IntermediateField k Ω} {φ : Polynomial Ω} (h : φ ≠ 0) (hcf : Coefficients l φ) :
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

theorem numerator_lt {s ρ R : ℝ≥0} {q : ℕ} (hR : 0 < R) (h : s * R ^ q < ρ ^ (2 * q)) :
    s / R ^ q < ((ρ / R) ^ q) ^ 2 := by
  have hq : 0 < R ^ q := pow_pos hR q
  have e : ((ρ / R) ^ q) ^ 2 * R ^ q * R ^ q = ρ ^ (2 * q) := by
    rw [div_pow, two_mul, pow_add]
    field_simp
  rw [div_lt_iff₀ hq]
  exact lt_of_mul_lt_mul_right (e ▸ h) zero_le

theorem exists_denominator {l : IntermediateField k Ω} {A : Subalgebra (valuationRing k w) Ω} (hA : IsAffine w l A) {x : Ω}
    (hx : x ∈ l) : ∃ h ∈ A, h ≠ 0 ∧ h ∈ l ∧ x * h ∈ A := by
  by_cases h0 : x = 0
  · exact ⟨1, one_mem _, one_ne_zero, one_mem _, by simp [h0]⟩
  obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 x).1 hx
  have hh0 : h ≠ 0 := by rintro rfl; simp at h0
  exact ⟨h, hh, hh0, hA.le hh, by rwa [div_mul_cancel₀ _ hh0]⟩

theorem sup_eq {l : IntermediateField k Ω} {U b c : Ω} (hb : b ∈ l) (hb0 : b ≠ 0) (hc : c ∈ l) :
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

theorem transcendental {l : IntermediateField k Ω} {U b c : Ω} (hb : b ∈ l) (hb0 : b ≠ 0) (hc : c ∈ l)
    (hU : Transcendental l U) : Transcendental l ((U - c) / b) := by
  intro hT
  apply hU
  have : U = (⟨b, hb⟩ : l) • ((U - c) / b) + algebraMap l Ω ⟨c, hc⟩ := by
    change U = b * ((U - c) / b) + c
    field_simp
    ring
  rw [this]
  exact (hT.smul _).add (isAlgebraic_algebraMap _)

theorem isAffine_sup {l : IntermediateField k Ω} {A : Subalgebra (valuationRing k w) Ω} (hA : IsAffine w l A) {c : Ω}
    (hc : c ∈ l) (hc1 : w c ≤ 1) : IsAffine w l (A ⊔ Algebra.adjoin (valuationRing k w) {c}) := by
  have h := hA.sup_adjoin {c} (by simpa using hc1)
  have e : (l ⊔ IntermediateField.adjoin k (((({c} : Finset Ω)) : Set Ω)) : IntermediateField k Ω) = l := by
    refine sup_eq_left.2 ?_
    rw [Finset.coe_singleton, adjoin_le_iff, Set.singleton_subset_iff]
    exact hc
  rw [e, Finset.coe_singleton] at h
  exact h

theorem comp_linear_ne_zero {P : Polynomial Ω} (hP : P ≠ 0) {b c : Ω} (hb : b ≠ 0) : P.comp (C b * X + C c) ≠ 0 := by
  have hlin : (C b * X + C c : Polynomial Ω).natDegree = 1 := natDegree_linear hb
  intro h
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact hP h
  · rw [h, natDegree_C] at hlin
    exact zero_ne_one hlin

theorem prod_image_dvd [DecidableEq (Polynomial Ω)] (s : Finset (Polynomial Ω)) (g : Polynomial Ω → Polynomial Ω) :
    productOfFactors (s.image g) ∣ ∏ P ∈ s, g P := by
  unfold productOfFactors
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.image_insert, Finset.prod_insert ha]
  by_cases h : g a ∈ s.image g
  · rw [Finset.insert_eq_of_mem h]
    exact ih.trans (dvd_mul_left _ _)
  · rw [Finset.prod_insert h]
    exact mul_dvd_mul_left _ ih

theorem count_dvd {Q Q' : Polynomial Ω} (hQ' : Q' ≠ 0) (h : Q ∣ Q') (Pr : Ω → Prop) : count Q Pr ≤ count Q' Pr := by
  classical
  unfold count
  exact Multiset.card_le_card (Multiset.filter_le_filter _ (roots.le_of_dvd hQ' h))

theorem count_list [DecidableEq (Polynomial Ω)] {ψ : Finset (Polynomial Ω)} (hψ : LeadingTermNeZero ψ) {b c : Ω} (hb : b ≠ 0)
    (f : Polynomial Ω → Ω) (hf : ∀ P ∈ ψ, f P ≠ 0) {Pr Qr : Ω → Prop} (h : ∀ τ, Pr τ → Qr (b * τ + c)) :
    count (productOfFactors (ψ.image fun P => C (f P) * P.comp (C b * X + C c))) Pr ≤ count (∏ P ∈ ψ, P) Qr := by
  have hne : ∀ P ∈ ψ, C (f P) * P.comp (C b * X + C c) ≠ 0 := fun P hP =>
    mul_ne_zero (C_ne_zero.2 (hf P hP)) (comp_linear_ne_zero (hψ P hP) hb)
  have e : ∏ P ∈ ψ, C (f P) * P.comp (C b * X + C c) =
      C (∏ P ∈ ψ, f P) * (∏ P ∈ ψ, P).comp (C b * X + C c) := by
    rw [Finset.prod_mul_distrib, prod_comp, map_prod]
  calc count (productOfFactors (ψ.image fun P => C (f P) * P.comp (C b * X + C c))) Pr
      ≤ count (∏ P ∈ ψ, C (f P) * P.comp (C b * X + C c)) Pr :=
        count_dvd (Finset.prod_ne_zero_iff.2 hne) (prod_image_dvd _ _) Pr
    _ = count (C (∏ P ∈ ψ, f P) * (∏ P ∈ ψ, P).comp (C b * X + C c)) Pr := by rw [e]
    _ ≤ count (∏ P ∈ ψ, P) Qr := count_comp (Finset.prod_ne_zero_iff.2 hf) hb h

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarRoots
