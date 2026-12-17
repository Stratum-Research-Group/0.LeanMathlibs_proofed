import Desingularization.SemistableReduction.AbhyankarInequality.PurelyInseparableDerivationExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.DerivationExtension

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def IsGaussBounded (u : Ω) (Q : Polynomial Ω) (M : ℝ≥0) : Prop := ∀ j, w (Q.coeff j * u ^ j) ≤ M

lemma isGaussBounded_mul {u : Ω} {Q₁ Q₂ : Polynomial Ω} {M₁ M₂ : ℝ≥0} (h₁ : IsGaussBounded w u Q₁ M₁) (h₂ : IsGaussBounded w u Q₂ M₂) :
    IsGaussBounded w u (Q₁ * Q₂) (M₁ * M₂) := by
  intro j
  rw [coeff_mul, Finset.sum_mul]
  apply Valuation.map_sum_le
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : Q₁.coeff x.1 * Q₂.coeff x.2 * u ^ j =
      (Q₁.coeff x.1 * u ^ x.1) * (Q₂.coeff x.2 * u ^ x.2) := by
    rw [← hx, pow_add]; ring
  rw [this, map_mul]
  exact mul_le_mul' (h₁ _) (h₂ _)

lemma isGaussBounded_one (u : Ω) : IsGaussBounded w u 1 1 := by
  intro j
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

lemma isGaussBounded_C (u : Ω) (c : Ω) : IsGaussBounded w u (C c) (w c) := by
  intro j
  rw [coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

lemma isGaussBounded_X_add_C (u b : Ω) : IsGaussBounded w u (X + C b) (max (w u) (w b)) := by
  intro j
  rcases j with _ | _ | j
  · simp
  · simp
  · simp [coeff_X]

lemma isGaussBounded_multiset_prod (u : Ω) (m : Multiset Ω) (f : Ω → Polynomial Ω) (g : Ω → ℝ≥0)
    (h : ∀ τ ∈ m, IsGaussBounded w u (f τ) (g τ)) : IsGaussBounded w u (m.map f).prod (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simpa using isGaussBounded_one w u
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact isGaussBounded_mul w (h a (Multiset.mem_cons_self _ _))
      (ih fun τ hτ => h τ (Multiset.mem_cons_of_mem hτ))

lemma multiset_prod_map_le_pow_card_mul_prod_map (m : Multiset Ω) (f g : Ω → ℝ≥0) (η₁ : ℝ≥0) (h : ∀ τ ∈ m, f τ ≤ η₁ * g τ) :
    (m.map f).prod ≤ η₁ ^ Multiset.card m * (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    calc f a * (m.map f).prod ≤ (η₁ * g a) * (η₁ ^ Multiset.card m * (m.map g).prod) :=
          mul_le_mul' (h a (Multiset.mem_cons_self _ _))
            (ih fun τ hτ => h τ (Multiset.mem_cons_of_mem hτ))
      _ = η₁ ^ (Multiset.card m + 1) * (g a * (m.map g).prod) := by ring

lemma taylor_eq_C_leadingCoeff_mul_prod_roots [IsAlgClosed Ω] (Q : Polynomial Ω) (h : Ω) :
    taylor h Q = C Q.leadingCoeff * (Q.roots.map fun τ => X + C (h - τ)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
  rw [taylor_mul, taylor_C]
  congr 1
  have : ∀ P, taylor h P = taylorAlgHom h P := fun _ => rfl
  rw [this, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro τ _
  simp [taylor_X, taylor_C, C_sub]
  ring

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

lemma val_taylor_coeff_term_le_pow_natDegree_mul_val_aeval [IsAlgClosed Ω] (E : IntermediateField k Ω) (z : Ω) (P : E[X]) (h : E)
    (η₁ : ℝ≥0) (h1 : 1 ≤ η₁)
    (hτ : ∀ τ ∈ (P.map (algebraMap E Ω)).roots, w (z - h) ≤ η₁ * w (z - τ)) (j : ℕ) :
    w (((taylor h P).coeff j : Ω) * (z - h) ^ j) ≤ η₁ ^ P.natDegree * w (aeval z P) := by
  set Q := P.map (algebraMap E Ω) with hQdef
  have hc : ((taylor h P).coeff j : Ω) = (taylor (h : Ω) Q).coeff j := by
    rw [show (h : Ω) = algebraMap E Ω h from rfl, hQdef, ← map_taylor, coeff_map]; rfl
  have hdeg : Q.natDegree = P.natDegree := natDegree_map _
  have haeval : aeval z P = Q.eval z := by rw [aeval_def, eval₂_eq_eval_map]
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  have hev : w (Q.eval z) = w Q.leadingCoeff * (Q.roots.map fun τ => w (z - τ)).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, map_mul, map_multiset_prod,
      Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro τ _
    simp
  have hgb : IsGaussBounded w (z - h) (taylor (h : Ω) Q)
      (w Q.leadingCoeff * (Q.roots.map fun τ => max (w (z - h)) (w ((h : Ω) - τ))).prod) := by
    rw [taylor_eq_C_leadingCoeff_mul_prod_roots]
    exact isGaussBounded_mul w (isGaussBounded_C w _ _) (isGaussBounded_multiset_prod w _ _ _ _ fun τ _ => isGaussBounded_X_add_C w _ _)
  have hle : (Q.roots.map fun τ => max (w (z - h)) (w ((h : Ω) - τ))).prod ≤
      η₁ ^ Multiset.card Q.roots * (Q.roots.map fun τ => w (z - τ)).prod := by
    apply multiset_prod_map_le_pow_card_mul_prod_map
    intro τ hτ'
    have a1 := hτ τ hτ'
    apply max_le a1
    have : (h : Ω) - τ = ((h : Ω) - z) + (z - τ) := by ring
    rw [this]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_sub_swap]; exact a1
    · exact le_mul_of_one_le_left (by positivity) h1
  rw [IsAlgClosed.card_roots_eq_natDegree, hdeg] at hle
  rw [hc, haeval, hev]
  calc w ((taylor (h : Ω) Q).coeff j * (z - h) ^ j)
      ≤ w Q.leadingCoeff * (Q.roots.map fun τ => max (w (z - h)) (w ((h : Ω) - τ))).prod := hgb j
    _ ≤ w Q.leadingCoeff * (η₁ ^ P.natDegree * (Q.roots.map fun τ => w (z - τ)).prod) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

lemma isIntegral_and_minpoly_natDegree_lt_and_ne_of_mem_roots (E : IntermediateField k Ω) (z : Ω) (hz : z ∉ E) (hzp : z ^ p ∈ E)
    (P : E[X]) (hP : P.natDegree < p) (τ : Ω) (hτ : τ ∈ (P.map (algebraMap E Ω)).roots) :
    IsIntegral E τ ∧ (minpoly E τ).natDegree < p ∧ z ≠ τ := by
  have hP0 : P ≠ 0 := by
    rintro rfl; simp at hτ
  have haev : aeval τ P = 0 := by
    have := (mem_roots'.1 hτ).2
    rwa [IsRoot, ← eval₂_eq_eval_map, ← aeval_def] at this
  have hint : IsIntegral E τ := IsAlgebraic.isIntegral ⟨P, hP0, haev⟩
  refine ⟨hint, lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd E τ haev) hP0) hP, ?_⟩
  rintro rfl
  have h1 := natDegree_le_of_dvd (minpoly.dvd E z haev) hP0
  rw [← X_pow_sub_C_eq_minpoly E z hz hzp, natDegree_X_pow_sub_C] at h1
  omega

theorem exists_val_taylor_coeff_term_le_mul_val_aeval [IsAlgClosed Ω] (hA4 : LocalMonomialization.PthRootInfDistLe k Ω w p) (E : IntermediateField k Ω) (z : Ω)
    (hz : z ∉ E) (hzp : z ^ p ∈ E) (S : Finset E[X]) (hS : ∀ P ∈ S, P.natDegree < p)
    (η : ℝ≥0) (hη : 1 < η) :
    ∃ h : E, ∀ P ∈ S, ∀ j, w (((taylor h P).coeff j : Ω) * (z - h) ^ j) ≤ η * w (aeval z P) := by
  classical
  set η₁ : ℝ≥0 := η ^ ((p : ℝ)⁻¹) with hη₁
  have h1 : 1 < η₁ := NNReal.one_lt_rpow hη (by have := hp.out.pos; positivity)
  have hη₁p : η₁ ^ p = η := NNReal.rpow_inv_natCast_pow η hp.out.ne_zero
  set T : Finset Ω := S.biUnion fun P => (P.map (algebraMap E Ω)).roots.toFinset with hT
  have hgood : ∃ h : E, ∀ τ ∈ T, w (z - h) ≤ η₁ * w (z - τ) := by
    by_cases hne : T.Nonempty
    · obtain ⟨τ₀, hτ₀, hmin⟩ := T.exists_min_image (fun τ => w (z - τ)) hne
      obtain ⟨P, hPS, hτP⟩ := Finset.mem_biUnion.1 hτ₀
      obtain ⟨hint, hdeg, hne'⟩ := isIntegral_and_minpoly_natDegree_lt_and_ne_of_mem_roots E z hz hzp P (hS P hPS) τ₀ (Multiset.mem_toFinset.1 hτP)
      have hd := (hA4 E z τ₀ hzp hz hint hdeg).1
      have hpos : 0 < w (z - τ₀) := by
        rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact sub_ne_zero.2 hne'
      have hlt : LocalMonomialization.infDist w z E < η₁ * w (z - τ₀) :=
        lt_of_le_of_lt hd (lt_mul_of_one_lt_left hpos h1)
      obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨c, fun τ hτ => hc.le.trans (mul_le_mul_of_nonneg_left (hmin τ hτ) (by positivity))⟩
    · exact ⟨0, fun τ hτ => (hne ⟨τ, hτ⟩).elim⟩
  obtain ⟨h, hh⟩ := hgood
  refine ⟨h, fun P hPS j => ?_⟩
  refine (val_taylor_coeff_term_le_pow_natDegree_mul_val_aeval w E z P h η₁ h1.le (fun τ hτ => hh τ ?_) j).trans ?_
  · exact Finset.mem_biUnion.2 ⟨P, hPS, Multiset.mem_toFinset.2 hτ⟩
  · rw [← hη₁p]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1.le (hS P hPS).le) (by positivity)

end
end Desingularization.SemistableReduction.ImmediateExtensions.DerivationExtension
