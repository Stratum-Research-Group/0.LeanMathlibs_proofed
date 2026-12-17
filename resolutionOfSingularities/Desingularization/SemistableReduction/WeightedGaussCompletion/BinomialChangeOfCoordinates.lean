import Desingularization.SemistableReduction.ImmediateRadicialExtensions.StableArcs

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.BinomialCoordinateChange
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_sum_lt_of_forall {ι : Type} (s : Finset ι) (f : ι → E) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ i ∈ s, ‖f i‖ < μ) : ‖∑ i ∈ s, f i‖ < μ := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs, hμ]
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt hle (h i hi)

lemma exists_norm_le_norm_unitriangular_sum {ι : Type} [Fintype ι] (deg : ι → ℕ) (M : ι → ι → E) (hM1 : ∀ i, M i i = 1)
    (hMle : ∀ i i', ‖M i i'‖ ≤ 1) (hMtri : ∀ i i', i ≠ i' → M i i' ≠ 0 → deg i' < deg i)
    (a : ι → E) (J : ι) : ∃ I', ‖a J‖ ≤ ‖∑ I, M I I' * a I‖ := by
  classical
  obtain ⟨J₁, -, hJ₁⟩ := Finset.exists_max_image Finset.univ (fun i => ‖a i‖) ⟨J, Finset.mem_univ _⟩
  set μ := ‖a J₁‖
  obtain ⟨J₀, hJ₀s, hJ₀⟩ := Finset.exists_max_image (Finset.univ.filter fun i => ‖a i‖ = μ) deg
    ⟨J₁, by simp [μ]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀s hJ₀
  refine ⟨J₀, ?_⟩
  have hJle : ‖a J‖ ≤ μ := hJ₁ J (Finset.mem_univ _)
  rcases (norm_nonneg (a J₁)).eq_or_lt with h0 | hpos
  · have : ‖a J‖ = 0 := le_antisymm (by simpa [μ, ← h0] using hJle) (norm_nonneg _)
    rw [this]; exact norm_nonneg _
  have hsplit : ∑ I, M I J₀ * a I = a J₀ + ∑ I ∈ Finset.univ.erase J₀, M I J₀ * a I := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J₀), hM1, one_mul]
  have hrest : ‖∑ I ∈ Finset.univ.erase J₀, M I J₀ * a I‖ < μ := by
    apply norm_sum_lt_of_forall _ _ hpos
    intro I hI
    have hNe : I ≠ J₀ := Finset.ne_of_mem_erase hI
    by_cases hM : M I J₀ = 0
    · simp [hM, hpos]
    have hd := hMtri I J₀ hNe hM
    have hlt : ‖a I‖ < μ := by
      rcases (hJ₁ I (Finset.mem_univ _)).lt_or_eq with h | h
      · exact h
      · exact absurd (hJ₀ I h) (not_le.mpr hd)
    calc ‖M I J₀ * a I‖ = ‖M I J₀‖ * ‖a I‖ := norm_mul _ _
      _ ≤ 1 * ‖a I‖ := by gcongr; exact hMle _ _
      _ < μ := by rw [one_mul]; exact hlt
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hJ₀s]; exact hrest.ne'),
    hJ₀s]
  exact le_trans hJle (le_max_left _ _)

end

section
variable {E : Type u} [CommRing E]

def binomialChangeCoeff {p j : ℕ} (I I' : Fin j → Fin p) : ℤ :=
  ∏ m, ((I m : ℕ).choose (I' m) : ℤ) * (-1) ^ ((I m : ℕ) - I' m)

lemma sub_one_pow_eq_sum_fin (x : E) {p n : ℕ} (hn : n < p) :
    (x - 1) ^ n = ∑ i : Fin p, ((((n.choose i : ℤ) * (-1) ^ (n - i) : ℤ)) : E) * x ^ (i : ℕ) := by
  rw [sub_eq_add_neg, add_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((((n.choose i : ℤ) * (-1) ^ (n - i) : ℤ)) : E) * x ^ i) p]
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show n + 1 ≤ p by omega))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  · intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma prod_sub_one_pow_eq_sum_binomialChangeCoeff {p j : ℕ} (w : Fin j → E) (I : Fin j → Fin p) :
    ∏ m, (w m - 1) ^ (I m : ℕ) = ∑ I' : Fin j → Fin p, (binomialChangeCoeff I I' : E) * ∏ m, w m ^ (I' m : ℕ) := by
  simp_rw [fun m => sub_one_pow_eq_sum_fin (w m) (I m).2]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Finset.prod_mul_distrib, binomialChangeCoeff]
  push_cast; rfl

lemma binomialChangeCoeff_self {p j : ℕ} (I : Fin j → Fin p) : binomialChangeCoeff I I = 1 := by
  simp [binomialChangeCoeff]

lemma le_of_binomialChangeCoeff_ne_zero {p j : ℕ} {I I' : Fin j → Fin p} (h : binomialChangeCoeff I I' ≠ 0) (m : Fin j) : I' m ≤ I m := by
  by_contra hlt
  push Not at hlt
  apply h
  apply Finset.prod_eq_zero (Finset.mem_univ m)
  rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hlt)]; simp

lemma sum_lt_sum_of_le_of_ne {p j : ℕ} {I I' : Fin j → Fin p} (hne : I ≠ I') (hle : ∀ m, I' m ≤ I m) :
    ∑ m, (I' m : ℕ) < ∑ m, (I m : ℕ) := by
  obtain ⟨m, hm⟩ : ∃ m, I' m ≠ I m := by
    by_contra h; push Not at h; exact hne (funext fun m => (h m).symm)
  exact Finset.sum_lt_sum (fun i _ => by exact_mod_cast hle i)
    ⟨m, Finset.mem_univ _, by have := hle m; exact_mod_cast lt_of_le_of_ne this hm⟩

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma le_of_forall_one_lt_le_mul {a b : ℝ} (hb : 0 ≤ b) (h : ∀ c : ℝ, 1 < c → a ≤ c * b) : a ≤ b := by
  by_contra hab
  push Not at hab
  rcases hb.eq_or_lt with h0 | hpos
  · have := h 2 one_lt_two; rw [← h0] at this hab; linarith
  · have h1 : 1 < a / b := by rw [one_lt_div hpos]; exact hab
    have := h ((1 + a / b) / 2) (by linarith)
    have h2 : (1 + a / b) / 2 * b < a := by
      have : a / b * b = a := div_mul_cancel₀ a hpos.ne'
      nlinarith
    linarith

lemma norm_mul_le_norm_sum_fin_of_hasTensorNorm {A M N : Subfield E} (hT : HasTensorNorm A M N) {r : ℕ} (x y : Fin r → E)
    (hx : ∀ s, x s ∈ M) (hy : ∀ s, y s ∈ N)
    (horth : ∀ a : Fin r → E, (∀ s, a s ∈ A) → ∀ J, ‖a J * x J‖ ≤ ‖∑ s, a s * x s‖) (J : Fin r) :
    ‖x J * y J‖ ≤ ‖∑ s, x s * y s‖ := by
  apply le_of_forall_one_lt_le_mul (norm_nonneg _)
  intro c hc
  obtain ⟨r', y', a, -, ha, h1, h2⟩ := hT r x y hx hy c hc
  have hS : 0 ≤ c * ‖∑ s, x s * y s‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have hsplit : x J * y J = x J * (y J - ∑ s', a J s' * y' s') + ∑ s', (a J s' * x J) * y' s' := by
    rw [mul_sub, Finset.mul_sum]; ring_nf
  rw [hsplit]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
  · rw [norm_mul, mul_comm]; exact h1 J
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hS fun s' _ => ?_
    rw [norm_mul]
    calc ‖a J s' * x J‖ * ‖y' s'‖ ≤ ‖∑ s, a s s' * x s‖ * ‖y' s'‖ := by
          gcongr; exact horth (fun s => a s s') (fun s => ha s s') J
      _ ≤ _ := h2 s'

lemma norm_mul_le_norm_sum_of_hasTensorNorm {A M N : Subfield E} (hT : HasTensorNorm A M N) {ι : Type} [Fintype ι] (x y : ι → E)
    (hx : ∀ s, x s ∈ M) (hy : ∀ s, y s ∈ N)
    (horth : ∀ a : ι → E, (∀ s, a s ∈ A) → ∀ J, ‖a J * x J‖ ≤ ‖∑ s, a s * x s‖) (J : ι) :
    ‖x J * y J‖ ≤ ‖∑ s, x s * y s‖ := by
  classical
  set e := Fintype.equivFin ι
  have := norm_mul_le_norm_sum_fin_of_hasTensorNorm hT (fun s => x (e.symm s)) (fun s => y (e.symm s)) (fun s => hx _)
    (fun s => hy _) (fun a ha J' => by
      have h := horth (fun i => a (e i)) (fun i => ha _) (e.symm J')
      simp only [Equiv.apply_symm_apply] at h
      rw [← Equiv.sum_comp e.symm] at h
      simpa using h) (e J)
  simp only [Equiv.symm_apply_apply] at this
  rwa [Equiv.sum_comp e.symm (fun i => x i * y i)] at this

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]

lemma norm_pow_le_norm_sum_sub_one_monomials {j : ℕ} (K : Subfield E) (w : Fin j → E)
    (hw : ∀ a : (Fin j → Fin p) → E, (∀ I, a I ∈ K) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, w m ^ (I m : ℕ)) * a I ^ p‖)
    (a : (Fin j → Fin p) → E) (ha : ∀ I, a I ∈ K) (J : Fin j → Fin p) :
    ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, (w m - 1) ^ (I m : ℕ)) * a I ^ p‖ := by
  classical
  set b : (Fin j → Fin p) → E := fun I' => ∑ I, (binomialChangeCoeff I I' : E) * a I
  have hb : ∀ I', b I' ∈ K := fun I' =>
    K.sum_mem fun I _ => K.mul_mem (K.intCast_mem _) (ha I)
  have hsum : ∑ I, (∏ m, (w m - 1) ^ (I m : ℕ)) * a I ^ p =
      ∑ I', (∏ m, w m ^ (I' m : ℕ)) * b I' ^ p := by
    have hbp : ∀ I', b I' ^ p = ∑ I, (binomialChangeCoeff I I' : E) * a I ^ p := by
      intro I'
      simp only [b]
      rw [sum_pow_char]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [mul_pow]
      congr 1
      have := map_intCast (frobenius E p) (binomialChangeCoeff I I')
      rwa [frobenius_def] at this
    simp_rw [prod_sub_one_pow_eq_sum_binomialChangeCoeff, hbp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun I _ => ?_
    ring
  obtain ⟨I', hI'⟩ := exists_norm_le_norm_unitriangular_sum (fun I => ∑ m, (I m : ℕ)) (fun I I' => (binomialChangeCoeff I I' : E))
    (fun I => by simp [binomialChangeCoeff_self]) (fun I I' => IsUltrametricDist.norm_intCast_le_one E _)
    (fun I I' hne h => sum_lt_sum_of_le_of_ne hne (le_of_binomialChangeCoeff_ne_zero (fun h0 => h (by simp [h0])))) a J
  rw [hsum]
  calc ‖a J‖ ^ p ≤ ‖b I'‖ ^ p := by gcongr
    _ ≤ _ := hw b hb I'

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]

lemma mem_iterateFrobeniusImage_one {L : Subfield E} {a : E} : a ∈ iterateFrobeniusImage p 1 L ↔ ∃ g ∈ L, g ^ p = a := by
  simp [iterateFrobeniusImage, Subfield.mem_map, frobenius_def]

lemma norm_pow_le_norm_sum_quotient_monomials {j : ℕ} (L K KK : Subfield E) (hT : HasTensorNorm (iterateFrobeniusImage p 1 L) L (iterateFrobeniusImage p 1 KK)) (hK : K ≤ KK)
    (τ θ ρ : Fin j → E) (hτ : ∀ m, τ m ∈ L) (hρ : ∀ m, ρ m ∈ K) (hρθ : ∀ m, ρ m ^ p = θ m)
    (hθ : ∀ m, θ m ≠ 0) (hn : ∀ m, ‖θ m‖ = ‖τ m‖)
    (hgr : ∀ g : (Fin j → Fin p) → E, (∀ I, g I ∈ L) → ∀ J,
      ‖(∏ m, τ m ^ (J m : ℕ)) * g J ^ p‖ ≤ ‖∑ I, (∏ m, τ m ^ (I m : ℕ)) * g I ^ p‖)
    (a : (Fin j → Fin p) → E) (ha : ∀ I, a I ∈ K) (J : Fin j → Fin p) :
    ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, (τ m / θ m) ^ (I m : ℕ)) * a I ^ p‖ := by
  set x : (Fin j → Fin p) → E := fun I => ∏ m, τ m ^ (I m : ℕ)
  set r : (Fin j → Fin p) → E := fun I => ∏ m, ρ m ^ (I m : ℕ)
  have hr0 : ∀ I, r I ≠ 0 := fun I => Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ (by
    intro h; apply hθ m; rw [← hρθ m, h, zero_pow (Fact.out : p.Prime).ne_zero])
  have hrp : ∀ I, r I ^ p = ∏ m, θ m ^ (I m : ℕ) := by
    intro I; simp only [r, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, hρθ]
  have key := norm_mul_le_norm_sum_of_hasTensorNorm hT x (fun I => (a I / r I) ^ p)
    (fun I => L.prod_mem fun m _ => L.pow_mem (hτ m) _)
    (fun I => mem_iterateFrobeniusImage_one.2 ⟨a I / r I, hK (K.div_mem (ha I) (K.prod_mem fun m _ => K.pow_mem (hρ m) _)), rfl⟩)
    (fun b hb J' => by
      choose g hg hgb using fun I => mem_iterateFrobeniusImage_one.1 (hb I)
      have h := hgr g hg J'
      simp only [x] at h ⊢
      rw [← funext hgb]
      simpa [mul_comm] using h) J
  have hsum : ∑ I, x I * (a I / r I) ^ p = ∑ I, (∏ m, (τ m / θ m) ^ (I m : ℕ)) * a I ^ p := by
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [x, div_pow, hrp, Finset.prod_div_distrib]
    ring
  rw [hsum] at key
  refine le_trans (le_of_eq ?_) key
  have hxr : ‖x J‖ = ‖r J‖ ^ p := by
    rw [← norm_pow, hrp]; simp only [x, norm_prod, norm_pow, hn]
  rw [norm_mul, norm_pow, norm_div, div_pow, hxr]
  have : ‖r J‖ ^ p ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hr0 J))
  field_simp

end

section
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

lemma exists_pBasis_repr_of_linearIndependent {j : ℕ} (u z : Fin j → F)
    (hu : ∀ x : F, ∃ a : (Fin j → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (hz : ∀ a : (Fin j → Fin p) → F, ∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p = 0 → ∀ I, a I = 0)
    (x : F) : ∃ a : (Fin j → Fin p) → F, x = ∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p := by
  classical
  set F₀ : Subfield F := (frobenius F p).fieldRange
  have hF₀ : ∀ c : F₀, ∃ a : F, a ^ p = c := fun c => by
    obtain ⟨a, ha⟩ := c.2; exact ⟨a, by rw [← ha, frobenius_def]⟩
  have hmem : ∀ a : F, a ^ p ∈ F₀ := fun a => ⟨a, by rw [frobenius_def]⟩
  set e : (Fin j → Fin p) → F := fun I => ∏ m, u m ^ (I m : ℕ)
  set f : (Fin j → Fin p) → F := fun I => ∏ m, z m ^ (I m : ℕ)
  have hsm : ∀ (c : F₀) (y : F), c • y = (c : F) * y := fun c y => rfl
  have hspan : Submodule.span F₀ (Set.range e) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha⟩ := hu x
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun I => ⟨a I ^ p, hmem _⟩, ?_⟩
    rw [ha]; simp only [hsm, e]
    exact Finset.sum_congr rfl fun I _ => mul_comm _ _
  have hfin : Module.Finite F₀ F := ⟨by rw [← hspan]; exact Submodule.fg_span (Set.finite_range e)⟩
  have h1 : Module.finrank F₀ F ≤ Fintype.card (Fin j → Fin p) := by
    have := finrank_range_le_card (R := F₀) e
    rwa [Set.finrank, hspan, finrank_top] at this
  have hind : LinearIndependent F₀ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg I
    choose a ha using fun I => hF₀ (g I)
    have h0 := hz a (by
      rw [← hg]; simp only [hsm, f, ha]; exact Finset.sum_congr rfl fun I _ => mul_comm _ _) I
    apply Subtype.ext
    rw [← ha I, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl
  have h2 := hind.fintype_card_le_finrank
  have hspz := hind.span_eq_top_of_card_eq_finrank' (le_antisymm h2 h1)
  have hx : x ∈ Submodule.span F₀ (Set.range f) := by rw [hspz]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F₀).1 hx
  choose a ha using fun I => hF₀ (c I)
  refine ⟨a, ?_⟩
  rw [← hc]; simp only [hsm, f, ← ha]
  exact Finset.sum_congr rfl fun I _ => mul_comm _ _

end
end Desingularization.SemistableReduction.AdditivePolynomials.BinomialCoordinateChange
