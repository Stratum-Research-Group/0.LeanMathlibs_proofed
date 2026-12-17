import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ExtensionBase
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem taylor_coeff_mem (l : IntermediateField k Ω) (ψ : Polynomial Ω) (hψ : Coefficients l ψ) {c : Ω}
    (hc : c ∈ l) (n : ℕ) : (taylor c ψ).coeff n ∈ l := by
  rw [taylor_coeff, eval_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hc _)
  rw [hasseDeriv_coeff]
  exact mul_mem (_root_.natCast_mem _ _) (hψ _)

theorem count_le_potential {l : IntermediateField k Ω} {U c c0 : Ω} (ψ : Polynomial Ω)
    (hmin : ∀ c' ∈ l, w (U - c0) ≤ w (U - c')) (hcρ : w (U - c) = w (U - c0)) :
    count (taylor c ψ) (fun τ => w (U - c - τ) < w (U - c)) ≤ potential w l U ψ := by
  classical
  unfold count potential
  rw [PotentialDecrease.roots_taylor, Multiset.filter_map, Multiset.card_map]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun τ h c' hc' => ?_)
  simp only [Function.comp] at h
  rw [show U - c - (τ - c) = U - τ by ring, hcρ] at h
  exact h.trans_le (hmin c' hc')

theorem count_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial Ω) (hf : ∀ i ∈ s, f i ≠ 0) (Q : Ω → Prop) :
    count (∏ i ∈ s, f i) Q = ∑ i ∈ s, count (f i) Q := by
  classical
  unfold count
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 hf), Multiset.filter_bind, Multiset.card_bind]
  rfl

theorem count_image_le {ι : Type*} [DecidableEq ι] [DecidableEq (Polynomial Ω)] (s : Finset ι) (F : ι → Polynomial Ω)
    (hF : ∀ i ∈ s, F i ≠ 0) (Q : Ω → Prop) :
    count (productOfFactors (s.image F)) Q ≤ ∑ i ∈ s, count (F i) Q := by
  classical
  have h0 : ∀ P ∈ s.image F, (fun P => P) P ≠ 0 := by
    intro P hP
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hP
    exact hF i hi
  rw [productOfFactors, count_prod (s.image F) (fun P => P) h0]
  exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

theorem exists_valuation_root {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k] {u : Ω} {γ : k} (i : ℕ)
    (h : w u ^ p ^ i = w (algebraMap k Ω γ)) : ∃ δ : k, w u = w (algebraMap k Ω δ) := by
  obtain ⟨δ, hδ⟩ := (bijective_iterateFrobenius k p i).2 γ
  rw [iterateFrobenius_def] at hδ
  refine ⟨δ, (pow_left_inj₀ zero_le zero_le (pow_ne_zero i (Fact.out : p.Prime).ne_zero)).1 ?_⟩
  rw [h, ← hδ, map_pow, map_pow]

theorem exists_center_of_reduction (hR : IsRefinement k Ω w) {l : IntermediateField k Ω} {U u c hd f g : Ω} {q : ℕ}
    {ψ : Finset (Polynomial Ω)} (A : Subalgebra (valuationRing k w) Ω) (Ψ : Finset Ω) (C : MonomialChart w (l ⊔ k⟮U⟯))
    (hu : u = U - c) (hU1 : w U < 1) (hcc : c = 0 ∨ (w c = w U ∧ w u < w U))
    (hhd : hd ∈ A) (hchd : c * hd ∈ A)
    (hC1 : C.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {u})) (hCΨ : ∀ a ∈ Ψ, C.HasCenterOn a) (hCc : c ≠ 0 → C.HasCenterOn c)
    (hChd : C.monomial hd) (hCy : ∀ P ∈ ψ, C.monomial (P.eval U)) (hCu : C.monomial u) (hCg : C.IsContainedInFull g)
    (hf : f = u ^ q * g) :
    ∃ C' : MonomialChart w (l ⊔ k⟮U⟯), IsGoodModel w C' A U Ψ ψ ∧ MemValueSet w C' f (w u ^ q) := by
  classical
  have hcR : c ∈ C.R := by
    by_cases h0 : c = 0
    · rw [h0]; exact zero_mem _
    · refine (hCc h0).2.1 ?_
      rcases hcc with h | h
      · exact absurd h h0
      · exact h.1.le.trans hU1.le
  have huR : u ∈ C.R :=
    hC1.1 ((le_sup_right : Algebra.adjoin (valuationRing k w) {u} ≤ _) (Algebra.subset_adjoin rfl))
  have hUR : U ∈ C.R := by
    have h := add_mem huR hcR
    rwa [show u + c = U by rw [hu]; ring] at h
  have hden : C.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {U}) := by
    refine MonomialChart.HasDenominatorsOver.of_hasDenominatorIn (C := C) hC1
      (sup_le (le_sup_left.trans hC1.1) (Algebra.adjoin_le ?_)) ?_
    · rintro z rfl; exact hUR
    obtain ⟨D, hAD, hD⟩ := C.exists_denominatorAlgebra (A ⊔ Algebra.adjoin (valuationRing k w) {U})
    intro z hz
    refine (hD z).1 ?_
    refine (sup_le (le_sup_left.trans hAD) (Algebra.adjoin_le ?_)) hz
    rintro _ rfl
    have hUD : U ∈ D := hAD ((le_sup_right : Algebra.adjoin (valuationRing k w) {U} ≤ _) (Algebra.subset_adjoin rfl))
    have hcD : c ∈ D := by
      refine (hD c).2 ?_
      have h1 : c = c * hd / hd := by rw [mul_div_assoc, div_self hChd.ne_zero, mul_one]
      rw [h1]
      exact MonomialChart.HasDenominatorsIn.div (C := C)
        (MonomialChart.HasDenominatorsIn.of_mem (C := C) ((le_sup_left : A ≤ A ⊔ Algebra.adjoin (valuationRing k w) {U}) hchd))
        (MonomialChart.HasDenominatorsIn.of_mem (C := C) ((le_sup_left : A ≤ A ⊔ Algebra.adjoin (valuationRing k w) {U}) hhd)) hChd
    rw [hu]; exact sub_mem hUD hcD
  have key : ∃ C' : MonomialChart w (l ⊔ k⟮U⟯), (∀ g, C.monomial g → C'.monomial g) ∧
      (∀ g, C.IsContainedInFull g → C'.IsContainedInFull g) ∧ (∀ g, C.HasCenterOn g → C'.HasCenterOn g) ∧
      (∀ A, C.HasDenominatorsOver A → C'.HasDenominatorsOver A) ∧ ∃ β, C'.monomial β ∧ w β = w U ∧ U / β ∈ C'.R := by
    rcases hcc with h0 | ⟨hcU, huU⟩
    · refine ⟨C, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, u, hCu,
        by rw [hu, h0, sub_zero], ?_⟩
      have hu0 := hCu.ne_zero
      rw [hu, h0, sub_zero] at hu0 ⊢
      rw [div_self hu0]; exact one_mem _
    · have hU0 : w U ≠ 0 := (lt_of_le_of_lt zero_le huU).ne'
      have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hcU; exact hU0 hcU.symm
      have hmc : C.monomial (u / c) := hCu.div (hCc hc0).1
      obtain ⟨C', -, hsees, hmono, hinf, hsees', hden', -⟩ :=
        hR _ C {u / c} (by simpa using hmc) 0 zero_lt_one
      refine ⟨C', hmono, hinf, hsees', hden', c, hmono c (hCc hc0).1, hcU, ?_⟩
      have h1 : U / c = 1 + u / c := by rw [hu]; field_simp; ring
      rw [h1]
      refine add_mem (one_mem _) ((hsees (u / c) (Finset.mem_singleton_self _)).2.1 ?_)
      rw [map_div₀, hcU]
      exact div_le_one_of_le₀ huU.le zero_le
  obtain ⟨C', hmono, hinf, hsees, hden', β, hβ, hβU, hUβ⟩ := key
  refine ⟨C', ⟨hden' _ hden, fun a ha => hsees a (hCΨ a ha), fun P hP => hmono _ (hCy P hP),
    fun _ => ⟨β, hβ, hβU, hUβ⟩⟩, ?_⟩
  have hu0 : u ≠ 0 := hCu.ne_zero
  have hwu0 : 0 < w u ^ q := pow_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hu0)) q
  obtain ⟨ϖ, hϖ, g', hg', hgeq⟩ := hinf g hCg
  by_cases hϖ0 : ϖ = 0
  · have hg0 : g = 0 := by rw [hgeq, hϖ0, map_zero, zero_mul]
    refine ⟨u ^ q * algebraMap k Ω C'.π, ((hmono _ hCu).pow q).mul (C'.isMonomial_const C'.pi_ne), ?_, ?_⟩
    · rw [map_mul, map_pow]; exact mul_lt_of_lt_one_right hwu0 C'.pi_lt
    · rw [hf, hg0, mul_zero, zero_div]; exact zero_mem _
  · have hϖ0' : algebraMap k Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 hϖ0
    refine ⟨u ^ q * algebraMap k Ω ϖ, ((hmono _ hCu).pow q).mul (C'.isMonomial_const hϖ0), ?_, ?_⟩
    · rw [map_mul, map_pow]; exact mul_lt_of_lt_one_right hwu0 hϖ
    · rw [hf, hgeq, mul_div_mul_left _ _ (pow_ne_zero q hu0), mul_div_cancel_left₀ _ hϖ0']
      exact hg'

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
