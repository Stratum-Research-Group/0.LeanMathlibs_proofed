import Desingularization.SemistableReduction.SameTranscendenceDegree.MonomialChartOfDifference
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem taylor_coeff_mem_of_coeffsMem (l : IntermediateField k Ω) (ψ : Polynomial Ω) (hψ : CoeffsMem l ψ) {c : Ω}
    (hc : c ∈ l) (n : ℕ) : (taylor c ψ).coeff n ∈ l := by
  rw [taylor_coeff, eval_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hc _)
  rw [hasseDeriv_coeff]
  exact mul_mem (_root_.natCast_mem _ _) (hψ _)

theorem rootCount_taylor_le_potential {l : IntermediateField k Ω} {U c c0 : Ω} (ψ : Polynomial Ω)
    (hmin : ∀ c' ∈ l, w (U - c0) ≤ w (U - c')) (hcρ : w (U - c) = w (U - c0)) :
    rootCount (taylor c ψ) (fun τ => w (U - c - τ) < w (U - c)) ≤ potential w l U ψ := by
  classical
  unfold rootCount potential
  rw [PotentialDecrease.roots_taylor, Multiset.filter_map, Multiset.card_map]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun τ h c' hc' => ?_)
  simp only [Function.comp] at h
  rw [show U - c - (τ - c) = U - τ by ring, hcρ] at h
  exact h.trans_le (hmin c' hc')

theorem mul_laurentMonomial_div_eq {ι : Type} [Fintype ι] {x : ι → Ω} (hx : ∀ i, x i ≠ 0) {u v v' : Ω} (hu : u ≠ 0)
    (hv' : v' ≠ 0) (a a' : ι → ℤ) (j j' : ℕ) :
    v * laurentMonomial x a * u ^ j / (v' * laurentMonomial x a' * u ^ j') =
      v / v' * (laurentMonomial x (a - a') * u ^ ((j : ℤ) - j')) := by
  have h1 : laurentMonomial x (a - a') = laurentMonomial x a / laurentMonomial x a' := by
    rw [sub_eq_add_neg, laurentMonomial_add hx, laurentMonomial_neg, div_eq_mul_inv]
  have hm : laurentMonomial x a' ≠ 0 := laurentMonomial_ne_zero hx a'
  rw [h1, zpow_sub₀ hu, zpow_natCast, zpow_natCast]
  field_simp

theorem exists_isGoodChart_memMonomialMultiple (hR : ToricRefinement k Ω w) {l : IntermediateField k Ω} {U u c hd f g : Ω} {q : ℕ}
    {ψ : Polynomial Ω} (A : Subalgebra k Ω) (Ψ : Finset Ω) (C : MonomialChart w (l ⊔ k⟮U⟯))
    (hu : u = U - c) (hU1 : w U < 1) (hcc : c = 0 ∨ (w c = w U ∧ w u < w U))
    (hhd : hd ∈ A) (hchd : c * hd ∈ A) (hrK : 0 < Desingularization.rationalRank (Desingularization.restrict w (l ⊔ k⟮U⟯ : IntermediateField k Ω)))
    (hC1 : C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {u})) (hCΨ : ∀ a ∈ Ψ, C.IsAdaptedMonomial a) (hCc : c ≠ 0 → C.IsAdaptedMonomial c)
    (hChd : C.IsMonomial hd) (hCy : C.IsMonomial (ψ.eval U)) (hCu : C.IsMonomial u) (hCg : C.IsMultipleOfFullMonomial g)
    (hf : f = u ^ q * g) :
    ∃ C' : MonomialChart w (l ⊔ k⟮U⟯), IsGoodChart w C' A U Ψ ψ ∧ MemMonomialMultiple w C' f (w u ^ q) := by
  classical
  have hcR : c ∈ C.R := by
    by_cases h0 : c = 0
    · rw [h0]; exact zero_mem _
    · refine (hCc h0).2.1 ?_
      rcases hcc with h | h
      · exact absurd h h0
      · exact h.1.le.trans hU1.le
  have huR : u ∈ C.R :=
    hC1.1 ((le_sup_right : Algebra.adjoin k {u} ≤ _) (Algebra.subset_adjoin rfl))
  have hUR : U ∈ C.R := by
    have h := add_mem huR hcR
    rwa [show u + c = U by rw [hu]; ring] at h
  have hden : C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {U}) := by
    refine MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator (C := C) hC1
      (sup_le (le_sup_left.trans hC1.1) (Algebra.adjoin_le ?_)) ?_
    · rintro z rfl; exact hUR
    obtain ⟨D, hAD, hD⟩ := C.exists_subalgebra_hasMonomialDenominator_iff (A ⊔ Algebra.adjoin k {U})
    intro z hz
    refine (hD z).1 ?_
    refine (sup_le (le_sup_left.trans hAD) (Algebra.adjoin_le ?_)) hz
    rintro _ rfl
    have hUD : U ∈ D := hAD ((le_sup_right : Algebra.adjoin k {U} ≤ _) (Algebra.subset_adjoin rfl))
    have hcD : c ∈ D := by
      refine (hD c).2 ?_
      have h1 : c = c * hd / hd := by rw [mul_div_assoc, div_self hChd.ne_zero, mul_one]
      rw [h1]
      exact MonomialChart.HasMonomialDenominator.div (C := C)
        (MonomialChart.HasMonomialDenominator.of_mem (C := C) ((le_sup_left : A ≤ A ⊔ Algebra.adjoin k {U}) hchd))
        (MonomialChart.HasMonomialDenominator.of_mem (C := C) ((le_sup_left : A ≤ A ⊔ Algebra.adjoin k {U}) hhd)) hChd
    rw [hu]; exact sub_mem hUD hcD
  have key : ∃ C' : MonomialChart w (l ⊔ k⟮U⟯), (∀ g, C.IsMonomial g → C'.IsMonomial g) ∧
      (∀ g, C.IsMultipleOfFullMonomial g → C'.IsMultipleOfFullMonomial g) ∧ (∀ g, C.IsAdaptedMonomial g → C'.IsAdaptedMonomial g) ∧
      (∀ A, C.HasMonomialDenominatorsOver A → C'.HasMonomialDenominatorsOver A) ∧ ∃ β, C'.IsMonomial β ∧ w β = w U ∧ U / β ∈ C'.R := by
    rcases hcc with h0 | ⟨hcU, huU⟩
    · refine ⟨C, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, u, hCu,
        by rw [hu, h0, sub_zero], ?_⟩
      have hu0 := hCu.ne_zero
      rw [hu, h0, sub_zero] at hu0 ⊢
      rw [div_self hu0]; exact one_mem _
    · have hU0 : w U ≠ 0 := (lt_of_le_of_lt zero_le huU).ne'
      have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hcU; exact hU0 hcU.symm
      have hmc : C.IsMonomial (u / c) := hCu.div (hCc hc0).1
      obtain ⟨C', -, hsees, hmono, hinf, hsees', hden'⟩ := hR _ C {u / c} (by simpa using hmc)
      refine ⟨C', hmono, hinf, hsees', hden', c, hmono c (hCc hc0).1, hcU, ?_⟩
      have h1 : U / c = 1 + u / c := by rw [hu]; field_simp; ring
      rw [h1]
      refine add_mem (one_mem _) ((hsees (u / c) (Finset.mem_singleton_self _)).2.1 ?_)
      rw [map_div₀, hcU]
      exact div_le_one_of_le₀ huU.le zero_le
  obtain ⟨C', hmono, hinf, hsees, hden', β, hβ, hβU, hUβ⟩ := key
  refine ⟨C', ⟨hden' _ hden, fun a ha => hsees a (hCΨ a ha), hmono _ hCy,
    fun _ => ⟨β, hβ, hβU, hUβ⟩⟩, ?_⟩
  have hr' : 0 < C'.r := by rw [C'.r_eq]; exact hrK
  have hu0 : u ≠ 0 := hCu.ne_zero
  refine ⟨u ^ q * ∏ i, C'.x i, ((hmono _ hCu).pow q).mul
    (MonomialChart.IsMonomial.prod (C := C') Finset.univ (fun i _ => C'.isMonomial_monomialCoordinates i)), ?_, ?_⟩
  · rw [map_mul, map_pow, map_prod]
    refine mul_lt_of_lt_one_right (pow_pos ?_ q) (prod_lt_one_of_forall_lt_one hr' _ fun i => (C'.x_mem i).2)
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hu0)
  · rw [hf, mul_div_mul_left _ _ (pow_ne_zero q hu0)]
    exact hinf g hCg

end Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
