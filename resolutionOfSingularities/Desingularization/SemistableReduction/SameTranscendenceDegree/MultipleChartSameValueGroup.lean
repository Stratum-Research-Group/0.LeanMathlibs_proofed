import Desingularization.SemistableReduction.SameTranscendenceDegree.LinearRecentering
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.LinearChangeOfVariable

theorem multipleChartOfSameValueGroup_of_normalized {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Fact p.Prime] [CharP k p] (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hN : MultipleChartOfSameValueGroupNormalized k Ω w p)
    (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (hI : ImmediateExtensions.HenselizationIsConjugateIsometric k Ω w) (h2 : ImmediateExtensions.InfDistLeRootOfPPowApprox k Ω w p) (h3 : ImmediateExtensions.PPowApproxFarFromPPowers k Ω w p) :
    MultipleChartOfSameValueGroup k Ω w p := by
  classical
  intro l U a j ψ hE hSt hψ hCf hj hAD hval hBel K hK A hA Ψ hΨ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime (Fact.out)
  obtain ⟨ha, hs, hmin⟩ := id hAD
  have hρ0 : 0 < infDist w U l := by
    rw [pos_iff_ne_zero]
    intro h
    rw [h, zero_pow (pow_pos (Fact.out : p.Prime).pos j).ne'] at hs
    exact not_lt_zero hs
  obtain ⟨c, hc, hcR, hρc, hcase⟩ := exists_center_near rfl hρ0 hs
  obtain ⟨b, hb, hwb⟩ := hval c hc
  have hR0 : 0 < w b := hwb ▸ hρ0.trans_le hρc
  have hb0 : b ≠ 0 := (Valuation.ne_zero_iff w).1 hR0.ne'
  rw [← hwb] at hcR hρc
  have hU1 : w U ≤ 1 := by
    rcases hSt.2.2.2 with h | ⟨h, _⟩
    exacts [h.le, h.le]
  have hbU : w b ≤ w U := by
    rcases hcase with ⟨rfl, _⟩ | h
    · rw [hwb, sub_zero]
    · rw [hwb]; exact h.le
  have hcU : w (U - c) < w U → w c = w U := fun h => by
    have : c = -(U - c) + U := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg])]
  have hwc : w c ≤ 1 := by
    rcases hcase with ⟨rfl, _⟩ | h
    · simp
    · exact (hcU h).le.trans hU1
  set q := p ^ j with hq
  set R := w b with hR
  set s := w (U ^ q - a) with hsdef
  set T := (U - c) / b with hT
  set a' := (a - c ^ q) / b ^ q with ha'
  have hUT : U = b * T + c := by rw [hT]; field_simp; ring
  have hTa : T ^ q - a' = (U ^ q - a) / b ^ q := sub_div_pow_pow_sub_eq j
  have hws : w (T ^ q - a') = s / R ^ q := by rw [hTa, map_div₀, map_pow]
  have hwT : w T = 1 := by
    rw [hT, map_div₀, ← hwb]
    exact div_self hR0.ne'
  have hsR : s / R ^ q < (infDist w U l / R) ^ q := by
    rw [div_pow]
    exact div_lt_div_of_pos_right hs (pow_pos hR0 q)
  have hκ1 : (infDist w U l / R) ^ q ≤ 1 :=
    pow_le_one' (div_le_one_of_le₀ hρc zero_le) q
  have hbq : b ^ q ∈ l := pow_mem hb q
  have ha'l : a' ∈ l := div_mem (sub_mem ha (pow_mem hc q)) hbq
  have hwa' : w a' ≤ 1 := by
    have : a' = T ^ q + -(T ^ q - a') := by ring
    rw [this]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_pow, hwT, one_pow]
    · rw [Valuation.map_neg, hws]
      exact (hsR.trans_le hκ1).le
  have hlin : (C b * X + C c : Polynomial Ω).natDegree = 1 := natDegree_linear hb0
  set φ := ψ.comp (C b * X + C c) with hφ
  have hφ0 : φ ≠ 0 := by
    intro h
    rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
    · exact hψ h
    · rw [h, natDegree_C] at hlin
      exact zero_ne_one hlin
  have hφc : CoeffsMem l φ := coeffsMem_comp hCf (coeffsMem_linear hb hc)
  obtain ⟨e0, he0, he00, hsc⟩ := exists_scalar_valuation_coeff_le_one (w := w) hφ0 hφc
  set ψh := C e0 * φ with hψh
  have hψh0 : ψh ≠ 0 := mul_ne_zero (C_ne_zero.2 he00) hφ0
  have hψhc : ∀ i, ψh.coeff i ∈ l ∧ w (ψh.coeff i) ≤ 1 := fun i =>
    ⟨by rw [hψh, coeff_C_mul]; exact mul_mem he0 (hφc i), hsc i⟩
  have hev : ψh.eval T = e0 * ψ.eval U := by
    rw [hψh, eval_mul, eval_C, hφ, eval_comp]
    congr 2
    simp only [eval_add, eval_mul, eval_C, eval_X]
    exact hUT.symm
  have hK' : K = l ⊔ k⟮T⟯ := by rw [hK, hT, sup_adjoin_sub_div_eq hb hb0 hc]
  have hTtr : Transcendental l T := transcendental_sub_div hb hb0 hc hSt.2.1
  have hSR : SameRatRankResTrdeg w l (l ⊔ k⟮T⟯) := by rw [← hK', hK]; exact hSt.2.2.1
  have hκ : w (T ^ q - a') < ((infDist w U l / R) ^ q) ^ 2 := by
    rw [hws]; exact div_pow_lt_sq hR0 hcR
  have hfar : ∀ d ∈ l, (infDist w U l / R) ^ q ≤ w (a' - d ^ p) :=
    pow_le_valuation_div_sub_pow hj (h3 l U a j hs ha hmin) hb hb0 hc
  have hTτ : ∀ τ, T - τ = (U - (b * τ + c)) / b := fun τ => by
    rw [hT]; field_simp; ring
  have hP : ∀ P : Polynomial Ω, P ≠ 0 → CoeffsMem l P → P.natDegree < q → ∀ τ, P.eval τ = 0 →
      w (T ^ q - a') < w (T - τ) ^ q := by
    intro P hP0 hPc hPd τ hτ
    obtain ⟨G, hG0, hGc, hGd, hGe⟩ := exists_poly_eval_linear_root hb hb0 hc hP0 hPc hτ
    have h1 := infDist_le_valuation_sub_root hB hI h2 ha hs hmin G hG0 hGc (hGd ▸ hPd) _ hGe
    rw [hws]
    refine hsR.trans_le ?_
    rw [hTτ, map_div₀]
    gcongr
  have hcnt : rootCount ψh (fun τ => w (T - τ) ^ q ≤ w (T ^ q - a')) ≤ potential w l U ψ := by
    have h1 : rootCount ψh (fun τ => w (T - τ) ^ q ≤ w (T ^ q - a')) ≤
        rootCount ψ (fun τ => ∀ c ∈ l, w (U - τ) < w (U - c)) := by
      refine rootCount_comp_linear_le he00 hb0 fun τ hτ d hd => ?_
      rw [hws, hTτ, map_div₀, div_pow] at hτ
      have h2 : w (U - (b * τ + c)) ^ q ≤ s :=
        (div_le_div_iff_of_pos_right (pow_pos hR0 q)).1 hτ
      exact (lt_of_pow_lt_pow_left₀ q zero_le (h2.trans_lt hs)).trans_le (infDist_le U hd)
    exact h1
  obtain ⟨hd, hdA, hd0, hdl, hdm⟩ := exists_denominator_mem hA hb
  obtain ⟨he, heA, he0', hel, hem⟩ := exists_denominator_mem hA hc
  obtain ⟨cc, hcc, hcc0, hccc⟩ : ∃ cc ∈ l, cc ≠ 0 ∧ (c ≠ 0 → cc = c) := by
    by_cases h : c = 0
    · exact ⟨1, one_mem _, one_ne_zero, fun h' => absurd h h'⟩
    · exact ⟨c, hc, h, fun _ => rfl⟩
  have hA' : IsAffineModel w l ((A ⊔ Algebra.adjoin k {b}) ⊔ Algebra.adjoin k {c}) :=
    DominatedTerms.isAffineModel_sup_adjoin w hw (DominatedTerms.isAffineModel_sup_adjoin w hw hA hb (hbU.trans hU1)) hc hwc
  set Ψ' : Finset Ω := Ψ ∪ {e0, b, hd, he, cc, b / cc} with hΨ'def
  have hΨ' : ∀ x ∈ Ψ', x ∈ l ∧ x ≠ 0 := by
    intro x hx
    simp only [hΨ'def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h
    · exact hΨ x h
    · rw [h]; exact ⟨he0, he00⟩
    · rw [h]; exact ⟨hb, hb0⟩
    · rw [h]; exact ⟨hdl, hd0⟩
    · rw [h]; exact ⟨hel, he0'⟩
    · rw [h]; exact ⟨hcc, hcc0⟩
    · rw [h]; exact ⟨div_mem hb hcc, div_ne_zero hb0 hcc0⟩
  obtain ⟨Ch, hden, hsee, hmono, β1, hβm, hβw, hβR⟩ := hN l K T a' j (potential w l U ψ)
    ((infDist w U l / R) ^ q) ψh hE hSt.1 hTtr hSR hK' hwT.le hj ha'l hwa' hψh0 hψhc hκ hfar hP hcnt
    hBel _ hA' Ψ' hΨ'
  have hS : ∀ x, x = e0 ∨ x = b ∨ x = hd ∨ x = he ∨ x = cc ∨ x = b / cc → Ch.IsAdaptedMonomial x := by
    intro x hx
    refine hsee x ?_
    simp only [hΨ'def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr hx
  have mE : Ch.IsMonomial e0 := (hS _ (by simp)).1
  have mB : Ch.IsMonomial b := (hS _ (by simp)).1
  have mD : Ch.IsMonomial hd := (hS _ (by simp)).1
  have mH : Ch.IsMonomial he := (hS _ (by simp)).1
  have mC : Ch.IsMonomial cc := (hS _ (by simp)).1
  have hsub := hden.1
  have hA1 : A ≤ ((A ⊔ Algebra.adjoin k {b}) ⊔ Algebra.adjoin k {c}) ⊔ Algebra.adjoin k {T} :=
    le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hAR : A ≤ Ch.R := fun x hx => hsub (hA1 hx)
  have hbR : b ∈ Ch.R := hsub ((le_sup_right.trans (le_sup_left.trans le_sup_left) :
    Algebra.adjoin k {b} ≤ _) (Algebra.subset_adjoin rfl))
  have hcR' : c ∈ Ch.R := hsub ((le_sup_right.trans le_sup_left :
    Algebra.adjoin k {c} ≤ _) (Algebra.subset_adjoin rfl))
  have hTR : T ∈ Ch.R := hsub ((le_sup_right : Algebra.adjoin k {T} ≤ _) (Algebra.subset_adjoin rfl))
  have hUR : U ∈ Ch.R := by
    rw [hUT]
    exact add_mem (mul_mem hbR hTR) hcR'
  have hA0R : A ⊔ Algebra.adjoin k {U} ≤ Ch.R :=
    sup_le hAR (Algebra.adjoin_le (Set.singleton_subset_iff.2 hUR))
  obtain ⟨D, hD1, hD2⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff Ch (A ⊔ Algebra.adjoin k {U})
  have hbD : b ∈ D := (hD2 _).2 ⟨hd, (le_sup_left : A ≤ _) hdA, mD, (le_sup_left : A ≤ _) hdm⟩
  have hcD : c ∈ D := (hD2 _).2 ⟨he, (le_sup_left : A ≤ _) heA, mH, (le_sup_left : A ≤ _) hem⟩
  have hUD : U ∈ D := hD1 ((le_sup_right : Algebra.adjoin k {U} ≤ _) (Algebra.subset_adjoin rfl))
  have hTMemD : T ∈ D :=
    (hD2 _).2 (MonomialChart.HasMonomialDenominator.div ((hD2 _).1 (sub_mem hUD hcD)) ((hD2 _).1 hbD) mB)
  have hle : ((A ⊔ Algebra.adjoin k {b}) ⊔ Algebra.adjoin k {c}) ⊔ Algebra.adjoin k {T} ≤ D :=
    sup_le (sup_le (sup_le (le_sup_left.trans hD1)
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hbD)))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hcD)))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hTMemD))
  have hden' : Ch.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {U}) :=
    MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hden hA0R fun g hg => (hD2 g).1 (hle hg)
  refine ⟨Ch, ⟨hden', fun x hx => hsee x (Finset.mem_union_left _ hx), ?_, ?_⟩, ?_⟩
  · have : ψ.eval U = ψh.eval T / e0 := by
      rw [hev]; field_simp
    rw [this]
    exact hmono.div mE
  · intro _
    rcases hcase with ⟨h0, -⟩ | hlt
    · refine ⟨b, mB, by change R = w U; rw [hwb, h0, sub_zero], ?_⟩
      have : U / b = T := by rw [hT, h0, sub_zero]
      rwa [this]
    · have hc0 : c ≠ 0 := by
        intro h
        rw [h, sub_zero] at hlt
        exact lt_irrefl _ hlt
      have hcc' := hccc hc0
      rw [hcc'] at mC
      refine ⟨c, mC, hcU hlt, ?_⟩
      have e1 : U / c = 1 + b / c * T := by
        calc U / c = (b * T + c) / c := by rw [← hUT]
          _ = 1 + b / c * T := by field_simp; ring
      have hbc : b / c ∈ Ch.R := by
        have hs' := hS (b / cc) (by simp)
        rw [hcc'] at hs'
        refine hs'.2.1 ?_
        rw [map_div₀, hcU hlt]
        exact div_le_one_of_le₀ hbU zero_le
      rw [e1]
      exact add_mem (one_mem _) (mul_mem hbc hTR)
  · refine ⟨b ^ q * β1, (mB.pow q).mul hβm, ?_, ?_⟩
    · rw [map_mul, map_pow]
      have hRq : 0 < R ^ q := pow_pos hR0 q
      refine lt_of_le_of_lt ?_ hs
      calc R ^ q * w β1 ≤ R ^ q * (s / R ^ q) := by
            gcongr
            rw [← hws]
            exact hβw
        _ = s := by field_simp
    · have e1 : (U ^ q - a) / (b ^ q * β1) = (T ^ q - a') / β1 := by
        rw [hTa]
        field_simp
      rw [e1]
      exact hβR

end Desingularization.SemistableReduction.GoodCharts
