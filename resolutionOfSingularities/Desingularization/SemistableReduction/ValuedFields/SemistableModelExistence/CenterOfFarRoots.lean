import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.FarRootsEstimates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarRoots

theorem exists_center_of_roots_far {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Fact p.Prime] [CharP k p] (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hN : NormalizedCountCondition k Ω w p)
    (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) (hI : ValuedFieldExtensions.HenselizationHasIsomorphicValueGroup k Ω w) (h2 : ValuedFieldExtensions.LocalUniformizationOfHasPositiveCorank k Ω w p) (h3 : ValuedFieldExtensions.LocalUniformizationOfIsImmediate k Ω w p) :
    CountCondition k Ω w p := by
  classical
  intro l U a j ψ hE hSt hψ hCf hj hAD hval hBel K hK A hA Ψ hΨ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime (Fact.out)
  obtain ⟨ha, hs, hmin⟩ := id hAD
  have hρ0 : 0 < dist w U l := by
    rw [pos_iff_ne_zero]
    intro h
    rw [h, zero_pow (pow_pos (Fact.out : p.Prime).pos j).ne'] at hs
    exact not_lt_zero hs
  obtain ⟨c, hc, hcR, hρc, hcase⟩ := exists_center rfl hρ0 hs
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
  have hTa : T ^ q - a' = (U ^ q - a) / b ^ q := shift_pow j
  have hws : w (T ^ q - a') = s / R ^ q := by rw [hTa, map_div₀, map_pow]
  have hwT : w T = 1 := by
    rw [hT, map_div₀, ← hwb]
    exact div_self hR0.ne'
  have hsR : s / R ^ q < (dist w U l / R) ^ q := by
    rw [div_pow]
    exact div_lt_div_of_pos_right hs (pow_pos hR0 q)
  have hκ1 : (dist w U l / R) ^ q ≤ 1 :=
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
  have hsc0 : ∀ P ∈ ψ, ∃ e ∈ l, e ≠ 0 ∧ ∀ i, w ((C e * P.comp (C b * X + C c)).coeff i) ≤ 1 := fun P hP =>
    exists_scale (comp_linear_ne_zero (hψ P hP) hb0) (coeff_comp (hCf P hP) (coeff_linear hb hc))
  choose! e0 he0 he00 hsc using hsc0
  set ψh : Finset (Polynomial Ω) := ψ.image fun P => C (e0 P) * P.comp (C b * X + C c) with hψhdef
  have hψh : ∀ P' ∈ ψh, P' ≠ 0 ∧ ∀ i, P'.coeff i ∈ l ∧ w (P'.coeff i) ≤ 1 := by
    intro P' hP'
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    refine ⟨mul_ne_zero (C_ne_zero.2 (he00 P hP)) (comp_linear_ne_zero (hψ P hP) hb0), fun i => ⟨?_, hsc P hP i⟩⟩
    rw [coeff_C_mul]
    exact mul_mem (he0 P hP) (coeff_comp (hCf P hP) (coeff_linear hb hc) i)
  have hev : ∀ P ∈ ψ, (C (e0 P) * P.comp (C b * X + C c)).eval T = e0 P * P.eval U := by
    intro P _
    rw [eval_mul, eval_C, eval_comp]
    congr 2
    simp only [eval_add, eval_mul, eval_C, eval_X]
    exact hUT.symm
  have hK' : K = l ⊔ k⟮T⟯ := by rw [hK, hT, sup_eq hb hb0 hc]
  have hTtr : Transcendental l T := Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarRoots.transcendental hb hb0 hc hSt.2.1
  have hSR : HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮T⟯) := by rw [← hK', hK]; exact hSt.2.2.1
  have hκ : w (T ^ q - a') < ((dist w U l / R) ^ q) ^ 2 := by
    rw [hws]; exact numerator_lt hR0 hcR
  have hfar : ∀ d ∈ l, (dist w U l / R) ^ q ≤ w (a' - d ^ p) :=
    point_far hj (h3 l U a j hs ha hmin) hb hb0 hc
  have hTτ : ∀ τ, T - τ = (U - (b * τ + c)) / b := fun τ => by
    rw [hT]; field_simp; ring
  have hP : ∀ P : Polynomial Ω, P ≠ 0 → Coefficients l P → P.natDegree < q → ∀ τ, P.eval τ = 0 →
      w (T ^ q - a') < w (T - τ) ^ q := by
    intro P hP0 hPc hPd τ hτ
    obtain ⟨G, hG0, hGc, hGd, hGe⟩ := roots_linear hb hb0 hc hP0 hPc hτ
    have h1 := roots_far hB hI h2 ha hs hmin G hG0 hGc (hGd ▸ hPd) _ hGe
    rw [hws]
    refine hsR.trans_le ?_
    rw [hTτ, map_div₀]
    gcongr
  have hcnt : count (productOfFactors ψh) (fun τ => w (T - τ) ^ q ≤ w (T ^ q - a')) ≤ listPotential w l U ψ := by
    have h1 : count (productOfFactors ψh) (fun τ => w (T - τ) ^ q ≤ w (T ^ q - a')) ≤
        count (∏ P ∈ ψ, P) (fun τ => ∀ c ∈ l, w (U - τ) < w (U - c)) := by
      refine count_list hψ hb0 e0 he00 fun τ hτ d hd => ?_
      rw [hws, hTτ, map_div₀, div_pow] at hτ
      have h2 : w (U - (b * τ + c)) ^ q ≤ s :=
        (div_le_div_iff_of_pos_right (pow_pos hR0 q)).1 hτ
      exact (lt_of_pow_lt_pow_left₀ q zero_le (h2.trans_lt hs)).trans_le (dist_le U hd)
    exact h1
  obtain ⟨hd, hdA, hd0, hdl, hdm⟩ := exists_denominator hA hb
  obtain ⟨he, heA, he0', hel, hem⟩ := exists_denominator hA hc
  obtain ⟨cc, hcc, hcc0, hccc⟩ : ∃ cc ∈ l, cc ≠ 0 ∧ (c ≠ 0 → cc = c) := by
    by_cases h : c = 0
    · exact ⟨1, one_mem _, one_ne_zero, fun h' => absurd h h'⟩
    · exact ⟨c, hc, h, fun _ => rfl⟩
  have hA' : IsAffine w l ((A ⊔ Algebra.adjoin (valuationRing k w) {b}) ⊔ Algebra.adjoin (valuationRing k w) {c}) :=
    isAffine_sup (isAffine_sup hA hb (hbU.trans hU1)) hc hwc
  set Ψ' : Finset Ω := Ψ ∪ (ψ.image e0 ∪ {b, hd, he, cc, b / cc}) with hΨ'def
  have hΨ' : ∀ x ∈ Ψ', x ∈ l ∧ x ≠ 0 := by
    intro x hx
    simp only [hΨ'def, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | ⟨P, hP, rfl⟩ | h | h | h | h | h
    · exact hΨ x h
    · exact ⟨he0 P hP, he00 P hP⟩
    · rw [h]; exact ⟨hb, hb0⟩
    · rw [h]; exact ⟨hdl, hd0⟩
    · rw [h]; exact ⟨hel, he0'⟩
    · rw [h]; exact ⟨hcc, hcc0⟩
    · rw [h]; exact ⟨div_mem hb hcc, div_ne_zero hb0 hcc0⟩
  obtain ⟨Ch, hden, hsee, hmono, β1, hβm, hβw, hβR⟩ := hN l K T a' j (listPotential w l U ψ)
    ((dist w U l / R) ^ q) ψh hE hSt.1 hTtr hSR hK' hwT.le hj ha'l hwa' hψh hκ hfar hP hcnt
    hBel _ hA' Ψ' hΨ'
  have hS : ∀ x, x = b ∨ x = hd ∨ x = he ∨ x = cc ∨ x = b / cc → Ch.HasCenterOn x := by
    intro x hx
    refine hsee x ?_
    simp only [hΨ'def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (Or.inr hx)
  have hSe : ∀ P ∈ ψ, Ch.HasCenterOn (e0 P) := fun P hP =>
    hsee _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP)))
  have mB : Ch.monomial b := (hS _ (by simp)).1
  have mD : Ch.monomial hd := (hS _ (by simp)).1
  have mH : Ch.monomial he := (hS _ (by simp)).1
  have mC : Ch.monomial cc := (hS _ (by simp)).1
  have hsub := hden.1
  have hA1 : A ≤ ((A ⊔ Algebra.adjoin (valuationRing k w) {b}) ⊔ Algebra.adjoin (valuationRing k w) {c}) ⊔ Algebra.adjoin (valuationRing k w) {T} :=
    le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hAR : A ≤ Ch.R := fun x hx => hsub (hA1 hx)
  have hbR : b ∈ Ch.R := hsub ((le_sup_right.trans (le_sup_left.trans le_sup_left) :
    Algebra.adjoin (valuationRing k w) {b} ≤ _) (Algebra.subset_adjoin rfl))
  have hcR' : c ∈ Ch.R := hsub ((le_sup_right.trans le_sup_left :
    Algebra.adjoin (valuationRing k w) {c} ≤ _) (Algebra.subset_adjoin rfl))
  have hTR : T ∈ Ch.R := hsub ((le_sup_right : Algebra.adjoin (valuationRing k w) {T} ≤ _) (Algebra.subset_adjoin rfl))
  have hUR : U ∈ Ch.R := by
    rw [hUT]
    exact add_mem (mul_mem hbR hTR) hcR'
  have hA0R : A ⊔ Algebra.adjoin (valuationRing k w) {U} ≤ Ch.R :=
    sup_le hAR (Algebra.adjoin_le (Set.singleton_subset_iff.2 hUR))
  obtain ⟨D, hD1, hD2⟩ := MonomialChart.exists_denominatorAlgebra Ch (A ⊔ Algebra.adjoin (valuationRing k w) {U})
  have hbD : b ∈ D := (hD2 _).2 ⟨hd, (le_sup_left : A ≤ _) hdA, mD, (le_sup_left : A ≤ _) hdm⟩
  have hcD : c ∈ D := (hD2 _).2 ⟨he, (le_sup_left : A ≤ _) heA, mH, (le_sup_left : A ≤ _) hem⟩
  have hUD : U ∈ D := hD1 ((le_sup_right : Algebra.adjoin (valuationRing k w) {U} ≤ _) (Algebra.subset_adjoin rfl))
  have hTD : T ∈ D :=
    (hD2 _).2 (MonomialChart.HasDenominatorsIn.div ((hD2 _).1 (sub_mem hUD hcD)) ((hD2 _).1 hbD) mB)
  have hle : ((A ⊔ Algebra.adjoin (valuationRing k w) {b}) ⊔ Algebra.adjoin (valuationRing k w) {c}) ⊔ Algebra.adjoin (valuationRing k w) {T} ≤ D :=
    sup_le (sup_le (sup_le (le_sup_left.trans hD1)
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hbD)))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hcD)))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hTD))
  have hden' : Ch.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {U}) :=
    MonomialChart.HasDenominatorsOver.of_hasDenominatorIn hden hA0R fun g hg => (hD2 g).1 (hle hg)
  refine ⟨Ch, ⟨hden', fun x hx => hsee x (Finset.mem_union_left _ hx), ?_, ?_⟩, ?_⟩
  · intro P hP
    have h0 := he00 P hP
    have : P.eval U = (C (e0 P) * P.comp (C b * X + C c)).eval T / e0 P := by
      rw [hev P hP]; field_simp
    rw [this]
    exact (hmono _ (Finset.mem_image_of_mem _ hP)).div (hSe P hP).1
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

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
