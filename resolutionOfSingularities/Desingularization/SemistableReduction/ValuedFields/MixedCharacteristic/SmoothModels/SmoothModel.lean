import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SmoothModels.HenselianLift
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.StandardModelRefinement
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarRoots

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_adjustment [IsAlgClosed k] {p : ℕ} (hp : p.Prime) (hp1 : w (p : Ω) < 1)
    {l : IntermediateField k Ω} {x a : Ω} {κ : ℝ≥0} (hx : w x ≤ 1) (hκ1 : κ ≤ 1) (hpκ4 : w (p : Ω) < κ ^ 4)
    (hσ : w (x - a) < κ ^ 2) (hfar : ∀ d ∈ l, κ ≤ w (a - d ^ p)) :
    ∃ e : k, w (p : Ω) ≤ w (x - (a + algebraMap k Ω e)) ^ 2 ∧ w (x - (a + algebraMap k Ω e)) < κ ^ 2 ∧
      (∀ d ∈ l, κ ≤ w (a + algebraMap k Ω e - d ^ p)) ∧
      (e ≠ 0 → w (x - (a + algebraMap k Ω e)) = w (algebraMap k Ω e)) := by
  have hpκ : w (p : Ω) < κ := hpκ4.trans_le (pow_le_of_le_one zero_le hκ1 (by norm_num))
  by_cases hA : w (p : Ω) ≤ w (x - a) ^ 2
  · exact ⟨0, by simpa using hA, by simpa using hσ, by simpa using hfar, fun h => absurd rfl h⟩
  rw [not_le] at hA
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (p : k) (n := 2) (by norm_num)
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (-e) hp.pos
  have hwe : w (algebraMap k Ω e) ^ 2 = w (p : Ω) := by
    rw [← map_pow, ← map_pow, he, map_natCast]
  have hlt : w (x - a) < w (algebraMap k Ω e) := lt_of_pow_lt_pow_left₀ 2 zero_le (hwe ▸ hA)
  have hval : w (x - (a + algebraMap k Ω e)) = w (algebraMap k Ω e) := by
    have : x - (a + algebraMap k Ω e) = (x - a) - algebraMap k Ω e := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ hlt]
  have he1 : w (algebraMap k Ω e) ≤ 1 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le ?_
    rw [hwe, one_pow]; exact hp1.le
  have hσ' : w (algebraMap k Ω e) < κ ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    rw [hwe, ← pow_mul]; exact hpκ4
  have ha1 : w (a + algebraMap k Ω e) ≤ 1 := by
    have : a + algebraMap k Ω e = x - (x - (a + algebraMap k Ω e)) := by ring
    rw [this]
    exact w.map_sub_le hx (hval.le.trans he1)
  exact ⟨e, by rw [hval, hwe], by rw [hval]; exact hσ', far_shift hp hpκ hκ1 hfar e ν hν he1 ha1,
    fun _ => hval⟩

theorem existsSmoothModel [IsAlgClosed k] {p : ℕ} [Fact p.Prime] {ϑ : ℝ≥0} (hϑ1 : w (p : Ω) < ϑ) (hϑ2 : ϑ < 1)
    (hN : ExistsNormalModel k Ω w p) (hRet : ReturnsToModel k Ω w p ϑ) (hRC : IsRamifiedReducible Ω w p) (h2 : IsAffineTwoReducible k Ω w p ϑ)
    (h3 : IsAffineThreeReducible k Ω w p ϑ) (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) (hI : ValuedFieldExtensions.HenselizationHasIsomorphicValueGroup k Ω w) (hRef : IsRefinement k Ω w) :
    ExistsSmoothModel k Ω w p ϑ := by
  classical
  intro l U c a j ψ hE hSt hψ hCf hj hAD hConv hval hBel
  have hp : p.Prime := Fact.out
  have hp1 : w (p : Ω) < 1 := hϑ1.trans hϑ2
  obtain ⟨ha, hc, hadm, hs, hLeast⟩ := id hAD
  have hq0 : 0 < p ^ j := pow_pos hp.pos j
  have hρ0 : 0 < dist w U l := by
    rw [pos_iff_ne_zero]
    intro h
    rw [h, zero_pow hq0.ne'] at hs
    exact not_lt_zero hs
  have hρq : 0 < dist w U l ^ p ^ j := pow_pos hρ0 _
  have hs' : max (w ((U - c) ^ p ^ j - a)) (ϑ * dist w U l ^ p ^ j) < dist w U l ^ p ^ j :=
    max_lt hs (mul_lt_of_lt_one_left hρq hϑ2)
  have e1 : max (w ((U - c) ^ p ^ j - a)) (ϑ * dist w U l ^ p ^ j) * dist w U l ^ p ^ j <
      dist w U l ^ (2 * p ^ j) := by
    rw [two_mul, pow_add]; exact mul_lt_mul_of_pos_right hs' hρq
  have e2 : w (p : Ω) * dist w U l ^ (4 * p ^ j) < dist w U l ^ (4 * p ^ j) :=
    mul_lt_of_lt_one_left (pow_pos hρ0 _) hp1
  have e3 : w (p : Ω) * dist w U l ^ p ^ j < ϑ * dist w U l ^ p ^ j := mul_lt_mul_of_pos_right hϑ1 hρq
  obtain ⟨r, hr1, hr2, hr3, hr⟩ := ((Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.eventually_mul_pow_lt _ _ _ _ e1).and
    ((Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.eventually_mul_pow_lt _ _ _ _ e2).and
      ((Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.eventually_mul_pow_lt _ _ _ _ e3).and self_mem_nhdsWithin))).exists
  obtain ⟨c'', hc'', hR0r, hR0R, hConv''⟩ := exists_center hc hConv hr
  have f1 : max (w ((U - c) ^ p ^ j - a)) (ϑ * dist w U l ^ p ^ j) * w (U - c'') ^ p ^ j <
      dist w U l ^ (2 * p ^ j) := lt_of_le_of_lt (by gcongr) hr1
  have f2 : w (p : Ω) * w (U - c'') ^ (4 * p ^ j) < dist w U l ^ (4 * p ^ j) :=
    lt_of_le_of_lt (by gcongr) hr2
  have f3 : w (p : Ω) * w (U - c'') ^ p ^ j < ϑ * dist w U l ^ p ^ j := lt_of_le_of_lt (by gcongr) hr3
  have hAdm'' : IsAdmissible w p ϑ (dist w U l) l U c'' j := ⟨hc'', f3⟩
  refine hRet l U c c'' a j ψ hSt hψ hCf hj hAD hConv hAdm'' hConv'' hR0R ?_
  intro K hK A hA Ψ hΨ
  obtain ⟨b, hb, hwb⟩ := hval c'' hc''
  have hρc : dist w U l ≤ w b := hwb ▸ dist_le U hc''
  have hR0 : 0 < w b := hρ0.trans_le hρc
  have hb0 : b ≠ 0 := (Valuation.ne_zero_iff w).1 hR0.ne'
  rw [← hwb] at f1 f2
  have hU1 : w U ≤ 1 := by
    rcases hSt.2.2.2 with h | ⟨h, _⟩
    exacts [h.le, h.le]
  have hb1 : w b ≤ 1 := by
    rw [hwb]
    rcases hConv'' with rfl | ⟨-, h⟩
    · rwa [sub_zero]
    · exact h.le.trans hU1
  set q := p ^ j with hq
  set a'' := a + (c - c'') ^ q with ha''
  have ha''l : a'' ∈ l := add_mem ha (pow_mem (sub_mem hc hc'') q)
  have hu'' : w ((U - c'') ^ q - a'') ≤ max (w ((U - c) ^ q - a)) (ϑ * dist w U l ^ q) := by
    refine (hRC U c c'' a j).trans (max_le_max le_rfl ?_)
    rw [max_eq_left hR0R]
    exact (hadm hj).2.le
  have hAD'' : affineData w p ϑ l U c'' a'' j (dist w U l) :=
    ⟨ha''l, hc'', fun _ => hAdm'', hu''.trans_lt hs', hLeast⟩
  set T := (U - c'') / b with hT
  set a' := a'' / b ^ q with ha'
  have hUT : U = b * T + c'' := by rw [hT]; field_simp; ring
  have huT : U - c'' = b * T := by rw [hT]; field_simp
  have hTa : T ^ q - a' = ((U - c'') ^ q - a'') / b ^ q := by rw [hT, ha', div_pow, sub_div]
  have hwT : w T = 1 := by rw [hT, map_div₀, ← hwb]; exact div_self hR0.ne'
  have hκ1 : (dist w U l / w b) ^ q ≤ 1 := pow_le_one' (div_le_one_of_le₀ hρc zero_le) q
  have hσκ' : w (T ^ q - a') < ((dist w U l / w b) ^ q) ^ 2 := by
    rw [hTa, map_div₀, map_pow]
    exact numerator_lt hR0 (lt_of_le_of_lt (by gcongr) f1)
  have hpκ4 : w (p : Ω) < ((dist w U l / w b) ^ q) ^ 4 := by
    rw [← pow_mul, mul_comm q 4, div_pow, lt_div_iff₀ (pow_pos hR0 _)]
    exact f2
  have hfar' : ∀ d ∈ l, (dist w U l / w b) ^ q ≤ w (a' - d ^ p) :=
    far_zero hj (h3 l U c'' a'' j hAD'') hb hb0
  obtain ⟨e₁, hpσ, hσκ, hfar, he₁⟩ := exists_adjustment hp hp1 (x := T ^ q) (by rw [map_pow, hwT, one_pow])
    hκ1 hpκ4 hσκ' hfar'
  have hpκ : w (p : Ω) < (dist w U l / w b) ^ q :=
    hpκ4.trans_le (pow_le_of_le_one zero_le hκ1 (by norm_num))
  have hσκ1 : w (T ^ q - (a' + algebraMap k Ω e₁)) < (dist w U l / w b) ^ q :=
    hσκ.trans_le (pow_le_of_le_one zero_le hκ1 (by norm_num))
  have ha₁l : a' + algebraMap k Ω e₁ ∈ l :=
    add_mem (div_mem ha''l (pow_mem hb q)) (l.algebraMap_mem e₁)
  have hwa₁ : w (a' + algebraMap k Ω e₁) ≤ 1 := by
    have : a' + algebraMap k Ω e₁ = T ^ q - (T ^ q - (a' + algebraMap k Ω e₁)) := by ring
    rw [this]
    exact w.map_sub_le (by rw [map_pow, hwT, one_pow]) (hσκ1.le.trans hκ1)
  have hsc0 : ∀ P ∈ ψ, ∃ e ∈ l, e ≠ 0 ∧ ∀ i, w ((C e * P.comp (C b * X + C c'')).coeff i) ≤ 1 := fun P hP =>
    exists_scale (comp_linear_ne_zero (hψ P hP) hb0) (coeff_comp (hCf P hP) (coeff_linear hb hc''))
  choose! e0 he0 he00 hsc using hsc0
  set ψh : Finset (Polynomial Ω) := ψ.image fun P => C (e0 P) * P.comp (C b * X + C c'') with hψhdef
  have hψh : ∀ P' ∈ ψh, P' ≠ 0 ∧ ∀ i, P'.coeff i ∈ l ∧ w (P'.coeff i) ≤ 1 := by
    intro P' hP'
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    refine ⟨mul_ne_zero (C_ne_zero.2 (he00 P hP)) (comp_linear_ne_zero (hψ P hP) hb0), fun i => ⟨?_, hsc P hP i⟩⟩
    rw [coeff_C_mul]
    exact mul_mem (he0 P hP) (coeff_comp (hCf P hP) (coeff_linear hb hc'') i)
  have hev : ∀ P ∈ ψ, (C (e0 P) * P.comp (C b * X + C c'')).eval T = e0 P * P.eval U := by
    intro P _
    rw [eval_mul, eval_C, eval_comp]
    congr 2
    simp only [eval_add, eval_mul, eval_C, eval_X]
    exact hUT.symm
  have hSupAdjoinShiftEq : (l ⊔ k⟮U - c''⟯ : IntermediateField k Ω) = l ⊔ k⟮T⟯ := by
    have := sup_eq (U := U - c'') hb hb0 (zero_mem l)
    rw [sub_zero] at this
    exact this.symm
  have hK' : K = l ⊔ k⟮T⟯ := by rw [hK, hSupAdjoinShiftEq]
  have hTtr : Transcendental l T := Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarRoots.transcendental hb hb0 hc'' hSt.2.1
  have hSR : HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮T⟯) := by rw [hT, sup_eq hb hb0 hc'']; exact hSt.2.2.1
  have hTτ : ∀ τ, T - τ = (U - (b * τ + c'')) / b := fun τ => by
    rw [hT]; field_simp; ring
  have hP : ∀ P : Polynomial Ω, P ≠ 0 → Coefficients l P → P.natDegree < q → ∀ τ, P.eval τ = 0 →
      (dist w U l / w b) ^ q ≤ w (T - τ) ^ q := by
    intro P hP0 hPc hPd τ hτ
    obtain ⟨G, hG0, hGc, hGd, hGe⟩ := roots_linear hb hb0 hc'' hP0 hPc hτ
    have h1 := roots_far_zero hp hϑ2 hRC hB hI h2 hj hAD G hG0 hGc (hGd ▸ hPd) _ hGe
    rw [hTτ, map_div₀]
    gcongr
  have hcnt : count (productOfFactors ψh) (fun τ => w (T - τ) ^ q ≤ w (T ^ q - (a' + algebraMap k Ω e₁))) ≤
      listPotential w l U ψ := by
    have h1 : count (productOfFactors ψh) (fun τ => w (T - τ) ^ q ≤ w (T ^ q - (a' + algebraMap k Ω e₁))) ≤
        count (∏ P ∈ ψ, P) (fun τ => ∀ c ∈ l, w (U - τ) < w (U - c)) := by
      refine count_list hψ hb0 e0 he00 fun τ hτ d hd => ?_
      have h4 := lt_of_pow_lt_pow_left₀ q zero_le (hτ.trans_lt hσκ1)
      rw [hTτ, map_div₀] at h4
      exact ((div_lt_div_iff_of_pos_right hR0).1 h4).trans_le (dist_le U hd)
    exact h1
  obtain ⟨hd, hdA, hd0, hdl, hdm⟩ := exists_denominator hA hb
  have hA' : IsAffine w l (A ⊔ Algebra.adjoin (valuationRing k w) {b}) := isAffine_sup hA hb hb1
  set Ψ' : Finset Ω := Ψ ∪ (ψ.image e0 ∪ {b, hd}) with hΨ'def
  have hΨ' : ∀ x ∈ Ψ', x ∈ l ∧ x ≠ 0 := by
    intro x hx
    simp only [hΨ'def, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | ⟨P, hP, rfl⟩ | h | h
    · exact hΨ x h
    · exact ⟨he0 P hP, he00 P hP⟩
    · rw [h]; exact ⟨hb, hb0⟩
    · rw [h]; exact ⟨hdl, hd0⟩
  obtain ⟨Ch0, hden0, hsee0, hmono0, β1, hβm, hβw, hβR⟩ := hN l K T (a' + algebraMap k Ω e₁) j (listPotential w l U ψ)
    ((dist w U l / w b) ^ q) ψh hE hSt.1 hTtr hSR hK' hwT.le hj ha₁l hwa₁ hψh hpκ hκ1 hpσ hσκ hfar hP hcnt
    hBel _ hA' Ψ' hΨ'
  obtain ⟨Ch, hden, hsee, hmono, β', hβ'm, hβ'w, hβ'R⟩ : ∃ Ch : MonomialChart w K,
      Ch.HasDenominatorsOver ((A ⊔ Algebra.adjoin (valuationRing k w) {b}) ⊔ Algebra.adjoin (valuationRing k w) {T}) ∧ (∀ x ∈ Ψ', Ch.HasCenterOn x) ∧
      (∀ P ∈ ψh, Ch.monomial (P.eval T)) ∧ ∃ β', Ch.monomial β' ∧ w β' ≤ w (T ^ q - (a' + algebraMap k Ω e₁)) ∧
        (T ^ q - a') / β' ∈ Ch.R := by
    rcases eq_or_ne e₁ 0 with h0 | h0
    · refine ⟨Ch0, hden0, hsee0, hmono0, β1, hβm, hβw, ?_⟩
      rw [h0, map_zero, add_zero] at hβR
      exact hβR
    · have he0' : algebraMap k Ω e₁ ≠ 0 := fun h => h0 ((algebraMap k Ω).injective (h.trans (map_zero _).symm))
      have hβ0 : β1 ≠ 0 := MonomialChart.monomial.ne_zero hβm
      obtain ⟨C', hR, hSees, hM, -, hS, hD, -⟩ := hRef K Ch0 {β1 / algebraMap k Ω e₁}
        (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hβm.div (Ch0.isMonomial_const h0)) (1 / 2)
        (by rw [div_lt_one (by norm_num)]; norm_num)
      refine ⟨C', hD _ hden0, fun x hx => hS _ (hsee0 x hx), fun P hP => hM _ (hmono0 P hP),
        algebraMap k Ω e₁, C'.isMonomial_const h0, (he₁ h0).ge, ?_⟩
      have h5 : β1 / algebraMap k Ω e₁ ∈ C'.R := (hSees _ (Finset.mem_singleton_self _)).2.1 (by
        rw [map_div₀, ← he₁ h0]
        exact div_le_one_of_le₀ hβw zero_le)
      have e5 : (T ^ q - a') / algebraMap k Ω e₁ =
          (T ^ q - (a' + algebraMap k Ω e₁)) / β1 * (β1 / algebraMap k Ω e₁) + 1 := by
        field_simp; ring
      rw [e5]
      exact add_mem (mul_mem (hR hβR) h5) (one_mem _)
  have hS : ∀ x, x = b ∨ x = hd → Ch.HasCenterOn x := by
    intro x hx
    refine hsee x ?_
    simp only [hΨ'def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (Or.inr hx)
  have hSe : ∀ P ∈ ψ, Ch.HasCenterOn (e0 P) := fun P hP =>
    hsee _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP)))
  have mB : Ch.monomial b := (hS _ (by simp)).1
  have mD : Ch.monomial hd := (hS _ (by simp)).1
  have hsub := hden.1
  have hAR : A ≤ Ch.R := fun x hx => hsub ((le_sup_left.trans le_sup_left : A ≤ _) hx)
  have hbR : b ∈ Ch.R := hsub ((le_sup_right.trans le_sup_left :
    Algebra.adjoin (valuationRing k w) {b} ≤ _) (Algebra.subset_adjoin rfl))
  have hTR : T ∈ Ch.R := hsub ((le_sup_right : Algebra.adjoin (valuationRing k w) {T} ≤ _) (Algebra.subset_adjoin rfl))
  have huR : U - c'' ∈ Ch.R := by rw [huT]; exact mul_mem hbR hTR
  have hA0R : A ⊔ Algebra.adjoin (valuationRing k w) {U - c''} ≤ Ch.R :=
    sup_le hAR (Algebra.adjoin_le (Set.singleton_subset_iff.2 huR))
  obtain ⟨D, hD1, hD2⟩ := MonomialChart.exists_denominatorAlgebra Ch (A ⊔ Algebra.adjoin (valuationRing k w) {U - c''})
  have hbD : b ∈ D := (hD2 _).2 ⟨hd, (le_sup_left : A ≤ _) hdA, mD, (le_sup_left : A ≤ _) hdm⟩
  have huD : U - c'' ∈ D :=
    hD1 ((le_sup_right : Algebra.adjoin (valuationRing k w) {U - c''} ≤ _) (Algebra.subset_adjoin rfl))
  have hTD : T ∈ D := (hD2 _).2 (MonomialChart.HasDenominatorsIn.div ((hD2 _).1 huD) ((hD2 _).1 hbD) mB)
  have hle : (A ⊔ Algebra.adjoin (valuationRing k w) {b}) ⊔ Algebra.adjoin (valuationRing k w) {T} ≤ D :=
    sup_le (sup_le (le_sup_left.trans hD1) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hbD)))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hTD))
  have hden' : Ch.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {U - c''}) :=
    MonomialChart.HasDenominatorsOver.of_hasDenominatorIn hden hA0R fun g hg => (hD2 g).1 (hle hg)
  refine ⟨Ch, ⟨hden', fun x hx => hsee x (Finset.mem_union_left _ hx), ?_, ?_⟩, ?_, ?_⟩
  · intro P' hP'
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 (show P' ∈ ψ.image (taylor c'') from by
      unfold taylorCoefficients at hP'; convert hP')
    have h0 := he00 P hP
    have : (taylor c'' P).eval (U - c'') = (C (e0 P) * P.comp (C b * X + C c'')).eval T / e0 P := by
      rw [hev P hP, taylor_eval, sub_add_cancel]; field_simp
    rw [this]
    exact (hmono _ (Finset.mem_image_of_mem _ hP)).div (hSe P hP).1
  · intro _
    exact ⟨b, mB, hwb, hTR⟩
  · refine ⟨b ^ q * β', (mB.pow q).mul hβ'm, ?_, ?_⟩
    · rw [map_mul, map_pow]
      have hRq : 0 < w b ^ q := pow_pos hR0 q
      calc w b ^ q * w β' ≤ w b ^ q * w (T ^ q - (a' + algebraMap k Ω e₁)) := by gcongr
        _ < w b ^ q * (dist w U l / w b) ^ q := mul_lt_mul_of_pos_left hσκ1 hRq
        _ = dist w U l ^ q := by rw [div_pow]; field_simp
    · have e6 : ((U - c'') ^ q - a'') / (b ^ q * β') = (T ^ q - a') / β' := by
        rw [hTa]; field_simp
      rw [e6]
      exact hβ'R
  · rw [huT]
    exact mB.mul (Ch.isMonomial_unit hTR hwT)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
