import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

theorem exists_fg_subalgebra_isPIndependent_spanning (p : ℕ) [hp : Fact p.Prime] (κ F : Type u) [Field κ] [CharP κ p] [Field F] [CharP F p] [Algebra κ F]
    (hκ : IsFFinite κ p) (v : Valuation F ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (t' τ : ι → F) (r : ℕ) (σ : Fin r → ι)
    (U : Finset ι) (S A₂ B : Subalgebra κ F) (K : IntermediateField κ F) (hr : 0 < r)
    (hv : ∀ f ∈ S, v f ≤ 1) (hinv : ∀ f ∈ S, v f = 1 → f⁻¹ ∈ S) (hI' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t') (ht'S : ∀ i, t' i ∈ S)
    (hS' : PSpansWithin p (S : Set F) t') (hσ : ∀ i, σ i ∈ U) (hU : ∀ i ∈ U, v (t' i) < 1)
    (hres : ∀ a : (ι → Fin p) → F, (∀ I, a I ∈ S) →
      v (∑ I ∈ Finset.univ.filter (fun I : ι → Fin p => ∀ i ∈ U, (I i : ℕ) = 0), pMonomial p t' I * a I ^ p) < 1 →
      ∀ I : ι → Fin p, (∀ i ∈ U, (I i : ℕ) = 0) → v (a I) < 1)
    (hpr : ∀ i, ∀ a ∈ S, ∀ b ∈ S, (∃ y ∈ S, a * b = t' (σ i) * y) → (∃ y ∈ S, a = t' (σ i) * y) ∨ ∃ y ∈ S, b = t' (σ i) * y)
    (hA₂ : A₂.FG) (hB : B.FG) (h2B : A₂ ≤ B) (hBS : B ≤ S) (hK : ∀ f, f ∈ K ↔ ∃ g ∈ A₂, ∃ h ∈ A₂, f = g / h)
    (hτ : ∀ i, τ i ∈ A₂)
    (hτc : ∀ a ∈ A₂, ∃ c : (ι → Fin p) → F, a = ∑ I, pMonomial p τ I * c I ^ p ∧
      ∀ I, ∃ b ∈ A₂, IsUnitTimesMonomial v S (fun i => t' (σ i)) b ∧ c I * b ∈ A₂)
    (hBd : ∀ f ∈ B, ∃ b ∈ A₂, IsUnitTimesMonomial v S (fun i => t' (σ i)) b ∧ f * b ∈ A₂)
    (hden : ∀ i, ∃ g ∈ centerLocalizationSet v (B : Set F), ∃ z ∈ S, t' i = g + (∏ i, t' (σ i)) ^ p * z) :
    ∃ (A' : Subalgebra κ F) (t : ι → F), A'.FG ∧ B ≤ A' ∧ A' ≤ S ∧ (∀ f ∈ A', f ∈ K) ∧ (∀ i, t i ∈ A') ∧
      (∀ i, ∃ z ∈ S, t i = t' i + (∏ l, t' (σ l)) ^ p * z) ∧ (∀ i, ∃ e ∈ S, v e = 1 ∧ t (σ i) = t' (σ i) * e) ∧
      Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t ∧ PSpansWithin p (centerLocalization v A' : Set F) t ∧ PSpansWithin p (K : Set F) t ∧
      (∀ f ∈ centerLocalization v A', v f < 1 → ∃ a : ι → F, (∀ i, a i ∈ centerLocalization v A') ∧ f = ∑ i ∈ U, a i * t i) ∧
      (∀ b ∈ centerLocalization v A', IsUnitTimesMonomial v S (fun i => t' (σ i)) b → IsUnitTimesMonomial v (centerLocalization v A') (fun i => t (σ i)) b) ∧
      ∀ f ∈ centerLocalization v A', ∃ b ∈ A₂, IsUnitTimesMonomial v S (fun i => t' (σ i)) b ∧ f * b ∈ A₂ := by
  classical
  set μ : F := ∏ i, t' (σ i) with hμdef
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
  have hx : ∀ i, t' (σ i) ≠ 0 := fun i => ne_zero_of_isPIndependent hI' _
  have hxS : ∀ i, t' (σ i) ∈ S := fun i => ht'S _
  have hrest : ∀ i, ∃ y ∈ S, μ = t' (σ i) * y := fun i =>
    ⟨∏ l ∈ Finset.univ.erase i, t' (σ l), Subalgebra.prod_mem _ fun l _ => hxS l,
      (Finset.mul_prod_erase _ (fun l => t' (σ l)) (Finset.mem_univ i)).symm⟩
  have hμS : μ ∈ S := Subalgebra.prod_mem _ fun l _ => hxS l
  have hlt : ∀ a b : F, v a < 1 → b ∈ S → v (a * b) < 1 := fun a b ha hb => by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hv _ hb)) ha
  have hμ1 : v μ < 1 := by
    obtain ⟨y, hy, e⟩ := hrest ⟨0, hr⟩
    rw [e]; exact hlt _ _ (hU _ (hσ _)) hy
  choose t htc z hz htz using hden
  choose g hg h hh hh1 hgh using htc
  have htt : ∀ i, ∃ z ∈ S, t i = t' i + μ ^ p * z := fun i => ⟨-z i, S.neg_mem (hz i), by rw [htz i]; ring⟩
  obtain ⟨hI, hS⟩ := isPIndependent_and_pSpansWithin_of_sub_mem_pow hv hinv hI' ht'S hS' hμS hμ1 htt
  have hunit : ∀ i, ∃ e ∈ S, v e = 1 ∧ t (σ i) = t' (σ i) * e := fun i => by
    obtain ⟨y, hy, e⟩ := hrest i
    obtain ⟨w, hw, e'⟩ := htt (σ i)
    obtain ⟨m, hm⟩ : ∃ m, p - 1 = m + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
    have hS1 : μ ^ m * y * w ∈ S := S.mul_mem (S.mul_mem (S.pow_mem hμS _) hy) hw
    refine ⟨1 + μ * (μ ^ m * y * w), S.add_mem S.one_mem (S.mul_mem hμS hS1), v.map_one_add_of_lt (hlt _ _ hμ1 hS1), ?_⟩
    rw [e', hp1, hm, pow_succ μ (m + 1)]
    nth_rewrite 2 [e]
    ring
  let A₁ : Subalgebra κ F := B ⊔ Algebra.adjoin κ (Set.range fun i => (h i)⁻¹)
  have hA₁ : A₁.FG := hB.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  have hB1 : B ≤ A₁ := le_sup_left
  have h1S : A₁ ≤ S := sup_le hBS (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hinv _ (hBS (hh i)) (hh1 i)))
  have h1d : A₁ ≤ monomialDenominators v S A₂ _ hx := sup_le (fun f hf => hBd f hf) (Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩; exact inv_mem_monomialDenominators (hBd _ (hh i)) (isUnitTimesMonomial_of_valuation_eq_one (hBS (hh i)) (hh1 i))))
  have ht₁ : ∀ i, t i ∈ A₁ := fun i => by
    rw [hgh i, div_eq_mul_inv]
    exact A₁.mul_mem (hB1 (hg i)) ((le_sup_right : _ ≤ A₁) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have h21 : A₂ ≤ A₁ := h2B.trans hB1
  have hcomp := hasPBasisComponentsIn_monomialDenominators_of_le (p := p) hv hxS hx hpr hI hS h21 h1d h1S ht₁ hτ fun a ha => by
    obtain ⟨c, e, hc⟩ := hτc a ha; exact ⟨c, hc, e⟩
  obtain ⟨j, hj, mj, hcond⟩ := exists_isUnitTimesMonomial_conductor (p := p) hκ t A₁ hA₁ hx hcomp
  have j0 := ne_zero_of_isUnitTimesMonomial hx mj
  have hA₂K : ∀ a ∈ A₂, a ∈ K := fun a ha => (hK a).2 ⟨a, ha, 1, A₂.one_mem, (div_one a).symm⟩
  have hdK : ∀ f ∈ monomialDenominators v S A₂ _ hx, f ∈ K := fun f ⟨b, hb, mb, hf⟩ =>
    (hK f).2 ⟨_, hf, b, hb, (mul_div_cancel_right₀ f (ne_zero_of_isUnitTimesMonomial hx mb)).symm⟩
  have hKsp : PSpansWithin p (K : Set F) t := fun f hf => by
    obtain ⟨a, ha, b, hb, rfl⟩ := (hK f).1 hf
    by_cases b0 : b = 0
    · rw [b0, div_zero]; exact hasPBasisComponentsIn_zero (p := p) t K.toSubalgebra
    have h1 : HasPBasisComponentsIn p t K.toSubalgebra (j ^ p * (a * b ^ (p - 1))) :=
      hasPBasisComponentsIn_of_le (fun f hf => hdK f (h1d hf)) (hcond _ (h21 (A₂.mul_mem ha (A₂.pow_mem hb _))))
    have h2 := hasPBasisComponentsIn_mul_pow t _ h1 (c := j⁻¹ * b⁻¹) (mul_mem (K.inv_mem (hdK j (h1d hj))) (K.inv_mem (hA₂K b hb)))
    rw [show j ^ p * (a * b ^ (p - 1)) * (j⁻¹ * b⁻¹) ^ p = a / b by
      rw [div_eq_mul_pow_mul_inv_pow (p := p) a b b0, mul_pow, inv_pow j]; field_simp] at h2
    exact h2
  have hadj : IntermediateField.adjoin κ (A₁ : Set F) = K := le_antisymm
    (IntermediateField.adjoin_le_iff.2 fun f hf => hdK f (h1d hf)) fun f hf => by
      obtain ⟨a, ha, b, hb, rfl⟩ := (hK f).1 hf
      exact div_mem (IntermediateField.subset_adjoin _ _ (h21 ha)) (IntermediateField.subset_adjoin _ _ (h21 hb))
  obtain ⟨A', hfg, h1, hle, hjr, hsp⟩ := existsFGPBasisSubalgebraBetween (p := p) κ F t A₁ S j hκ hA₁ hI ht₁ (hadj ▸ hKsp) hj j0 hcond h1S hS
  have ht : ∀ i, t i ∈ A' := fun i => h1 (ht₁ i)
  have hRS : centerLocalization v A' ≤ S := centerLocalization_le hinv hle
  have hA'd : A' ≤ monomialDenominators v S A₂ _ hx := fun f hf => by
    obtain ⟨n, hn⟩ := hjr f hf
    have := mul_mem (h1d hn) (inv_mem_monomialDenominators (h1d (A₁.pow_mem hj n)) (isUnitTimesMonomial_pow hx mj n))
    rwa [mul_comm (j ^ n) f, mul_inv_cancel_right₀ (pow_ne_zero n j0)] at this
  have hRd : centerLocalization v A' ≤ monomialDenominators v S A₂ _ hx := by
    rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hA'd ha) (inv_mem_monomialDenominators (hA'd hb) (isUnitTimesMonomial_of_valuation_eq_one (hle hb) hb1))
  have hunit' := hunit
  choose e heS he1 hte using hunit
  have hxv : ∀ i, v (t (σ i)) < 1 := fun i => by rw [hte i]; exact hlt _ _ (hU _ (hσ i)) (heS i)
  let P : F → Prop := fun m => m ∈ S ∧ ∀ y ∈ S, m * y ∈ centerLocalization v A' → y ∈ centerLocalization v A'
  have hPm : ∀ m n, P m → P n → P (m * n) := fun m n hm hn => ⟨S.mul_mem hm.1 hn.1, fun y hy h =>
    hn.2 y hy (hm.2 (n * y) (S.mul_mem hn.1 hy) (by rwa [← mul_assoc]))⟩
  have hP1 : P 1 := ⟨S.one_mem, fun y _ h => by simpa using h⟩
  have hPx : ∀ i (n : ℕ), P (t (σ i) ^ n) := fun i n => by
    induction n with
    | zero => simpa using hP1
    | succ k ih =>
      rw [pow_succ]
      exact hPm _ _ ih ⟨hle (ht _), fun y hy h => mem_centerLocalization_of_mul_mem hI A' hfg hle ht hsp hS hv (σ i) (hxv i) (ne_zero_of_isPIndependent hI _) hy h⟩
  have hspR : PSpansWithin p (centerLocalization v A' : Set F) t := by
    rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
    rw [div_eq_mul_pow_mul_inv_pow (p := p) a b (ne_zero_of_valuation_eq_one hb1)]
    exact hasPBasisComponentsIn_mul_pow t (centerLocalization v A') (hasPBasisComponentsIn_of_le (le_centerLocalization _) (hsp _ (A'.mul_mem ha (A'.pow_mem hb _))))
      (inv_mem_centerLocalization (le_centerLocalization _ hb) hb1)
  refine ⟨A', t, hfg, hB1.trans h1, hle, fun f hf => hdK f (hA'd hf), ht, htt, hunit', hI, hspR, hKsp, ?_, ?_, fun f hf => hRd hf⟩
  · let R := centerLocalization v A'
    haveI : IsNoetherianRing R := isNoetherianRing_centerLocalization A' hfg
    let m : Ideal R :=
      { carrier := {f | v (f : F) < 1}
        add_mem' := fun ha hb => lt_of_le_of_lt (v.map_add _ _) (max_lt ha hb)
        zero_mem' := by simp
        smul_mem' := fun c x hx => by
          change v ((c : F) * x) < 1
          rw [mul_comm]; exact hlt _ _ hx (hRS c.2) }
    let tR : ι → R := fun i => ⟨t i, le_centerLocalization _ (ht i)⟩
    let J : Ideal R := Ideal.span (Set.range fun i : U => tR i)
    have htv : ∀ i, v (t i - t' i) < 1 := fun i => by
      obtain ⟨w, hw, e'⟩ := htt i
      rw [e', add_sub_cancel_left, hp1, pow_succ', mul_assoc]
      exact hlt _ _ hμ1 (S.mul_mem (S.pow_mem hμS _) hw)
    have hmon : ∀ I : ι → Fin p, v (pMonomial p t I - pMonomial p t' I) < 1 := fun I => by
      let M : Ideal S :=
        { carrier := {f | v (f : F) < 1}
          add_mem' := fun ha hb => lt_of_le_of_lt (v.map_add _ _) (max_lt ha hb)
          zero_mem' := by simp
          smul_mem' := fun c x hx => by
            change v ((c : F) * x) < 1
            rw [mul_comm]; exact hlt _ _ hx c.2 }
      have : Ideal.Quotient.mk M (∏ i, (⟨t i, hle (ht i)⟩ : S) ^ (I i : ℕ)) =
          Ideal.Quotient.mk M (∏ i, (⟨t' i, ht'S i⟩ : S) ^ (I i : ℕ)) := by
        simp only [map_prod, map_pow]
        exact Finset.prod_congr rfl fun i _ => congrArg (· ^ (I i : ℕ)) (Ideal.Quotient.eq.2 (htv i))
      have := Ideal.Quotient.eq.1 this
      change v _ < 1 at this
      simpa [pMonomial] using this
    have hJm : ∀ f ∈ J, v (f : F) < 1 := fun f hf => (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      change v (t i) < 1
      rw [show t i = (t i - t' i) + t' i by ring]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt (htv i) (hU i i.2))) : J ≤ m) hf
    have hm : m ≤ J ⊔ m • m := fun f hf => by
      obtain ⟨a, ha, e0⟩ := hspR f f.2
      let aR : (ι → Fin p) → R := fun I => ⟨a I, ha I⟩
      let q : (ι → Fin p) → Prop := fun I => ∀ i ∈ U, (I i : ℕ) = 0
      have e1 : f = ∑ I ∈ Finset.univ.filter q, pMonomial p tR I * aR I ^ p +
          ∑ I ∈ Finset.univ.filter (fun I => ¬ q I), pMonomial p tR I * aR I ^ p := by
        rw [Finset.sum_filter_add_sum_filter_not]
        exact Subtype.ext (by rw [e0]; simp [pMonomial, tR, aR])
      have h2 : ∑ I ∈ Finset.univ.filter (fun I => ¬ q I), pMonomial p tR I * aR I ^ p ∈ J := J.sum_mem fun I hI' => by
        have := (Finset.mem_filter.1 hI').2
        simp only [q, not_forall] at this
        obtain ⟨i, hi, h0⟩ := this
        refine J.mul_mem_right _ ?_
        rw [pMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact J.mul_mem_right _ (J.pow_mem_of_mem (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩) _ (Nat.pos_of_ne_zero h0))
      have h3 : v (∑ I ∈ Finset.univ.filter q, pMonomial p t I * a I ^ p) < 1 := by
        have : ∑ I ∈ Finset.univ.filter q, pMonomial p tR I * aR I ^ p ∈ m := by
          rw [← sub_eq_iff_eq_add.2 e1]; exact m.sub_mem hf (hJm _ h2)
        change v _ < 1 at this
        simpa [pMonomial, tR, aR] using this
      have h4 := hres a (fun I => hRS (ha I)) (by
        rw [show ∑ I ∈ Finset.univ.filter q, pMonomial p t' I * a I ^ p = ∑ I ∈ Finset.univ.filter q, pMonomial p t I * a I ^ p -
          ∑ I ∈ Finset.univ.filter q, (pMonomial p t I - pMonomial p t' I) * a I ^ p by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun I _ => by ring]
        exact lt_of_le_of_lt (v.map_sub _ _) (max_lt h3 (v.map_sum_lt one_ne_zero fun I _ =>
          hlt _ _ (hmon I) (S.pow_mem (hRS (ha I)) _))))
      rw [e1]
      refine Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.sum_mem _ fun I hI' => ?_)) (Submodule.mem_sup_left h2)
      have hI1 : aR I ∈ m := h4 I (Finset.mem_filter.1 hI').2
      refine Ideal.mul_mem_left _ _ ?_
      rw [hp1, pow_succ]
      exact Submodule.smul_mem_smul (m.pow_mem_of_mem hI1 _ (by have := hp.out.two_le; omega)) hI1
    have hjac : m ≤ Ideal.jacobson ⊥ := fun x hx => Ideal.mem_jacobson_bot.2 fun y => by
      have h1 : v ((x * y + 1 : R) : F) = 1 := by
        rw [add_comm]; exact v.map_one_add_of_lt (hlt _ _ hx (hRS y.2))
      exact isUnit_iff_exists_inv.2 ⟨⟨_, inv_mem_centerLocalization (x * y + 1).2 h1⟩, Subtype.ext (mul_inv_cancel₀ (ne_zero_of_valuation_eq_one h1))⟩
    have hle' := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian m) hjac hm
    intro f hf hf1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hle' (show (⟨f, hf⟩ : R) ∈ m from hf1))
    refine ⟨fun i => if h : i ∈ U then c ⟨i, h⟩ else 0, fun i => by
      by_cases h : i ∈ U
      · simp only [dif_pos h]; exact (c _).2
      · simp only [dif_neg h]; exact zero_mem _, ?_⟩
    rw [← Finset.sum_attach, show f = _ from (congrArg Subtype.val hc).symm]
    simp [tR]
  · rintro b hbR ⟨u, hu, hu1, α, hb⟩
    have hzS : ∀ i (n : ℤ), e i ^ n ∈ S := fun i n => by
      cases n with
      | ofNat n => simpa using S.pow_mem (heS i) n
      | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem (hinv _ (heS i) (he1 i)) _
    let u' : F := u * ∏ i, e i ^ (-α i)
    have hb' : b = u' * ∏ i, t (σ i) ^ α i := by
      rw [hb, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have := zpow_ne_zero (α i) (ne_zero_of_valuation_eq_one (he1 i))
      rw [hte i, mul_zpow, zpow_neg]; field_simp
    have hP : P (∏ i, t (σ i) ^ (α i).toNat) := Finset.prod_induction _ P hPm hP1 fun i _ => hPx i _
    refine ⟨u', hP.2 _ (S.mul_mem hu (Subalgebra.prod_mem _ fun i _ => hzS i _)) ?_, ?_, α, hb'⟩
    · have : (∏ i, t (σ i) ^ (α i).toNat) * u' = b * ∏ i, t (σ i) ^ (-α i).toNat := by
        rw [hb', mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (ne_zero_of_isPIndependent hI _)]
        congr 1; omega
      rw [this]; exact mul_mem hbR (prod_mem fun i _ => pow_mem (le_centerLocalization _ (ht _)) _)
    · rw [map_mul, hu1, one_mul, map_prod]
      exact Finset.prod_eq_one fun i _ => by rw [map_zpow₀, he1, one_zpow]

end Desingularization.LogResolution.ThickLocalUniformization
