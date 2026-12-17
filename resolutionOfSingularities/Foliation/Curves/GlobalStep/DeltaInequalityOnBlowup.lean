import Foliation.Curves.GlobalStep.DeltaInequalityLemmas

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem valuationDominates_of_dominates''' {μ : AddValuation K (WithTop ℤ)} {R R1 : Subalgebra k K} (h : ValuationDominates μ (R : Set K))
    (hd : Dominates R R1) : ValuationDominates μ (R1 : Set K) := by
  intro x hx
  have hxR : x ∈ R := hd.1 hx
  obtain ⟨h0, hiff⟩ := h x hxR
  refine ⟨h0, ?_⟩
  rw [hiff, isNonunitIn_iff_mem_nonUnits hxR, isNonunitIn_iff_mem_nonUnits hx]
  constructor
  · intro hn
    refine ⟨hx, fun hu => hn.2 ⟨hxR, hu.2.1, hd.1 hu.2.2⟩⟩
  · intro hn; exact hd.2 hn

theorem imageInExtension_self_le {S O : Subalgebra k K} (h : S ≤ O) : imageInExtension (L := K) S ≤ O := fun y hy => by
  obtain ⟨a, ha, rfl⟩ := mem_imageInExtension.1 hy; exact h ha

theorem orderOfDerivationLE_localEquation_nbl_bracketInvariantIdeal (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m) (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a : IdealSheaf k K}
    (ha : IsCosupportedInNonGoodLocus D X V a) {aK : ℕ → IdealSheaf k K} (hB : IsBracketPowerFamily D X W V m a aK) (k₀ : ℕ)
    {R'' R : Subalgebra k K} (hR : R ∈ V) (hdom : Dominates R'' R)
    {G : K} (hGe : IsDeltaLocalEquation D X W m R G) (e : ℕ → K) (n : K)
    (he : ∀ j ≤ k₀, e j ≠ 0 ∧ spanIn R'' (aK j R) = spanIn R'' {e j}) (hn0 : n ≠ 0)
    (hn : spanIn R'' (bracketSumProdErase aK k₀ R) = spanIn R'' {n})
    {μ : AddValuation K (WithTop ℤ)} (hμ : IsDivisorial k μ) (hcR'' : ValuationDominates μ (R'' : Set K))
    (hRZ : R ∈ preimageNonGoodLocus D X W) {OX : Subalgebra k K} (hOX : OX ∈ X) (hd : ValuationDominates μ (OX : Set K)) {l : K}
    (hl : IsLocalGeneratorAt k D OX l) :
    OrderOfDerivationLE μ (fun x => l * D x) m (μ (G * n / ∏ j ∈ Finset.range (k₀ + 1), e j)) := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have I := ChartProperties.integralClosureAxioms k
  have hk := hμ.1
  set O := nonnegSubalgebraOfAddValuation μ hk with hOdef
  have hO : IsValuationSubalgebra O := mem_or_inv_mem_nonnegSubalgebraOfAddValuation μ hk
  have hR''O : R'' ≤ O := fun x hx => (hcR'' x hx).1
  have hRO : R ≤ O := hdom.1.trans hR''O
  have hRW : R ∈ W := hV.1.1 hR
  have hcR : ValuationDominates μ (R : Set K) := valuationDominates_of_dominates''' hcR'' hdom
  have hval0 : ∀ x : K, x ∈ O → 0 ≤ μ x := fun x hx => hx

  obtain ⟨L, _, _, _, _, ch, hm', hRA⟩ := exists_kummerChart_of_mem hEx hSp hX hW hV hm hG hR
  obtain ⟨r, f, hf, i0, hfi0⟩ := exists_finite_isGeneratedOn_ne_zero ha.1 ch.isChart ch.spec_subset
  subst hm'
  have haK : ∀ j, aK j R = Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (ch.derivativePowSet f j)) := fun j => ((hB j).2.2 L ch rfl r f hf).1 R hRA
  have hGch := kummerChart_localEquation_ne_zero ch

  have hy : ∀ j, ∃ y ∈ ch.derivativePowSet f j, y ≠ 0 ∧ (∀ x ∈ aK j R, ∃ c ∈ O, x = c * y) ∧
      (∀ x ∈ ch.derivativePowSet f j, ∃ c ∈ O, x = c * y) := by
    intro j
    have hfin : (ch.derivativePowSet f j).Finite := by rw [kummerChart_derivativePowSet_eq_iteratePowerSet]; exact iteratePowerSet_finite _ _ _ _ _ _
    obtain ⟨s0, hs0, hmin⟩ := isValuationSubalgebra_exists_min_generator hO hfin ⟨_, pow_mem_derivativePowSet ch f j i0⟩
    have hmin' : ∀ x ∈ ch.derivativePowSet f j, ∃ c ∈ O, x = c * s0 := fun x hx => hmin x (Submodule.subset_span hx)
    refine ⟨s0, hs0, ?_, ?_, hmin'⟩
    · rintro rfl
      obtain ⟨c, -, hc⟩ := hmin' _ (pow_mem_derivativePowSet ch f j i0)
      rw [mul_zero] at hc; exact pow_ne_zero _ hfi0 hc
    · intro x hx
      rw [haK, I.span.2.1] at hx
      exact hmin x ((I.val.1 hx) O hO hRO)
  choose y hymp hy0 hyaK hymin using hy
  have hyR : ∀ j, y j ∈ aK j R := fun j => by
    rw [haK, I.span.2.1]; exact I.span.2.2.1 (Submodule.subset_span (hymp j))

  set rr : ℕ → K := fun l => (if l + 1 = k₀ + 1 then y k₀ else y (l + 1)) / y l with hrr
  have hSfin : (rr '' (Finset.range (k₀ + 1) : Set ℕ)).Finite := (Finset.finite_toSet _).image _
  obtain ⟨_, ⟨ls, hls, rfl⟩, hlmin⟩ := isValuationSubalgebra_exists_min_generator hO hSfin ⟨rr 0, 0, by simp, rfl⟩
  have hls' : ls ≤ k₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hls)
  have hdl : ∀ l ≤ k₀, ∃ d ∈ O, rr l = d * rr ls := fun l hl =>
    hlmin _ (Submodule.subset_span ⟨l, Finset.mem_range.2 (Nat.lt_succ_iff.2 hl), rfl⟩)

  have hdivnn : IsCommonDivisorIn O (bracketSumProdErase aK k₀ R) (rr ls * ∏ j ∈ Finset.range (k₀ + 1), y j) := by
    refine isCommonDivisorIn_bracketSumProdErase (imageInExtension_self_le hRO) aK k₀ y (fun j _ x hx => hyaK j x hx) (fun l hl => ?_)
    obtain ⟨d, hd, hde⟩ := hdl l hl
    refine ⟨d, hd, ?_⟩
    have hrl : rr l * y l = (if l + 1 = k₀ + 1 then y k₀ else y (l + 1)) := by
      rw [hrr]; exact div_mul_cancel₀ _ (hy0 l)
    rw [← hrl, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_iff.2 hl)), hde]; ring
  obtain ⟨cn, hcn, hcne⟩ := isCommonDivisorIn_spanIn (imageInExtension_self_le hR''O) hdivnn n (by rw [hn]; exact Submodule.subset_span rfl)
  change n = cn * _ at hcne

  have hρ : ∀ j ≤ k₀, y j / e j ∈ O := by
    intro j hj
    have h1 : y j ∈ spanIn R'' {e j} := by rw [← (he j hj).2]; exact Submodule.subset_span (hyR j)
    obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 h1
    rw [Subalgebra.smul_def, smul_eq_mul] at hρ
    rw [← hρ, mul_div_cancel_right₀ _ (he j hj).1]; exact hR''O ρ.2
  set d0 := cn * ∏ j ∈ Finset.range (k₀ + 1), (y j / e j) with hd0
  have hd0O : d0 ∈ O := O.mul_mem hcn (O.prod_mem (fun j hj => hρ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
  have hprod_e : (∏ j ∈ Finset.range (k₀ + 1), e j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun j hj => (he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1)
  have ht : G * n / ∏ j ∈ Finset.range (k₀ + 1), e j = d0 * (G * rr ls) := by
    rw [hcne, hd0, Finset.prod_div_distrib]
    field_simp
  rw [ht]

  have hLV : OrderOfDerivationLE μ (fun x => l * D x) ch.m (μ G) := by
    obtain ⟨-, m0, hm0, heq0, hL0⟩ := hV
    obtain ⟨g0, hg0⟩ := heq0 R hR
    have h1 := hL0 μ hμ R hR hcR hRZ OX hOX hd l hl g0 hg0
    obtain ⟨a0, ha0⟩ := exists_int_val_eq_of_ne_zero μ hg0.1
    obtain ⟨b, hbv⟩ := exists_int_val_eq_of_ne_zero μ hGe.1
    rw [ha0] at h1
    rw [hbv]
    refine orderOfDerivationLE_of_mul_eq hm0 h1 ?_
    have e1 : IsDeltaLocalEquation D X W (m0 * ch.m) R (G ^ m0) := isDeltaLocalEquation_pow_index_mul hm hGe
    have e2 : IsDeltaLocalEquation D X W (m0 * ch.m) R (g0 ^ ch.m) := by rw [mul_comm]; exact isDeltaLocalEquation_pow_index_mul hm0 hg0
    obtain ⟨u1, u2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW (Nat.mul_pos hm0 hm) hRW e1 e2
    have v1 := (hcR _ u1).1
    have v2 := (hcR _ u2).1
    have p1 : μ (G ^ m0) = ((m0 * b : ℤ) : WithTop ℤ) := by rw [AddValuation.map_pow, hbv, nsmul_intCast_eq_mul]
    have p2 : μ (g0 ^ ch.m) = ((ch.m * a0 : ℤ) : WithTop ℤ) := by rw [AddValuation.map_pow, ha0, nsmul_intCast_eq_mul]
    rw [div_eq_mul_inv, AddValuation.map_mul, p1, val_inv_eq_neg_intCast μ p2, ← WithTop.coe_add] at v1
    rw [div_eq_mul_inv, AddValuation.map_mul, p2, val_inv_eq_neg_intCast μ p1, ← WithTop.coe_add] at v2
    have w1 : (0 : ℤ) ≤ m0 * b + -(ch.m * a0) := by exact_mod_cast v1
    have w2 : (0 : ℤ) ≤ ch.m * a0 + -(m0 * b) := by exact_mod_cast v2
    linarith
  by_cases hrO : rr ls ∈ O
  · refine orderOfDerivationLE_mono hLV ?_
    exact addValuation_le_of_eq_mul (x := d0 * (G * rr ls)) (hval0 _ (O.mul_mem hd0O hrO)) (by ring)

  have hlsk : ls ≠ k₀ := by
    rintro rfl; apply hrO
    show (if ls + 1 = ls + 1 then y ls else y (ls + 1)) / y ls ∈ O
    rw [if_pos rfl, div_self (hy0 ls)]; exact O.one_mem
  have hrr_ls : rr ls = y (ls + 1) / y ls := by simp only [hrr]; rw [if_neg (by omega)]
  obtain ⟨j', hj', i, hyi⟩ : ∃ j' ≤ ls + 1, ∃ i, y (ls + 1) = scaledIterate D ch.l ch.G ch.m (f i) j' ^ ch.m / ch.G ^ j' := by
    have := hymp (ls + 1); rw [kummerChart_derivativePowSet_eq_iteratePowerSet] at this; exact this
  have hj'eq : j' = ls + 1 := by
    by_contra hne
    have hle : j' ≤ ls := by omega
    have hmem : y (ls + 1) ∈ ch.derivativePowSet f ls := by rw [kummerChart_derivativePowSet_eq_iteratePowerSet]; exact ⟨j', hle, i, hyi⟩
    obtain ⟨c, hc, hce⟩ := hymin ls _ hmem
    apply hrO; rw [hrr_ls, hce, mul_div_cancel_right₀ _ (hy0 ls)]; exact hc
  subst hj'eq
  set h := scaledIterate D ch.l ch.G ch.m (f i) ls with hhdef
  set h' := scaledIterate D ch.l ch.G ch.m (f i) (ls + 1) with hh'def
  have hh0 : h ≠ 0 := by
    intro h0
    apply hy0 (ls + 1)
    rw [hyi]
    have : h' = 0 := by
      show ch.l * D h - (ls : K) * h * (ch.l * D ch.G / ((ch.m : K) * ch.G)) = 0
      rw [h0, map_zero, mul_zero, mul_zero, zero_mul, sub_zero]
    rw [this, zero_pow ch.m_pos.ne', zero_div]
  set F := h ^ ch.m / ch.G ^ ls with hF
  have hF0 : F ≠ 0 := div_ne_zero (pow_ne_zero _ hh0) (pow_ne_zero _ hGch)
  have hFmp : F ∈ ch.derivativePowSet f ls := by rw [kummerChart_derivativePowSet_eq_iteratePowerSet]; exact ⟨ls, le_rfl, i, rfl⟩
  obtain ⟨cF, hcF, hcFe⟩ := hymin ls F hFmp
  have hcF0 : cF ≠ 0 := by rintro rfl; rw [zero_mul] at hcFe; exact hF0 hcFe

  have hGG := (isDeltaLocalEquation_ratio_isUnit hX hW ch.m_pos hRW hGe (ch.isDeltaLocalEquation R hRA)).1

  have ht2 : d0 * (G * rr ls) = (d0 * cF * (G / ch.G)) * (h' / h) ^ ch.m := by
    rw [hrr_ls, hyi]
    have hyls : y ls = F / cF := by rw [hcFe, mul_div_cancel_left₀ _ hcF0]
    rw [hyls, hF, div_pow, pow_succ]
    field_simp
  rw [ht2]

  obtain ⟨R₀, hR₀, hdR₀⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hRW
  have hOXR₀ : R₀ = OX := hX.1.2 R₀ hR₀ OX hOX O hO
    (dominates_trans' (nonnegSubalgebraOfAddValuation_dominates μ hk hcR) hdR₀) (nonnegSubalgebraOfAddValuation_dominates μ hk hd)
  have hgch : IsLocalGeneratorAt k D OX ch.l := hOXR₀ ▸ ch.isGeneratorAt R hRA R₀ hR₀ hdR₀
  obtain ⟨c1, hc1, hc1e⟩ := hgch.2 l hl.1
  obtain ⟨c2, hc2, hc2e⟩ := hl.2 ch.l hgch.1
  have hμc1 : 0 ≤ μ c1 := (hd c1 hc1).1
  have hμc2 : 0 ≤ μ c2 := (hd c2 hc2).1
  have hθeq : μ (l * D F) = μ (ch.l * D F) := by
    apply le_antisymm
    · calc μ (l * D F) ≤ μ c2 + μ (l * D F) := le_add_of_nonneg_left hμc2
        _ = μ (ch.l * D F) := by rw [← AddValuation.map_mul, hc2e, mul_assoc]
    · calc μ (ch.l * D F) ≤ μ c1 + μ (ch.l * D F) := le_add_of_nonneg_left hμc1
        _ = μ (l * D F) := by rw [← AddValuation.map_mul, hc1e, mul_assoc]
  have hdl := logDeriv_scaledIterate_pow_div_pow D ch.l ch.G ch.m ch.m_pos hGch (f i) ls hh0
  have hmk : μ ((ch.m : K)) = 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact hk _ (Nat.cast_ne_zero.2 ch.m_pos.ne')
  have hq0 : h' / h ≠ 0 := by
    intro h0
    apply hy0 (ls + 1); rw [hyi]
    have : h' = 0 := by rwa [div_eq_zero_iff, or_iff_left hh0] at h0
    rw [this, zero_pow ch.m_pos.ne', zero_div]
  obtain ⟨cf, hcf⟩ := exists_int_val_eq_of_ne_zero μ hF0
  obtain ⟨q, hq⟩ := exists_int_val_eq_of_ne_zero μ hq0
  have hθF : μ ((fun x => l * D x) F) = ((cf + q : ℤ) : WithTop ℤ) := by
    show μ (l * D F) = _
    rw [hθeq, hdl, AddValuation.map_mul, AddValuation.map_mul, hmk, zero_add, hcf, hq]; rfl
  have hd1O : d0 * cF * (G / ch.G) ∈ O := O.mul_mem (O.mul_mem hd0O hcF) (hRO hGG)
  have htne : (d0 * cF * (G / ch.G)) * (h' / h) ^ ch.m ≠ 0 := by
    rw [← ht2, ← ht]
    exact div_ne_zero (mul_ne_zero hGe.1 hn0) hprod_e
  obtain ⟨T, hT⟩ := exists_int_val_eq_of_ne_zero μ htne
  have hle : μ ((h' / h) ^ ch.m) ≤ μ ((d0 * cF * (G / ch.G)) * (h' / h) ^ ch.m) :=
    addValuation_le_of_eq_mul (hval0 _ hd1O) rfl
  rw [AddValuation.map_pow, hq, hT, nsmul_intCast_eq_mul, WithTop.coe_le_coe] at hle
  rw [hT]
  exact orderOfDerivationLE_of_int_witness hF0 hcf hθF (by push_cast; nlinarith)

end
end Foliation.Curves.GlobalStep
