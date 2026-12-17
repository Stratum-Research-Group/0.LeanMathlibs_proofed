import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.IntegralOverIdealDvrCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.IntegralOverIdealDvrCriterionDefs
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.DvrDomination
section

open IsLocalRing

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.valuation_lt_one_iff_inv_not_mem {F : Type*} [Field F] (W : ValuationSubring F) {z : F} (hz : z ≠ 0) :
    W.valuation z < 1 ↔ z⁻¹ ∉ W := by
  have hpos : 0 < W.valuation z := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr hz
  rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ hpos, not_le]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_eq_mul_of_isIntegralOverIdeal_span_singleton {B : Type*} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] (s a : B) (hs : s ≠ 0)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsIntegralOverIdeal (Ideal.span {s}) a) : ∃ b, a = s * b := by
  obtain ⟨n, c, hc, he⟩ := h
  have hd : ∀ j < n, ∃ d, c j = d * s ^ (n - j) := fun j hj => by
    have h1 := hc j hj
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
    obtain ⟨d, hd⟩ := h1
    exact ⟨d, hd.symm⟩
  choose! d hd using hd
  have hs' : algebraMap B (FractionRing B) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr hs
  obtain ⟨q, hqdef⟩ : ∃ q, q = algebraMap B (FractionRing B) a / algebraMap B (FractionRing B) s := ⟨_, rfl⟩
  have ha : algebraMap B (FractionRing B) a = q * algebraMap B (FractionRing B) s := by
    rw [hqdef, div_mul_cancel₀ _ hs']
  have hq : q ^ n = ∑ j ∈ Finset.range n, algebraMap B (FractionRing B) (d j) * q ^ j := by
    have h1 := congrArg (algebraMap B (FractionRing B)) he
    simp only [map_pow, map_sum, map_mul, ha] at h1
    have h2 : ∑ j ∈ Finset.range n, algebraMap B (FractionRing B) (c j) * (q * algebraMap B (FractionRing B) s) ^ j
        = (∑ j ∈ Finset.range n, algebraMap B (FractionRing B) (d j) * q ^ j) * algebraMap B (FractionRing B) s ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [hd j hj', map_mul, map_pow, mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hj'.le]
      rw [pow_add]
      ring
    rw [h2, mul_pow] at h1
    exact mul_right_cancel₀ (pow_ne_zero n hs') h1
  have hdeg : (∑ j ∈ Finset.range n, Polynomial.C (d j) * Polynomial.X ^ j).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j hj => ?_
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j (d j)) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  have hint : IsIntegral B q := by
    refine ⟨Polynomial.X ^ n - ∑ j ∈ Finset.range n, Polynomial.C (d j) * Polynomial.X ^ j,
      Polynomial.monic_X_pow_sub hdeg, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hq, sub_self]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨b, IsFractionRing.injective B (FractionRing B) ?_⟩
  rw [ha, ← hb, map_mul, mul_comm]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.comapEquiv {F L : Type*} [Field F] [Field L] (φ : F ≃+* L) (V : ValuationSubring L) :
    V.comap φ.toRingHom ≃+* V where
  toFun x := ⟨φ x, x.2⟩
  invFun y := ⟨φ.symm y, by rw [ValuationSubring.mem_comap]; simp [y.2]⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply _)
  right_inv y := Subtype.ext (φ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul φ _ _)
  map_add' x y := Subtype.ext (map_add φ _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.isDiscreteValuationRing_comap {F L : Type*} [Field F] [Field L] (φ : F ≃+* L) (V : ValuationSubring L)
    [IsDiscreteValuationRing V] : IsDiscreteValuationRing (V.comap φ.toRingHom) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.comapEquiv φ V).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_mul_eq_of_forall_dvr_dominating_of_isLocalization {O₀ LB : Type u} [CommRing O₀] [IsDomain O₀] (P : Ideal O₀) [P.IsPrime]
    [CommRing LB] [IsDomain LB] [Algebra O₀ LB] [IsLocalization.AtPrime LB P] [IsNoetherianRing LB]
    [IsIntegrallyClosed LB] [Algebra LB (FractionRing O₀)] [IsScalarTower O₀ LB (FractionRing O₀)]
    [IsFractionRing LB (FractionRing O₀)]
    (f : FractionRing O₀)
    (hf : ∀ W : ValuationSubring (FractionRing O₀), IsDiscreteValuationRing W →
      (∀ x y : O₀, y ∉ P → algebraMap O₀ (FractionRing O₀) x / algebraMap O₀ (FractionRing O₀) y ∈ W) →
      (∀ x ∈ P, W.valuation (algebraMap O₀ (FractionRing O₀) x) < 1) → f ∈ W) :
    ∃ x y : O₀, y ∉ P ∧ f * algebraMap O₀ (FractionRing O₀) y = algebraMap O₀ (FractionRing O₀) x := by
  have : IsLocalRing LB := IsLocalization.AtPrime.isLocalRing LB P
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := O₀) f
  have hsF : algebraMap O₀ (FractionRing O₀) s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hsc : ∀ z : O₀, algebraMap O₀ (FractionRing O₀) z =
      algebraMap LB (FractionRing O₀) (algebraMap O₀ LB z) :=
    fun z => IsScalarTower.algebraMap_apply O₀ LB (FractionRing O₀) z
  have hsB : algebraMap O₀ LB s ≠ 0 := fun h => hsF (by rw [hsc, h, map_zero])
  by_cases hBF : IsField LB
  · have hm : maximalIdeal LB = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hBF
    have hP : s ∉ P := by
      intro hsP
      have h1 : algebraMap O₀ LB s ∈ maximalIdeal LB :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff LB P s).mpr hsP
      rw [hm, Ideal.mem_bot] at h1
      exact hsB h1
    exact ⟨a, s, hP, div_mul_cancel₀ _ hsF⟩
  · let E := FractionRing.algEquiv LB (FractionRing O₀)
    let φ : FractionRing O₀ ≃+* FractionRing LB := E.symm.toRingEquiv
    have hφ : ∀ z : O₀, φ (algebraMap O₀ (FractionRing O₀) z) = algebraMap LB
        (FractionRing LB) (algebraMap O₀ LB z) := fun z => by
      rw [hsc]; exact E.symm.commutes _
    have hyp : ∀ V : ValuationSubring (FractionRing LB), IsDiscreteValuationRing V →
        (∀ r : LB, algebraMap LB (FractionRing LB) r ∈ V) →
        (∀ a ∈ IsLocalRing.maximalIdeal LB, V.valuation (algebraMap LB (FractionRing LB) a) < 1) →
        ∃ c ∈ Ideal.span {algebraMap O₀ LB s}, V.valuation (algebraMap LB (FractionRing LB) (algebraMap O₀ LB a)) ≤
          V.valuation (algebraMap LB (FractionRing LB) c) := by
      intro V hV hBV hm
      have hWd : IsDiscreteValuationRing (V.comap φ.toRingHom) := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.isDiscreteValuationRing_comap φ V
      have hfW := hf (V.comap φ.toRingHom) hWd (fun x y hy => by
          rw [ValuationSubring.mem_comap]
          have hne : algebraMap LB (FractionRing LB) (algebraMap O₀ LB y) ≠ 0 :=
            ((IsLocalization.map_units LB (⟨y, hy⟩ : P.primeCompl)).map _).ne_zero
          have e : algebraMap LB (FractionRing LB)
              (IsLocalization.mk' LB x (⟨y, hy⟩ : P.primeCompl)) =
              φ (algebraMap O₀ (FractionRing O₀) x / algebraMap O₀ (FractionRing O₀) y) := by
            rw [map_div₀, hφ, hφ, eq_div_iff hne, ← map_mul, IsLocalization.mk'_spec]
          rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← e]
          exact hBV _) (fun x hx => by
          by_cases hx0 : algebraMap O₀ (FractionRing O₀) x = 0
          · rw [hx0, map_zero]; exact zero_lt_one
          rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.valuation_lt_one_iff_inv_not_mem _ hx0, ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, map_inv₀, hφ]
          have hx1 : algebraMap O₀ LB x ∈ maximalIdeal LB :=
            (IsLocalization.AtPrime.to_map_mem_maximal_iff LB P x).mpr hx
          have hx2 : algebraMap LB (FractionRing LB) (algebraMap O₀ LB x) ≠ 0 := by
            rw [← hφ]; exact (map_ne_zero_iff _ φ.injective).mpr hx0
          exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.valuation_lt_one_iff_inv_not_mem V hx2).mp (hm _ hx1))
      rw [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_div₀,
        hφ, hφ] at hfW
      refine ⟨algebraMap O₀ LB s, Ideal.mem_span_singleton_self _, ?_⟩
      have hv := (V.valuation_le_one_iff _).mpr hfW
      have hs2 : algebraMap LB (FractionRing LB) (algebraMap O₀ LB s) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hsB
      calc V.valuation (algebraMap _ (FractionRing LB) (algebraMap O₀ _ a))
          = V.valuation (algebraMap _ (FractionRing LB) (algebraMap O₀ _ a) /
              algebraMap _ (FractionRing LB) (algebraMap O₀ _ s)) *
            V.valuation (algebraMap _ (FractionRing LB) (algebraMap O₀ _ s)) := by
            rw [← map_mul, div_mul_cancel₀ _ hs2]
        _ ≤ 1 * V.valuation (algebraMap _ (FractionRing LB) (algebraMap O₀ _ s)) :=
            mul_le_mul_left hv _
        _ = _ := one_mul _
    have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsIntegralOverIdeal (Ideal.span {algebraMap O₀ LB s}) (algebraMap O₀ LB a) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.closedPointDvrCriterionIntegralOverIdeal LB hBF _ _ hyp
    obtain ⟨b, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_eq_mul_of_isIntegralOverIdeal_span_singleton _ _ hsB key
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.mk'_surjective P.primeCompl b
    refine ⟨x, y, y.2, ?_⟩
    have h1 : algebraMap LB (FractionRing O₀) b * algebraMap O₀ (FractionRing O₀) y =
        algebraMap O₀ (FractionRing O₀) x := by
      rw [hsc, hsc, ← map_mul, ← hxy, IsLocalization.mk'_spec]
    have h2 : algebraMap O₀ (FractionRing O₀) a =
        algebraMap O₀ (FractionRing O₀) s * algebraMap LB (FractionRing O₀) b := by
      rw [hsc, hsc, hb, map_mul]
    rw [h2, mul_div_cancel_left₀ _ hsF, h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_mul_eq_of_forall_dvr_dominating_localizationAtPrime {O₀ : Type u} [CommRing O₀] [IsDomain O₀] (P : Ideal O₀) [P.IsPrime]
    [IsNoetherianRing (Localization.AtPrime P)] [IsIntegrallyClosed (Localization.AtPrime P)]
    (f : FractionRing O₀)
    (hf : ∀ W : ValuationSubring (FractionRing O₀), IsDiscreteValuationRing W →
      (∀ x y : O₀, y ∉ P → algebraMap O₀ (FractionRing O₀) x / algebraMap O₀ (FractionRing O₀) y ∈ W) →
      (∀ x ∈ P, W.valuation (algebraMap O₀ (FractionRing O₀) x) < 1) → f ∈ W) :
    ∃ x y : O₀, y ∉ P ∧ f * algebraMap O₀ (FractionRing O₀) y = algebraMap O₀ (FractionRing O₀) x :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_mul_eq_of_forall_dvr_dominating_of_isLocalization (LB := Localization.AtPrime P) P f hf

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.DvrDomination
