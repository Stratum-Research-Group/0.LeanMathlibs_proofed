import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalStableIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.HorizontalStableIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.UnitMonomialExpansionExistence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.LogHasseCombinations
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.InverseYRescaling
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.MaximalIdealMonomialSpan
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ApproxConstantLifts
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorMapUniqueness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LogChartTaylorExpansion
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.MonoidTermAlgebraNormal
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DimensionFormulaFiniteType
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartsNearGoodPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleOfUnramified
open scoped BigOperators NNReal
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

def VerticalMaximalIdealEqSpanMonomials : Prop :=
  ∀ (k K : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk) [IsLocalRing Q.R],
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk → IsDiscreteBase vk → Q.L.m ≠ 0 → maximalIdeal Q.R = Ideal.span {x | ∃ p, Q.IsExponent p ∧ p ≠ 0 ∧ x = Q.monomial p}

private theorem exists_eq_uniformizer_zpow_mul {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) (x : k) (h0 : x ≠ 0) :
    ∃ (n : ℤ) (w : k), vk w = 1 ∧ x = Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * w := by
  by_cases h1 : vk x ≤ 1
  · obtain ⟨n, w, hw, h⟩ := hD.eq_uniformizer_pow_mul x h0 h1
    exact ⟨n, w, hw, by rw [zpow_natCast]; exact h⟩
  · have hi1 : vk x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h1))
    obtain ⟨n, w, hw, h⟩ := hD.eq_uniformizer_pow_mul x⁻¹ (inv_ne_zero h0) hi1
    refine ⟨-(n : ℤ), w⁻¹, by rw [map_inv₀, hw, inv_one], ?_⟩
    rw [zpow_neg, zpow_natCast, ← mul_inv, ← h, inv_inv]

namespace LogCoordTaylorData
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk)

private theorem uniformizer_ne_zero : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)

private theorem fieldMonomial_add (p q : ℤ × (Q.TaylorIndex → ℤ)) : Q.fieldMonomial (p + q) = Q.fieldMonomial p * Q.fieldMonomial q := by
  simp only [fieldMonomial, laurentMonomial, Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul,
    zpow_add₀ (uniformizer_ne_zero (vk := vk)), map_mul]
  ring

private theorem fieldMonomial_eq_monomialTerm_mul_prod (p : ℤ × (Q.TaylorIndex → ℤ)) : Q.fieldMonomial p =
    monomialTerm Q.L.e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ p.1, fun i => p.2 (Sum.inl i)) *
      ∏ j, ((Units.mk0 (Q.L.y j) (Q.hy j) ^ p.2 (Sum.inr (Sum.inl j)) : Kˣ) : K) := by
  rw [fieldMonomial, laurentMonomial, Fintype.prod_sum_type, Fintype.prod_sum_type, monomialTerm]
  simp only [coordUnit, Sum.elim_inl, Sum.elim_inr, one_zpow, Finset.prod_const_one, mul_one, Units.val_mul,
    Units.coe_prod, mul_assoc]

private theorem prod_freeParameters_zpow_mem_subalgebra {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) :
    ∏ j, ((Units.mk0 (Q.L.y j) (Q.hy j) ^ p.2 (Sum.inr (Sum.inl j)) : Kˣ) : K) ∈ Q.R := by
  refine prod_mem fun j _ => ?_
  rw [← Int.toNat_of_nonneg (hp.2.1 j), zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
  exact pow_mem (Q.freeParameters_mem j) _

private theorem fieldMonomial_mem_subalgebra {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) : Q.fieldMonomial p ∈ Q.R := by
  rw [fieldMonomial_eq_monomialTerm_mul_prod]
  exact Q.R.mul_mem (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem Q.L hp.1) (Q.prod_freeParameters_zpow_mem_subalgebra hp)

private theorem coe_monomial_eq_fieldMonomial_of_isExponent {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) : ((Q.monomial p : Q.R) : K) = Q.fieldMonomial p := by
  have h : Q.IsExponent p ∧ Q.fieldMonomial p ∈ Q.R := ⟨hp, Q.fieldMonomial_mem_subalgebra hp⟩
  simp only [monomial, dif_pos h]

private def monomialExponent (n : ℤ) (a : Fin Q.L.r → ℤ) : ℤ × (Q.TaylorIndex → ℤ) := (n, Sum.elim a (fun _ => 0))

private def freeParameterExponent (j : Fin Q.L.c) : ℤ × (Q.TaylorIndex → ℤ) := (0, Pi.single (Sum.inr (Sum.inl j)) 1)

private theorem isExponent_embedExponent {n : ℤ} {a : Fin Q.L.r → ℤ} (h : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, a) ∈ Q.L.monoid) : Q.IsExponent (Q.monomialExponent n a) :=
  ⟨by simpa [monomialExponent] using h, fun _ => by simp [monomialExponent], fun _ => by simp [monomialExponent]⟩

private theorem fieldMonomial_embedExponent (n : ℤ) (a : Fin Q.L.r → ℤ) : Q.fieldMonomial (Q.monomialExponent n a) = monomialTerm Q.L.e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, a) := by
  rw [fieldMonomial_eq_monomialTerm_mul_prod]; simp [monomialExponent]

private theorem one_zero_mem_monoid : ((1 : k), (0 : Fin Q.L.r → ℤ)) ∈ Q.L.monoid := by
  intro s; simp

private theorem isExponent_yExponent (j : Fin Q.L.c) : Q.IsExponent (Q.freeParameterExponent j) := by
  refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
  · have : (fun i => (Q.freeParameterExponent j).2 (Sum.inl i)) = (0 : Fin Q.L.r → ℤ) := by funext i; simp [freeParameterExponent]
    rw [this]; simpa [freeParameterExponent] using Q.one_zero_mem_monoid
  · by_cases h : j' = j
    · subst h; simp [freeParameterExponent]
    · simp [freeParameterExponent, h]
  · simp [freeParameterExponent]

private theorem yExponent_ne_zero (j : Fin Q.L.c) : Q.freeParameterExponent j ≠ 0 := by
  intro h
  have := congrFun (congrArg Prod.snd h) (Sum.inr (Sum.inl j))
  simp [freeParameterExponent] at this

private theorem fieldMonomial_yExponent (j : Fin Q.L.c) : Q.fieldMonomial (Q.freeParameterExponent j) = Q.L.y j := by
  rw [fieldMonomial, laurentMonomial, Finset.prod_eq_single (Sum.inr (Sum.inl j))]
  · simp [coordUnit, freeParameterExponent]
  · intro b _ hb; simp only [freeParameterExponent]; rw [Pi.single_eq_of_ne hb, zpow_zero]
  · simp

private theorem mem_maximalIdeal_iff_mem_nonunitsIn [IsLocalRing Q.R] (x : Q.R) : x ∈ maximalIdeal Q.R ↔ (x : K) ∈ nonunitsIn Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, nonunitsIn, Set.mem_ofPred_eq, Q.isU_iff]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

private theorem monomialTerm_mem_nonunitsIn (hm : Q.L.m ≠ 0) {n : ℤ} {a : Fin Q.L.r → ℤ} (h : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, a) ∈ Q.L.monoid)
    (h0 : ¬ (n = 0 ∧ a = 0)) : monomialTerm Q.L.e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, a) ∈ nonunitsIn Q.R := by
  have hne : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n ≠ 0 := zpow_ne_zero _ uniformizer_ne_zero
  refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem_nonunitsIn_of_inv_not_mem_monoid Q.L h hne fun hu => h0 ?_
  have ha : a = 0 := Q.L.sharp _ h hne hu
  refine ⟨?_, ha⟩
  subst ha
  have h1 := h ⟨0, Nat.pos_of_ne_zero hm⟩
  have h2 := hu ⟨0, Nat.pos_of_ne_zero hm⟩
  simp only [Pi.zero_apply, neg_zero, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀, map_zpow₀] at h1 h2
  have hp0 : 0 < vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 uniformizer_ne_zero
  have hlt : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)
  rw [← zpow_neg] at h2
  rw [zpow_le_one_iff_right_of_lt_one₀ hp0 hlt] at h1 h2
  omega

private theorem maximalIdeal_eq_span_monomial [IsLocalRing Q.R] (hD : IsDiscreteBase vk) (hm : Q.L.m ≠ 0) :
    maximalIdeal Q.R = Ideal.span {x | ∃ p, Q.IsExponent p ∧ p ≠ 0 ∧ x = Q.monomial p} := by
  apply le_antisymm
  · intro x hx
    rw [mem_maximalIdeal_iff_mem_nonunitsIn, Q.L.maxl] at hx
    have key : ∀ z ∈ Submodule.span Q.R ({f | ∃ q ∈ polytopeMonoid vk Q.L.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk Q.L.t ∧ f = monomialTerm Q.L.e q} ∪
        Set.range Q.L.y), ∃ w ∈ Ideal.span {x | ∃ p, Q.IsExponent p ∧ p ≠ 0 ∧ x = Q.monomial p}, (w : K) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨⟨c, a⟩, hq, hc0, hu, rfl⟩ | ⟨j, rfl⟩
        · simp only at hc0 hu
          obtain ⟨n, w, hw, rfl⟩ := exists_eq_uniformizer_zpow_mul hD c hc0
          have hv : Q.IsExponent (Q.monomialExponent n a) := Q.isExponent_embedExponent (by
            intro s
            have := hq s
            simp only at this ⊢
            rw [map_mul, map_mul, hw, mul_one, ← map_mul] at this
            exact this)
          have hne : Q.monomialExponent n a ≠ 0 := by
            intro h
            have hn : n = 0 := congrArg Prod.fst h
            have ha : a = 0 := by
              funext i; have := congrFun (congrArg Prod.snd h) (Sum.inl i); simpa [monomialExponent] using this
            subst hn; subst ha
            apply hu
            intro s
            simp [hw]
          refine ⟨⟨algebraMap k K w, Q.R.algebraMap_mem (⟨w, hw.le⟩ : vk.integer)⟩ * Q.monomial (Q.monomialExponent n a),
            Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hv, hne, rfl⟩), ?_⟩
          rw [MulMemClass.coe_mul, coe_monomial_eq_fieldMonomial_of_isExponent _ hv, fieldMonomial_embedExponent]
          simp only [monomialTerm, map_mul]
          ring
        · exact ⟨Q.monomial (Q.freeParameterExponent j), Ideal.subset_span ⟨_, Q.isExponent_yExponent j, Q.yExponent_ne_zero j, rfl⟩, by
            rw [coe_monomial_eq_fieldMonomial_of_isExponent _ (Q.isExponent_yExponent j), fieldMonomial_yExponent]⟩
      | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨r * a, Ideal.mul_mem_left _ _ ha, rfl⟩
    obtain ⟨w, hw, hwx⟩ := key _ hx
    rwa [show x = w from Subtype.ext hwx.symm]
  · rw [Ideal.span_le]
    rintro x ⟨p, hp, hp0, rfl⟩
    refine (mem_maximalIdeal_iff_mem_nonunitsIn Q _).2 ?_
    rw [coe_monomial_eq_fieldMonomial_of_isExponent _ hp]
    by_cases hb : p.1 = 0 ∧ (fun i => p.2 (Sum.inl i)) = 0
    · have : ∃ j, p.2 (Sum.inr (Sum.inl j)) ≠ 0 := by
        by_contra h
        push Not at h
        apply hp0
        refine Prod.ext hb.1 ?_
        funext i
        rcases i with a | j | j
        · exact congrFun hb.2 a
        · exact h j
        · exact hp.2.2 j
      obtain ⟨j, hj⟩ := this
      have hv : Q.IsExponent (p - Q.freeParameterExponent j) := by
        refine ⟨?_, fun j' => ?_, fun j' => ?_⟩
        · have h1 : (fun i => (p - Q.freeParameterExponent j).2 (Sum.inl i)) = fun i => p.2 (Sum.inl i) := by funext i; simp [freeParameterExponent]
          have h2 : (p - Q.freeParameterExponent j).1 = p.1 := by simp [freeParameterExponent]
          rw [h1, h2]; exact hp.1
        · have h1 := hp.2.1 j'
          by_cases hjj : j' = j
          · subst hjj; simp [freeParameterExponent]; omega
          · simp [freeParameterExponent, hjj, h1]
        · simp [freeParameterExponent, hp.2.2 j']
      have he : p = (p - Q.freeParameterExponent j) + Q.freeParameterExponent j := by abel
      rw [he, fieldMonomial_add, fieldMonomial_yExponent]
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.mul_mem_nonunitsIn Q.L (Q.fieldMonomial_mem_subalgebra hv) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.freeParameters_mem_nonunitsIn Q.L j)
    · rw [fieldMonomial_eq_monomialTerm_mul_prod, mul_comm]
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.mul_mem_nonunitsIn Q.L (Q.prod_freeParameters_zpow_mem_subalgebra hp) (Q.monomialTerm_mem_nonunitsIn hm hp.1 hb)

end LogCoordTaylorData

theorem verticalMaximalIdealEqSpanMonomials : VerticalMaximalIdealEqSpanMonomials.{u} := by
  intro k K _ vk _ _ _ Q _ _ hD hm
  exact Q.maximalIdeal_eq_span_monomial hD hm

section
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
theorem logCoordIsSeparatingTranscendenceBasis_of_logChart (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk) :
    LogCoordIsSeparatingTranscendenceBasis vk := by
  intro K _ _ π R hR C
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  have hϖA : algebraMap k K ϖ ∈ A := A.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  let π' : IdealSheaf vk K := fun R' => span R' {algebraMap k K ϖ}
  let C' : LogCoordinates R (π' R) := { C with bdry := ⟨ϖ, hϖ0, hϖ1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SeparatingBases.radical_span_singleton R _⟩ }
  obtain ⟨s, -, -, a₁, hL⟩ :=
    hG K π' A R hA hRA ⟨_, Set.finite_singleton _, ⟨Set.singleton_subset_iff.mpr hϖA, fun _ _ => rfl⟩⟩ C'
  obtain ⟨hA2, -, ⟨hPA, hE⟩, -⟩ := hL
  have hsep := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SeparatingBases.isSeparable_of_isEtaleInclusion hB hA2 hPA hE _ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SeparatingBases.monoidTermAlgebra_subset_adjoin C.e C.monoid C.y C.W)
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SeparatingBases.algebraicIndependent_of_isSeparable_of_trdeg_eq _ hsep ?_, hsep⟩
  rw [C.dim, Fintype.card_sum, Fintype.card_sum]
  simp [add_assoc]
end

noncomputable def LogCoordTaylorData.verticalMonomialSystem {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (Q : LogCoordTaylorData k K vk) [IsLocalRing Q.R] (hM : MonomialsInSubalgebra.{u}) (hDl : LogHasseMonomialFormula.{u}) (hSp : VerticalMaximalIdealEqSpanMonomials.{u}) (hG : ExponentMonoidFG.{u})
    (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hD : IsDiscreteBase vk) (hm : Q.L.m ≠ 0) : MonomialHasseSystem Q.R Q.TaylorIndex where
  D := Q.hasse
  D_zero := Q.hasse_zero
  leib := Q.hasse_mul
  isY := Q.isYDirection
  isW := Q.isWDirection
  Valid := Q.IsExponent
  mon := Q.monomial
  valid_add p q hp hq := (hM k K vk Q).2.2.2.1 p q hp hq
  mon_add p q hp hq := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, Q.coe_monomial hM ((hM k K vk Q).2.2.2.1 p q hp hq), Q.coe_monomial hM hp, Q.coe_monomial hM hq]
    exact (hM k K vk Q).2.1 p q
  valid_zero := (hM k K vk Q).2.2.2.2.1
  mon_zero := by
    apply Subtype.ext
    rw [Q.coe_monomial hM (hM k K vk Q).2.2.2.2.1, (hM k K vk Q).2.2.1]
    rfl
  valid_single i hi := (hM k K vk Q).2.2.2.2.2.1 i hi
  valid_w := (hM k K vk Q).2.2.2.2.2.2 hm
  delta p N hp := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, Q.coe_monomial hM (Q.isExponent_yExponentPair N), Q.coe_monomial hM hp]
    rw [LogCoordTaylorData.hasse_coe, Q.coe_monomial hM hp]
    exact (hDl k K vk Q).1 p hp N
  coeff_eq_zero_of_exists_isW p N hp hN := (hDl k K vk Q).2.1 p hp N hN
  ylead := Q.yPart
  ylead_spec p hp := by
    obtain ⟨hB1, hv, hy, hsum⟩ := (hDl k K vk Q).2.2 p hp
    refine ⟨hv, hy, ?_, hsum⟩
    have hd := (hDl k K vk Q).1 p hp (Q.yPart p)
    rw [hB1, OneMemClass.coe_one, one_mul] at hd
    apply Subtype.ext
    rw [Q.coe_monomial hM hv]
    apply mul_left_cancel₀ (Q.fieldMonomial_ne_zero (yExponentPair Q.isYDirection (Q.yPart p)))
    rw [show ((Q.hasse (Q.yPart p) (Q.monomial p) : Q.R) : K) = coeff (Q.yPart p) (Q.τ (Q.fieldMonomial p)) by
      rw [hasse_coe, Q.coe_monomial hM hp], hd]
    conv_lhs => rw [hsum]
    exact (hM k K vk Q).2.1 _ _
  m_span := hSp k K vk Q hB hD hm
  gens := hG k K vk Q hD hm

theorem stableIdealIsMonomialVertical_of_isDiscreteBase (hM : MonomialsInSubalgebra.{u}) (hDl : LogHasseMonomialFormula.{u}) (hSp : VerticalMaximalIdealEqSpanMonomials.{u}) (hG : ExponentMonoidFG.{u}) (hAx : ExistsApproxConstantLift.{u})
    (hStableIdealSpannedByMonomials : StableIdealSpannedByMonomials.{u}) {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (hD : IsDiscreteBase vk) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : StableIdealIsMonomialVertical vk := by
  intro K _ _ R πR hR C hm τ I ⟨h0, hTay, hIdealSubset, hspan, hIst⟩
  have hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.logChartNearGoodPoint_of_chartEtaleOverLogCoordinates k hB (Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.dimensionFormulaFiniteType (vk := vk) k)
    (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.chartEtaleOverLogCoordinates_of_isIntegrallyClosed k hB (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.etaleOfFormallyUnramifiedInjective vk) (Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.monoidTermAlgebra_isIntegrallyClosed k) Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated)
    Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
  have hLogChartTaylorUnique : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartTaylorExistsUnique vk := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.logChartTaylorExistsUnique_of_specLocalization k hB
  obtain ⟨hex, huniq⟩ := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.taylorMapExistsUnique_of_logChartTaylor k hB hGC hLogChartTaylorUnique K (fun _ => πR) R hR C
  obtain ⟨τ1, h01, hT1, hkeep⟩ := hex 1
  have hτ : τ = τ1 := huniq τ τ1 h0 h01 (fun i => by rw [hTay.1, hT1.1]) (fun i => by rw [hTay.2.1, hT1.2.1])
    (fun i => by rw [hTay.2.2, hT1.2.2])
  have hK : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by rw [hτ]; exact hkeep R.one_mem
  have hy : ∀ j, C.y j ≠ 0 := fun j => by
    have := (logCoordIsSeparatingTranscendenceBasis_of_logChart k hB hGC K (fun _ => πR) R hR C).1.ne_zero (Sum.inr (Sum.inl j))
    simpa using this
  let Q : LogCoordTaylorData k K vk := ⟨R, πR, C, τ, h0, hTay, hK, hy, fun x => hB.isU_iff x⟩
  have hpt := hB.pt hR
  haveI hloc : IsLocalRing R := hB.loc_iff.1 hpt.1
  haveI hnoe : IsNoetherianRing R := hD.isNoetherianRing_of_isPoint R hR
  haveI : IsLocalRing Q.R := hloc
  haveI : IsNoetherianRing Q.R := hnoe
  let S := Q.verticalMonomialSystem hM hDl hSp hG hB hD hm
  have hA : S.HasApproxConstantLifts := hAx k K vk Q (fun n N x hx => S.hasse_mem_maximalIdeal_pow_sub_yDegree n N x hx)
  let J : Ideal R := (Submodule.span R I).comap (Algebra.linearMap R K)
  have hJ : ∀ x : R, x ∈ J ↔ (x : K) ∈ I := by
    intro x
    show (x : K) ∈ (Submodule.span R I : Set K) ↔ _
    rw [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan]
  have hstab : ∀ N, ∀ f ∈ J, S.D N f ∈ J := by
    intro N f hf
    rw [hJ] at hf ⊢
    exact hIst f hf N
  have hStableSpan := hStableIdealSpannedByMonomials R Q.TaylorIndex S hA J hstab
  apply Set.Subset.antisymm
  · intro f hf
    have hfJ : (⟨f, hIdealSubset hf⟩ : R) ∈ J := (hJ _).2 hf
    rw [hStableSpan] at hfJ
    have key : ∀ x ∈ Ideal.span {x | ∃ p, S.Valid p ∧ (∀ i, S.isY i = true → p.2 i = 0) ∧ S.mon p ∈ J ∧ x = S.mon p},
        (x : K) ∈ Submodule.span R (I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = monomialTerm C.e q}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, hpy, hpJ, rfl⟩ := hx
        refine Submodule.subset_span ⟨(hJ _).1 hpJ, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ p.1, fun i => p.2 (Sum.inl i)), hp.1,
          zpow_ne_zero _ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)), ?_⟩
        show ((Q.monomial p : R) : K) = _
        rw [Q.coe_monomial hM hp, Q.fieldMonomial_eq_monomialTerm_of_y_eq_zero hp hpy]
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
    exact key _ hfJ
  · intro f hf
    have : f ∈ (Submodule.span R I : Set K) :=
      Submodule.span_mono Set.inter_subset_left hf
    rwa [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan] at this

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
