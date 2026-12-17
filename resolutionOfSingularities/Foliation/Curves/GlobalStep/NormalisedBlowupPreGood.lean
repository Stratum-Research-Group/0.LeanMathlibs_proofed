import Foliation.Curves.GlobalStep.DeltaPullbackToBlowup

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isNormalizedValuationOf_unique {E : Set K} {ν ν' : AddValuation K (WithTop ℤ)} (h : IsNormalizedValuationOf ν E)
    (h' : IsNormalizedValuationOf ν' E) (x : K) : ν x = ν' x := by
  have memE : ∀ z, z ∈ E ↔ 0 ≤ ν z := fun z => by rw [← h.1]; rfl
  have memE' : ∀ z, z ∈ E ↔ 0 ≤ ν' z := fun z => by rw [← h'.1]; rfl
  have zero : ∀ z : K, z ≠ 0 → ν z = 0 → ν' z = 0 := by
    intro z hz hv
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν' hz
    have h1 := (memE' z).1 ((memE z).2 (by rw [hv]))
    have h2 := (memE' z⁻¹).1 ((memE z⁻¹).2 (by rw [AddValuation.map_inv, hv, neg_zero]))
    rw [hb] at h1; rw [val_inv_eq_neg_intCast ν' hb] at h2
    have : (0:ℤ) ≤ b := by exact_mod_cast h1
    have : (0:ℤ) ≤ -b := by exact_mod_cast h2
    rw [hb]; congr 1; omega
  obtain ⟨π, hπ⟩ := h.2 1
  have hπ0 : π ≠ 0 := by rintro rfl; rw [AddValuation.map_zero] at hπ; exact WithTop.top_ne_coe hπ
  obtain ⟨p, hp⟩ := exists_int_val_eq_of_ne_zero ν' hπ0
  have hp0 : (0:ℤ) ≤ p := by
    have := (memE' π).1 ((memE π).2 (by rw [hπ]; norm_num)); rw [hp] at this; exact_mod_cast this
  have key : ∀ z : K, z ≠ 0 → ∀ a : ℤ, ν z = a → ν' z = ((a * p : ℤ) : WithTop ℤ) := by
    intro z hz a ha
    rcases le_or_gt 0 a with ha0 | ha0
    · set n := a.toNat with hn
      have hna : (n : ℤ) = a := Int.toNat_of_nonneg ha0
      have hw0 : z / π ^ n ≠ 0 := div_ne_zero hz (pow_ne_zero _ hπ0)
      have hπn : ν (π ^ n) = ((n : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_pow, hπ, nsmul_intCast_eq_mul, mul_one]
      have hπn' : ν' (π ^ n) = (((n : ℤ) * p : ℤ) : WithTop ℤ) := by rw [AddValuation.map_pow, hp, nsmul_intCast_eq_mul]
      have hv : ν (z / π ^ n) = 0 := by
        rw [div_eq_mul_inv, AddValuation.map_mul, ha, val_inv_eq_neg_intCast ν hπn, ← WithTop.coe_add, hna]; simp
      have hv' := zero _ hw0 hv
      have : z = (z / π ^ n) * π ^ n := by field_simp
      rw [this, AddValuation.map_mul, hv', hπn', zero_add, hna]
    · set n := (-a).toNat with hn
      have hna : (n : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have hw0 : z * π ^ n ≠ 0 := mul_ne_zero hz (pow_ne_zero _ hπ0)
      have hπn : ν (π ^ n) = ((n : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_pow, hπ, nsmul_intCast_eq_mul, mul_one]
      have hπn' : ν' (π ^ n) = (((n : ℤ) * p : ℤ) : WithTop ℤ) := by rw [AddValuation.map_pow, hp, nsmul_intCast_eq_mul]
      have hv : ν (z * π ^ n) = 0 := by
        rw [AddValuation.map_mul, ha, hπn, ← WithTop.coe_add, hna]; simp
      have hv' := zero _ hw0 hv
      obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν' hz
      rw [AddValuation.map_mul, hb, hπn', ← WithTop.coe_add] at hv'
      have hb' : b + (n : ℤ) * p = 0 := by exact_mod_cast hv'
      rw [hb]; congr 1; rw [hna] at hb'; linarith
  obtain ⟨y, hy⟩ := h'.2 1
  have hy0 : y ≠ 0 := by rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
  obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hy0
  have h1 := key y hy0 b hb
  rw [hy] at h1
  have hbp : b * p = 1 := by exact_mod_cast h1.symm
  have hp1 : p = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hbp with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  by_cases hx : x = 0
  · rw [hx, AddValuation.map_zero, AddValuation.map_zero]
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx
  rw [key x hx a ha, ha, hp1, mul_one]

theorem valuationDominates_of_dominates_down {μ : AddValuation K (WithTop ℤ)} {R R1 : Subalgebra k K} (h : ValuationDominates μ (R : Set K))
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

end

theorem blowupOfInvariantIdealPreGood_of_rootScaledDerivationPreservesKummerNormalisation_of_preGoodOfOrderBoundsOnDivisor (hCE : ChartIdealCentreExtends.{u}) (hL1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hLU : LocalEquationsDifferByUnit.{u}) (hL2 : PreGoodOfOrderBoundsOnDivisor.{u}) :
    BlowupOfInvariantIdealPreGood.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV c hc hinv
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨?_, fun m hm R'' hR'' R hR hdom G hG => isDeltaLocalEquation_pullback_nbl hCE hL1 hLU hX hW hV hc hinv hm hR'' hR hdom hG⟩
  obtain ⟨hcI, hceq, -, hW''m, hpre, hopen⟩ := closureIdealBlowupIsModel k K D X W V hX hW hV.1 c hc
  have hXv := hX.1
  have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hXv hW
  have hW''v : IsNormalVariety (normalizedBlowup W (extendByClosure V c)) := isVariety_of_isPrincipalizingBlowupModel hXv hW''m
  obtain ⟨hVopen, m0, hm0, hEq0, hLV⟩ := hV
  have hV : IsPreGood D X W V := ⟨hVopen, m0, hm0, hEq0, hLV⟩
  classical

  let t : Subalgebra k K → K := fun R'' =>
    Classical.epsilon (fun G => ∃ R ∈ V, Dominates R'' R ∧ IsDeltaLocalEquation D X W m0 R G)
  have ht : ∀ R'' ∈ normalizedBlowup V c, ∃ R ∈ V, Dominates R'' R ∧ IsDeltaLocalEquation D X W m0 R (t R'') := by
    intro R'' hR''
    rw [hpre] at hR''
    obtain ⟨-, R0, hR0, hd⟩ := hR''
    obtain ⟨G, hG⟩ := hEq0 R0 hR0
    exact Classical.epsilon_spec (p := fun G => ∃ R ∈ V, Dominates R'' R ∧ IsDeltaLocalEquation D X W m0 R G) ⟨G, R0, hR0, hd, hG⟩
  have htE : ∀ R'' ∈ normalizedBlowup V c, IsDeltaLocalEquation D X (normalizedBlowup W (extendByClosure V c)) m0 R'' (t R'') := by
    intro R'' hR''
    obtain ⟨R, hR, hd, hG⟩ := ht R'' hR''
    exact isDeltaLocalEquation_pullback_nbl hCE hL1 hLU hX hW hV hc hinv hm0 hR'' hR hd hG
  have hloc : ∀ E ∈ normalizedBlowup W (extendByClosure V c), IsLocalSubalgebra E := by
    intro E hE
    obtain ⟨A, -, hEA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW''v hE
    exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hEA).1

  have hval : ∀ E, IsPrimeDivisorPoint (normalizedBlowup W (extendByClosure V c)) E → E ∈ normalizedBlowup V c → ∀ R ∈ normalizedBlowup V c, R ≤ E →
      ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) → ν (t R) = ν (t E) := by
    intro E hE hEV R hR hRE ν hν
    obtain ⟨R0, hR0, hER0⟩ := exists_centre_of_isPrincipalizingBlowupModel hW''m hE.1
    have hνR0 := valuationDominates_of_dominates'' hν hER0
    have e1 := (htE R hR).2 E hE hRE ν hν R0 hR0 hνR0
    have e2 := (htE E hEV).2 E hE le_rfl ν hν R0 hR0 hνR0
    by_cases hlc : InLogCanonicalLocus k D R0
    · rw [e1.1 hlc, e2.1 hlc]
    · obtain ⟨A, -, hR0A, -, l, hl⟩ := hX.2.2.2 R0 hR0
      have p1 := e1.2 hlc l (hl R0 hR0A)
      have p2 := e2.2 hlc l (hl R0 hR0A)
      obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν (htE R hR).1
      obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν (htE E hEV).1
      rw [ha] at p1 ⊢; rw [hb] at p2 ⊢
      have p1' : OrderOfDerivationEq ν (fun x => l * D x) (1 * m0) (a : WithTop ℤ) := by rw [one_mul]; exact p1
      have := orderOfDerivationEq_index_mul_unique hm0 one_pos p1' p2
      rw [this, Nat.cast_one, one_mul]
  let cE : Subalgebra k K → ℤ := fun E =>
    if h : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) then
      WithTop.untopD 0 ((Classical.choose h) (t E)) else 0
  have hcE : ∀ E, E ∈ normalizedBlowup V c → ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
      ν (t E) = (cE E : WithTop ℤ) := by
    intro E hEV ν hν
    have hex : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) := ⟨ν, hν⟩
    simp only [cE, dif_pos hex]
    rw [isNormalizedValuationOf_unique hν (Classical.choose_spec hex)]
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero (Classical.choose hex) (htE E hEV).1
    rw [ha, WithTop.untopD_coe]
  have hL := hL2 k K D X (normalizedBlowup W (extendByClosure V c)) (normalizedBlowup V c) hXv hW''m hopen m0 hm0 cE t ?_ ?_ ?_ ?_
  · exact hL.1
  ·
    intro E hE hEV hEZ
    by_cases hex : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K)
    · obtain ⟨ν, hν⟩ := hex
      obtain ⟨R0, hR0, hER0⟩ := exists_centre_of_isPrincipalizingBlowupModel hW''m hE.1
      have hlc : InLogCanonicalLocus k D R0 := by
        by_contra hn; exact hEZ ⟨hE.1, R0, hR0, hER0, hn⟩
      have e1 := ((htE E hEV).2 E hE le_rfl ν hν R0 hR0 (valuationDominates_of_dominates'' hν hER0)).1 hlc
      have := hcE E hEV ν hν
      rw [e1] at this
      exact_mod_cast this.symm
    · simp only [cE, dif_neg hex]
  · intro R hR
    refine ⟨(htE R hR).1, fun E hE hRE ν hν => ?_⟩
    have hEV : E ∈ normalizedBlowup V c := mem_open_of_generisation hW''v hopen hR hE.1 hRE
    rw [hval E hE hEV R hR hRE ν hν, hcE E hEV ν hν]
  ·
    intro E hE hEV hEZ ν hν OX hOX hνOX l hl f hf
    obtain ⟨-, R0, hR0, hER0, hnlc⟩ := hEZ
    have hOXR0 : OX = R0 :=
      (ChartProperties.normalVarietyProperties k).dom_eq hXv hOX hR0 (hloc E hE.1) (dominates_of_valuationDominates hν hνOX) hER0
    subst hOXR0
    have p := ((htE E hEV).2 E hE le_rfl ν hν OX hOX hνOX).2 hnlc l hl
    rw [hcE E hEV ν hν] at p
    exact p.1 f hf
  ·
    intro μ hμ R hR hμR hRZ OX hOX hμOX l hl
    obtain ⟨R1, hR1, hd, hte⟩ := ht R hR
    obtain ⟨-, R0, hR0, hRR0, hnlc⟩ := hRZ
    have hR1W : R1 ∈ W := hVopen.1 hR1
    obtain ⟨R0', hR0', hR1R0'⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hR1W
    have h00 : R0 = R0' :=
      (ChartProperties.normalVarietyProperties k).dom_eq hXv hR0 hR0' (hloc R (hopen.1 hR)) hRR0 (dominates_trans' hd hR1R0')
    subst h00
    exact hLV μ hμ R1 hR1 (valuationDominates_of_dominates_down hμR hd) ⟨hR1W, R0, hR0, hR1R0', hnlc⟩ OX hOX hμOX l hl (t R) hte

end Foliation.Curves.GlobalStep
