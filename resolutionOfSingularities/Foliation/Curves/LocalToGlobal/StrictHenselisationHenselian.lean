import Foliation.Curves.LocalToGlobal.HenselRootMerging

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}

theorem StrictHenselisationInClosure.exists_common_denominator {S : Subalgebra k E} {η : E} (F : E[X]) (s : Finset ℕ) (hs : ∀ i ∈ s, F.coeff i ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) :
    ∃ Q : Polynomial S, V.valuation (aeval η Q) = 1 ∧
      ∀ i ∈ s, ∃ P : Polynomial S, F.coeff i * aeval η Q = aeval η P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert i s' _ ih =>
    obtain ⟨Q, hQ, hP⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    obtain ⟨Pi, Qi, hQi, hci⟩ := hs i (Finset.mem_insert_self i s')
    have hQi0 : aeval η Qi ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hQi
    refine ⟨Q * Qi, by rw [_root_.map_mul, _root_.map_mul, hQ, hQi, one_mul], fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨Pi * Q, by
        rw [_root_.map_mul, _root_.map_mul, hci, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hQi0]⟩
    · obtain ⟨P, hP⟩ := hP j hj
      exact ⟨P * Qi, by rw [_root_.map_mul, _root_.map_mul, ← mul_assoc, hP]⟩

theorem StrictHenselisationInClosure.scaleRoots_comp_C_mul_X (F : E[X]) (q : E) : (F.scaleRoots q).comp (C q * X) = C (q ^ F.natDegree) * F := by
  ext i
  rw [comp_C_mul_X_coeff, coeff_scaleRoots, coeff_C_mul]
  rcases le_or_gt i F.natDegree with h | h
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt h]; simp

theorem StrictHenselisationInClosure.mem_localizedAdjoin_of_simple_root [CharZero k] (hac : IsAlgClosed E) (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) (hSn : IsIntegrallyClosed S) {η1 : E} (h1 : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η1)
    (F : E[X]) (hF : F.Monic) (hcoef : ∀ i, F.coeff i ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η1) {y : E} (hy : F.IsRoot y)
    (hd : V.valuation (F.derivative.eval y) = 1) :
    ∃ η, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η ∧ y ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ∧ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η1 ≤ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ∧
      ∃ (c : k) (q : E), V.valuation q = 1 ∧ η = η1 + algebraMap k E c * (q * y) := by
  obtain ⟨Q, hQ, hP⟩ := exists_common_denominator F (Finset.range (F.natDegree + 1)) (fun i _ => hcoef i)
  set q := aeval η1 Q with hqdef
  set G2 := F.scaleRoots q with hG2
  have hG2m : G2.Monic := (monic_scaleRoots_iff q).2 hF
  have hl : G2 ∈ lifts (aeval η1 : Polynomial S →ₐ[S] E).toRingHom := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    rw [hG2, coeff_scaleRoots]
    rcases lt_trichotomy i F.natDegree with hi | hi | hi
    · obtain ⟨P, hP⟩ := hP i (Finset.mem_range.2 (by omega))
      refine ⟨P * Q ^ (F.natDegree - i - 1), ?_⟩
      show aeval η1 (P * Q ^ (F.natDegree - i - 1)) = F.coeff i * q ^ (F.natDegree - i)
      rw [_root_.map_mul, _root_.map_pow, ← hP, ← hqdef, mul_assoc, ← pow_succ']
      congr 2
      omega
    · subst hi
      refine ⟨1, ?_⟩
      simp [hF.coeff_natDegree]
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt hi]; simp
  obtain ⟨B, hB, -, hBm⟩ := lifts_and_natDegree_eq_and_monic hl hG2m
  have hq0 : q ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hQ
  have hroot : (B.map (aeval η1).toRingHom).IsRoot (q * y) := by
    rw [hB, hG2, IsRoot]
    have := scaleRoots_eval₂_mul (RingHom.id E) y q (p := F)
    simp only [eval₂_id, RingHom.id_apply] at this
    rw [this, hy.eq_zero, mul_zero]
  have hder : V.valuation ((B.map (aeval η1).toRingHom).derivative.eval (q * y)) = 1 := by
    rw [hB]
    have e := congrArg (fun p => (derivative p).eval y) (scaleRoots_comp_C_mul_X F q)
    simp only [derivative_comp, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add,
      eval_mul, eval_C, eval_comp, eval_X] at e
    have e2 : V.valuation q * V.valuation ((derivative G2).eval (q * y)) =
        V.valuation (q ^ F.natDegree) * V.valuation (F.derivative.eval y) := by
      rw [← _root_.map_mul, ← _root_.map_mul]; exact congrArg V.valuation e
    rw [hQ, one_mul, _root_.map_pow, hQ, one_pow, one_mul, hd] at e2
    exact e2
  obtain ⟨η, hη, hm1, hm2, c, hc⟩ := exists_isHenselRoot_add_mul hac htriv hS hSn h1 B hBm hroot hder
  have hq' : q ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra_le hm1 (Foliation.Curves.LocalToGlobal.aeval_mem_unitDenominatorSubalgebra S η1 Q)
  have hy' : y = (q * y) * q⁻¹ := by field_simp
  exact ⟨η, hη, by rw [hy']; exact mul_mem hm2 (Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hq' hQ), Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra_le hm1, c, q, hQ, hc⟩

theorem StrictHenselisationInClosure.exists_root_near_of_simple [IsAlgClosed E] (F : E[X]) (hF : F.Monic) (hc : ∀ i, F.coeff i ∈ V) {a₀ : E} (ha : a₀ ∈ V)
    (h0 : V.valuation (F.eval a₀) < 1) (h1 : V.valuation (F.derivative.eval a₀) = 1) :
    ∃ y, F.IsRoot y ∧ V.valuation (y - a₀) < 1 ∧ V.valuation (F.derivative.eval y) = 1 := by
  haveI : HenselianLocalRing V := Algebra.valuationRingHenselianOfAlgClosed E V
  obtain ⟨q, hq⟩ := Foliation.Curves.LocalToGlobal.exists_map_subtype_eq_of_coeff_mem V F hc
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff] at hF ⊢
    have : (q.map V.subtype).natDegree = q.natDegree := natDegree_map_eq_of_injective V.subtype_injective q
    apply V.subtype_injective
    rw [← coeff_map, ← this, hq, hF]; rfl
  have hev : ∀ (r : V[X]) (x : V), (r.map V.subtype).eval (x : E) = ((r.eval x : V) : E) := Foliation.Curves.LocalToGlobal.eval_map_subtype_coe V
  have h0' : q.eval ⟨a₀, ha⟩ ∈ maximalIdeal V := by
    rw [ValuationSubring.valuation_lt_one_iff, ← hev, hq]; exact h0
  have h1' : IsUnit (q.derivative.eval ⟨a₀, ha⟩) := by
    rw [Foliation.Curves.LocalToGlobal.isUnit_iff_valuation_eq_one, ← hev, ← derivative_map, hq]; exact h1
  obtain ⟨a, har, has⟩ := HenselianLocalRing.is_henselian q hqm _ h0' h1'
  have hlt : V.valuation ((a : E) - a₀) < 1 := by
    rw [ValuationSubring.valuation_lt_one_iff] at has; simpa using has
  refine ⟨a, ?_, hlt, ?_⟩
  · rw [IsRoot, ← hq, hev, har.eq_zero]; rfl
  · have hdc : ∀ i, F.derivative.coeff i ∈ V := fun i => by
      rw [coeff_derivative]; exact mul_mem (hc _) (by exact_mod_cast natCast_mem V (i + 1))
    have hle := Foliation.Curves.LocalToGlobal.valuation_eval_sub_eval_le V F.derivative hdc ha a.2
    have e : F.derivative.eval (a : E) = F.derivative.eval a₀ + (F.derivative.eval (a : E) - F.derivative.eval a₀) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact lt_of_le_of_lt hle hlt), h1]

variable [CharZero k]

def strictHenselizationAlongValuation (hac : IsAlgClosed E) (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    (S : Subalgebra k E) (hS : ∀ s ∈ S, s ∈ V) (hSn : IsIntegrallyClosed S) : Subalgebra k E where
  carrier := {x | ∃ η, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η ∧ x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η}
  mul_mem' := by
    rintro a b ⟨η1, h1, ha⟩ ⟨η2, h2, hb⟩
    obtain ⟨η, hη, l1, l2, -⟩ := StrictHenselisationInClosure.exists_isHenselRoot_merge hac htriv hS hSn h1 h2
    exact ⟨η, hη, mul_mem (l1 ha) (l2 hb)⟩
  add_mem' := by
    rintro a b ⟨η1, h1, ha⟩ ⟨η2, h2, hb⟩
    obtain ⟨η, hη, l1, l2, -⟩ := StrictHenselisationInClosure.exists_isHenselRoot_merge hac htriv hS hSn h1 h2
    exact ⟨η, hη, add_mem (l1 ha) (l2 hb)⟩
  algebraMap_mem' c := ⟨0, @Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_mem _ _ _ _ _ _ _ hS hSn _ S.zero_mem, (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S 0).algebraMap_mem c⟩

section NFs

variable {hac : IsAlgClosed E} {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
  {S : Subalgebra k E} {hS : ∀ s ∈ S, s ∈ V} {hSn : IsIntegrallyClosed S}

theorem StrictHenselisationInClosure.mem_strictHenselizationAlongValuation {x : E} : x ∈ strictHenselizationAlongValuation hac htriv S hS hSn ↔ ∃ η, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η ∧ x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := Iff.rfl

theorem StrictHenselisationInClosure.le_strictHenselizationAlongValuation : S ≤ strictHenselizationAlongValuation hac htriv S hS hSn := fun s hs =>
  ⟨0, @Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_mem _ _ _ _ _ _ _ hS hSn _ S.zero_mem, Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra S 0 hs⟩

theorem StrictHenselisationInClosure.localizedAdjoin_le_strictHenselizationAlongValuation {η : E} (hη : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η) : Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ≤ strictHenselizationAlongValuation hac htriv S hS hSn := fun _ hx => ⟨η, hη, hx⟩

theorem StrictHenselisationInClosure.mem_valuationSubring_of_mem_strictHenselizationAlongValuation {x : E} (hx : x ∈ strictHenselizationAlongValuation hac htriv S hS hSn) : x ∈ V := by
  obtain ⟨η, hη, hx⟩ := hx
  exact Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_mem_unitDenominatorSubalgebra hS (hη.mem hS) hx

theorem StrictHenselisationInClosure.inv_mem_strictHenselizationAlongValuation {x : E} (hx : x ∈ strictHenselizationAlongValuation hac htriv S hS hSn) (h1 : V.valuation x = 1) :
    x⁻¹ ∈ strictHenselizationAlongValuation hac htriv S hS hSn := by
  obtain ⟨η, hη, hx⟩ := hx
  exact ⟨η, hη, Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hx h1⟩

theorem StrictHenselisationInClosure.isUnit_strictHenselizationAlongValuation_iff (x : strictHenselizationAlongValuation hac htriv S hS hSn) : IsUnit x ↔ V.valuation (x : E) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have e : V.valuation ((u : strictHenselizationAlongValuation hac htriv S hS hSn) : E) * V.valuation (((u⁻¹ : (strictHenselizationAlongValuation hac htriv S hS hSn)ˣ) :
        strictHenselizationAlongValuation hac htriv S hS hSn) : E) = 1 := by
      rw [← _root_.map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, _root_.map_one]
    exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_strictHenselizationAlongValuation (u : strictHenselizationAlongValuation hac htriv S hS hSn).2))
      ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_strictHenselizationAlongValuation ((u⁻¹ : (strictHenselizationAlongValuation hac htriv S hS hSn)ˣ) : strictHenselizationAlongValuation hac htriv S hS hSn).2)) e
  · intro h1
    refine IsUnit.of_mul_eq_one (⟨(x : E)⁻¹, inv_mem_strictHenselizationAlongValuation x.2 h1⟩ : strictHenselizationAlongValuation hac htriv S hS hSn) (Subtype.ext ?_)
    show (x : E) * (x : E)⁻¹ = 1
    exact mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)

theorem StrictHenselisationInClosure.isLocalRing_strictHenselizationAlongValuation : IsLocalRing (strictHenselizationAlongValuation hac htriv S hS hSn) := by
  haveI : Nontrivial (strictHenselizationAlongValuation hac htriv S hS hSn) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [isUnit_strictHenselizationAlongValuation_iff, isUnit_strictHenselizationAlongValuation_iff]
  have ha : V.valuation (a : E) ≤ 1 := (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_strictHenselizationAlongValuation a.2)
  rcases lt_or_eq_of_le ha with hlt | heq
  · right
    show V.valuation (1 - (a : E)) = 1
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, _root_.map_one]; exact hlt), _root_.map_one]
  · exact Or.inl heq

theorem StrictHenselisationInClosure.mem_maximalIdeal_strictHenselizationAlongValuation [IsLocalRing (strictHenselizationAlongValuation hac htriv S hS hSn)] (x : strictHenselizationAlongValuation hac htriv S hS hSn) :
    x ∈ maximalIdeal (strictHenselizationAlongValuation hac htriv S hS hSn) ↔ V.valuation (x : E) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_strictHenselizationAlongValuation_iff]
  have ha : V.valuation (x : E) ≤ 1 := (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_strictHenselizationAlongValuation x.2)
  exact ⟨fun h => lt_of_le_of_ne ha h, fun h => h.ne⟩

theorem StrictHenselisationInClosure.exists_common_henselRoot (s : Finset E) (hs : ∀ x ∈ s, x ∈ strictHenselizationAlongValuation hac htriv S hS hSn) :
    ∃ η, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η ∧ ∀ x ∈ s, x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, @Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_mem _ _ _ _ _ _ _ hS hSn _ S.zero_mem, by simp⟩
  | insert a s _ ih =>
    obtain ⟨η, hη, hs'⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨η', hη', ha⟩ := hs a (Finset.mem_insert_self a s)
    obtain ⟨η'', hη'', l1, l2, -⟩ := exists_isHenselRoot_merge hac htriv hS hSn hη hη'
    exact ⟨η'', hη'', fun x hx => (Finset.mem_insert.1 hx).elim (fun h => h ▸ l2 ha) (fun h => l1 (hs' x h))⟩

theorem StrictHenselisationInClosure.henselianLocalRing_strictHenselizationAlongValuation : HenselianLocalRing (strictHenselizationAlongValuation hac htriv S hS hSn) := by
  classical
  haveI := hac
  haveI hloc : IsLocalRing (strictHenselizationAlongValuation hac htriv S hS hSn) := isLocalRing_strictHenselizationAlongValuation
  refine { is_henselian := ?_ }
  intro f hf a₀ h0 h1
  set F := f.map (strictHenselizationAlongValuation hac htriv S hS hSn).val.toRingHom with hFdef
  have hFm : F.Monic := hf.map _
  have hFc : ∀ i, F.coeff i ∈ (strictHenselizationAlongValuation hac htriv S hS hSn) := fun i => by rw [hFdef, coeff_map]; exact (f.coeff i).2
  have hev : ∀ (p : Polynomial (strictHenselizationAlongValuation hac htriv S hS hSn)) (x : (strictHenselizationAlongValuation hac htriv S hS hSn)), (p.map (strictHenselizationAlongValuation hac htriv S hS hSn).val.toRingHom).eval (x : E) = ((p.eval x : (strictHenselizationAlongValuation hac htriv S hS hSn)) : E) := by
    intro p x
    rw [eval_map, show (x : E) = (strictHenselizationAlongValuation hac htriv S hS hSn).val.toRingHom x from rfl, eval₂_at_apply]; rfl
  have h0' : V.valuation (F.eval (a₀ : E)) < 1 := by
    rw [hFdef, hev]; exact (mem_maximalIdeal_strictHenselizationAlongValuation _).1 h0
  have h1' : V.valuation (F.derivative.eval (a₀ : E)) = 1 := by
    rw [hFdef, derivative_map, hev]; exact (isUnit_strictHenselizationAlongValuation_iff _).1 h1
  obtain ⟨y, hyr, hya, hyd⟩ := exists_root_near_of_simple F hFm (fun i => mem_valuationSubring_of_mem_strictHenselizationAlongValuation (hFc i)) (mem_valuationSubring_of_mem_strictHenselizationAlongValuation a₀.2) h0' h1'
  obtain ⟨η1, hη1, hcη⟩ := exists_common_henselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn)
    ((Finset.range (F.natDegree + 1)).image F.coeff) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hFc i)
  have hcoef : ∀ i, F.coeff i ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η1 := by
    intro i
    rcases le_or_gt i F.natDegree with h | h
    · exact hcη _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le h), rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt h]; exact zero_mem _
  obtain ⟨η, hη, hyη, -⟩ := mem_localizedAdjoin_of_simple_root hac htriv hS hSn hη1 F hFm hcoef hyr hyd
  refine ⟨⟨y, η, hη, hyη⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [← hev]; exact hyr.eq_zero
  · rw [mem_maximalIdeal_strictHenselizationAlongValuation]; exact hya

end NFs

end Foliation.Curves.LocalToGlobal
