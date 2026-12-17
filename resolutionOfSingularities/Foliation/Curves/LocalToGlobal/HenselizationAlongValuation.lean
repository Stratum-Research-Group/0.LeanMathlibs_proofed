import Foliation.Curves.LocalToGlobal.StrictHenselisationIndEtale

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}

variable (V) in

def IsHenselRootInValuationIdeal (S : Subalgebra k E) (η : E) : Prop := Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η ∧ V.valuation η < 1

theorem isHenselRootInValuationIdeal_zero {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) [IsIntegrallyClosed S] : IsHenselRootInValuationIdeal V S 0 :=
  ⟨Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_mem hS S.zero_mem, by rw [_root_.map_zero]; exact zero_lt_one⟩

theorem valuation_algebraMap_le_one (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1) (c : k) :
    V.valuation (algebraMap k E c) ≤ 1 := by
  by_cases h0 : c = 0
  · simp [h0]
  · exact (htriv c h0).le

variable [CharZero k]

theorem exists_common_henselRoot_of_two (hac : IsAlgClosed E) (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) (hSn : IsIntegrallyClosed S) {η1 η2 : E}
    (h1 : IsHenselRootInValuationIdeal V S η1) (h2 : IsHenselRootInValuationIdeal V S η2) :
    ∃ η, IsHenselRootInValuationIdeal V S η ∧ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η1 ≤ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ∧ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η2 ≤ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := by
  obtain ⟨η, hη, l1, l2, c, rfl⟩ := StrictHenselisationInClosure.exists_isHenselRoot_merge hac htriv hS hSn h1.1 h2.1
  refine ⟨_, ⟨hη, ?_⟩, l1, l2⟩
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1.2 ?_)
  rw [_root_.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_algebraMap_le_one htriv c)) h2.2

def henselizationAlongValuation (hac : IsAlgClosed E) (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    (S : Subalgebra k E) (hS : ∀ s ∈ S, s ∈ V) (hSn : IsIntegrallyClosed S) : Subalgebra k E where
  carrier := {x | ∃ η, IsHenselRootInValuationIdeal V S η ∧ x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η}
  mul_mem' := by
    rintro a b ⟨η1, h1, ha⟩ ⟨η2, h2, hb⟩
    obtain ⟨η, hη, l1, l2⟩ := exists_common_henselRoot_of_two hac htriv hS hSn h1 h2
    exact ⟨η, hη, mul_mem (l1 ha) (l2 hb)⟩
  add_mem' := by
    rintro a b ⟨η1, h1, ha⟩ ⟨η2, h2, hb⟩
    obtain ⟨η, hη, l1, l2⟩ := exists_common_henselRoot_of_two hac htriv hS hSn h1 h2
    exact ⟨η, hη, add_mem (l1 ha) (l2 hb)⟩
  algebraMap_mem' c := ⟨0, @isHenselRootInValuationIdeal_zero _ _ _ _ _ _ _ hS hSn, (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S 0).algebraMap_mem c⟩

section NFh

variable {hac : IsAlgClosed E} {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
  {S : Subalgebra k E} {hS : ∀ s ∈ S, s ∈ V} {hSn : IsIntegrallyClosed S}

theorem le_henselizationAlongValuation : S ≤ henselizationAlongValuation hac htriv S hS hSn := fun s hs =>
  ⟨0, @isHenselRootInValuationIdeal_zero _ _ _ _ _ _ _ hS hSn, Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra S 0 hs⟩

theorem locV_le_henselizationAlongValuation {η : E} (hη : IsHenselRootInValuationIdeal V S η) : Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ≤ henselizationAlongValuation hac htriv S hS hSn := fun _ hx => ⟨η, hη, hx⟩

theorem mem_valuationSubring_of_mem_henselizationAlongValuation {x : E} (hx : x ∈ henselizationAlongValuation hac htriv S hS hSn) : x ∈ V := by
  obtain ⟨η, hη, hx⟩ := hx
  exact Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_mem_unitDenominatorSubalgebra hS (hη.1.mem hS) hx

theorem inv_mem_henselizationAlongValuation {x : E} (hx : x ∈ henselizationAlongValuation hac htriv S hS hSn) (h1 : V.valuation x = 1) :
    x⁻¹ ∈ henselizationAlongValuation hac htriv S hS hSn := by
  obtain ⟨η, hη, hx⟩ := hx
  exact ⟨η, hη, Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hx h1⟩

theorem isUnit_henselizationAlongValuation_iff (x : henselizationAlongValuation hac htriv S hS hSn) : IsUnit x ↔ V.valuation (x : E) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have e : V.valuation ((u : henselizationAlongValuation hac htriv S hS hSn) : E) * V.valuation (((u⁻¹ : (henselizationAlongValuation hac htriv S hS hSn)ˣ) :
        henselizationAlongValuation hac htriv S hS hSn) : E) = 1 := by
      rw [← _root_.map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, _root_.map_one]
    exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_henselizationAlongValuation (u : henselizationAlongValuation hac htriv S hS hSn).2))
      ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_henselizationAlongValuation ((u⁻¹ : (henselizationAlongValuation hac htriv S hS hSn)ˣ) : henselizationAlongValuation hac htriv S hS hSn).2)) e
  · intro h1
    refine IsUnit.of_mul_eq_one (⟨(x : E)⁻¹, inv_mem_henselizationAlongValuation x.2 h1⟩ : henselizationAlongValuation hac htriv S hS hSn) (Subtype.ext ?_)
    show (x : E) * (x : E)⁻¹ = 1
    exact mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)

theorem isLocalRing_henselizationAlongValuation : IsLocalRing (henselizationAlongValuation hac htriv S hS hSn) := by
  haveI : Nontrivial (henselizationAlongValuation hac htriv S hS hSn) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [isUnit_henselizationAlongValuation_iff, isUnit_henselizationAlongValuation_iff]
  have ha : V.valuation (a : E) ≤ 1 := (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_henselizationAlongValuation a.2)
  rcases lt_or_eq_of_le ha with hlt | heq
  · right
    show V.valuation (1 - (a : E)) = 1
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, _root_.map_one]; exact hlt), _root_.map_one]
  · exact Or.inl heq

instance instIsLocalRingHenselizationAlongValuation : IsLocalRing (henselizationAlongValuation hac htriv S hS hSn) := isLocalRing_henselizationAlongValuation

theorem mem_maximalIdeal_henselizationAlongValuation (x : henselizationAlongValuation hac htriv S hS hSn) :
    x ∈ maximalIdeal (henselizationAlongValuation hac htriv S hS hSn) ↔ V.valuation (x : E) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_henselizationAlongValuation_iff]
  have ha : V.valuation (x : E) ≤ 1 := (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (mem_valuationSubring_of_mem_henselizationAlongValuation x.2)
  exact ⟨fun h => lt_of_le_of_ne ha h, fun h => h.ne⟩

theorem exists_common_henselRoot_of_finset (s : Finset E) (hs : ∀ x ∈ s, x ∈ henselizationAlongValuation hac htriv S hS hSn) :
    ∃ η, IsHenselRootInValuationIdeal V S η ∧ ∀ x ∈ s, x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, @isHenselRootInValuationIdeal_zero _ _ _ _ _ _ _ hS hSn, by simp⟩
  | insert a s _ ih =>
    obtain ⟨η, hη, hs'⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨η', hη', ha⟩ := hs a (Finset.mem_insert_self a s)
    obtain ⟨η'', hη'', l1, l2⟩ := exists_common_henselRoot_of_two hac htriv hS hSn hη hη'
    exact ⟨η'', hη'', fun x hx => (Finset.mem_insert.1 hx).elim (fun h => h ▸ l2 ha) (fun h => l1 (hs' x h))⟩

theorem henselianLocalRing_henselizationAlongValuation : HenselianLocalRing (henselizationAlongValuation hac htriv S hS hSn) := by
  classical
  haveI := hac
  refine { is_henselian := ?_ }
  intro f hf a₀ h0 h1
  set F := f.map (henselizationAlongValuation hac htriv S hS hSn).val.toRingHom with hFdef
  have hFm : F.Monic := hf.map _
  have hFc : ∀ i, F.coeff i ∈ henselizationAlongValuation hac htriv S hS hSn := fun i => by rw [hFdef, coeff_map]; exact (f.coeff i).2
  have hev : ∀ (p : Polynomial (henselizationAlongValuation hac htriv S hS hSn)) (x : henselizationAlongValuation hac htriv S hS hSn),
      (p.map (henselizationAlongValuation hac htriv S hS hSn).val.toRingHom).eval (x : E) = ((p.eval x : henselizationAlongValuation hac htriv S hS hSn) : E) := by
    intro p x
    rw [eval_map, show (x : E) = (henselizationAlongValuation hac htriv S hS hSn).val.toRingHom x from rfl, eval₂_at_apply]; rfl
  have h0' : V.valuation (F.eval (a₀ : E)) < 1 := by
    rw [hFdef, hev]; exact (mem_maximalIdeal_henselizationAlongValuation _).1 h0
  have h1' : V.valuation (F.derivative.eval (a₀ : E)) = 1 := by
    rw [hFdef, derivative_map, hev]; exact (isUnit_henselizationAlongValuation_iff _).1 h1
  obtain ⟨y, hyr, hya, hyd⟩ := StrictHenselisationInClosure.exists_root_near_of_simple F hFm (fun i => mem_valuationSubring_of_mem_henselizationAlongValuation (hFc i)) (mem_valuationSubring_of_mem_henselizationAlongValuation a₀.2) h0' h1'
  obtain ⟨η1, hη1, hcη⟩ := exists_common_henselRoot_of_finset (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn)
    (insert (a₀ : E) ((Finset.range (F.natDegree + 1)).image F.coeff)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact a₀.2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hFc i)
  set A := Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η1 with hA
  have hcoef : ∀ i, F.coeff i ∈ A := by
    intro i
    rcases le_or_gt i F.natDegree with h | h
    · exact hcη _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le h), rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt h]; exact zero_mem _
  have ha₀ : (a₀ : E) ∈ A := hcη _ (Finset.mem_insert_self _ _)

  obtain ⟨F1, hF1⟩ : F ∈ lifts A.val.toRingHom := (lifts_iff_coeff_lifts F).2 fun n => ⟨⟨_, hcoef n⟩, rfl⟩
  set G := F.comp (X + C (a₀ : E)) with hGdef
  have hGc : ∀ i, G.coeff i ∈ A := by
    intro i
    have e : G = (F1.comp (X + C ⟨(a₀ : E), ha₀⟩)).map A.val.toRingHom := by
      have hF1' : F1.map A.val.toRingHom = F := hF1
      rw [Polynomial.map_comp, hF1', Polynomial.map_add, map_X, map_C]; rfl
    rw [e, coeff_map]; exact (_ : A).2
  have hGm : G.Monic := hFm.comp_X_add_C _
  have hGr : G.IsRoot (y - a₀) := by
    rw [IsRoot, hGdef, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]; exact hyr
  have hGd : V.valuation (G.derivative.eval (y - a₀)) = 1 := by
    rw [hGdef, derivative_comp, eval_mul, eval_comp, derivative_add, derivative_X, derivative_C, add_zero,
      eval_one, one_mul, eval_add, eval_X, eval_C, sub_add_cancel]; exact hyd
  obtain ⟨η, hη, htη, hle, c, q, hq, hηe⟩ := StrictHenselisationInClosure.mem_localizedAdjoin_of_simple_root hac htriv hS hSn hη1.1 G hGm hGc hGr hGd
  have hηlt : V.valuation η < 1 := by
    rw [hηe]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hη1.2 ?_)
    rw [_root_.map_mul, _root_.map_mul, hq, one_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_algebraMap_le_one htriv c)) hya
  have hyη : y ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := by
    have := add_mem htη (hle ha₀)
    rwa [sub_add_cancel] at this
  refine ⟨⟨y, η, ⟨hη, hηlt⟩, hyη⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [← hev]; exact hyr.eq_zero
  · rw [mem_maximalIdeal_henselizationAlongValuation]; exact hya

theorem localIndEtale_henselizationAlongValuation (hdom : ∀ s ∈ S, V.valuation s = 1 → s⁻¹ ∈ S) :
    @Algebra.LocalIndEtale S (henselizationAlongValuation hac htriv S hS hSn) _ _
      (Subalgebra.inclusion (le_henselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn))).toRingHom.toAlgebra := by
  haveI := hSn
  letI : Algebra S (henselizationAlongValuation hac htriv S hS hSn) :=
    (Subalgebra.inclusion (le_henselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn))).toRingHom.toAlgebra
  let Rα : {η : E // IsHenselRootInValuationIdeal V S η} → Subalgebra S (henselizationAlongValuation hac htriv S hS hSn) := fun i =>
    { carrier := {x | (x : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1}
      mul_mem' := fun ha hb => (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1).mul_mem ha hb
      add_mem' := fun ha hb => (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1).add_mem ha hb
      algebraMap_mem' := fun a => Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra S i.1 a.2 }
  have hmemR : ∀ i (x : henselizationAlongValuation hac htriv S hS hSn), x ∈ Rα i ↔ (x : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1 := fun _ _ => Iff.rfl
  refine ⟨⟨fun a ha => ?_⟩, {η : E // IsHenselRootInValuationIdeal V S η}, Rα, ?_, ?_, ?_⟩
  · have h1 : V.valuation (a : E) = 1 := (isUnit_henselizationAlongValuation_iff _).1 ha
    refine IsUnit.of_mul_eq_one (⟨(a : E)⁻¹, hdom a a.2 h1⟩ : S) (Subtype.ext ?_)
    show (a : E) * (a : E)⁻¹ = 1
    exact mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)
  · intro i i'
    obtain ⟨η, hη, l1, l2⟩ := exists_common_henselRoot_of_two hac htriv hS hSn i.2 i'.2
    exact ⟨⟨η, hη⟩, fun x hx => (hmemR _ x).2 (l1 ((hmemR _ x).1 hx)),
      fun x hx => (hmemR _ x).2 (l2 ((hmemR _ x).1 hx))⟩
  · intro r
    obtain ⟨η, hη, hx⟩ := r.2
    exact ⟨⟨η, hη⟩, (hmemR _ r).2 hx⟩
  · intro i
    constructor
    · refine ⟨fun x hx => ?_⟩
      have h1 : V.valuation ((x : henselizationAlongValuation hac htriv S hS hSn) : E) = 1 := (isUnit_henselizationAlongValuation_iff _).1 hx
      have hxm : ((x : henselizationAlongValuation hac htriv S hS hSn) : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1 := x.2
      have hinv := Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hxm h1
      refine IsUnit.of_mul_eq_one (⟨⟨_, locV_le_henselizationAlongValuation i.2 hinv⟩, hinv⟩ : Rα i) ?_
      apply Subtype.ext; apply Subtype.ext
      show ((x : henselizationAlongValuation hac htriv S hS hSn) : E) * ((x : henselizationAlongValuation hac htriv S hS hSn) : E)⁻¹ = 1
      exact mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)
    · refine StrictHenselisationInClosure.essentiallyEtale_localizedAdjoin S hS i.2.1 ((henselizationAlongValuation hac htriv S hS hSn).val.toRingHom.comp (Rα i).val.toRingHom)
        ?_ (fun a => rfl) ?_
      · intro x y hxy
        exact Subtype.ext (Subtype.ext hxy)
      · intro x
        constructor
        · intro hx
          exact ⟨⟨⟨x, locV_le_henselizationAlongValuation i.2 hx⟩, hx⟩, rfl⟩
        · rintro ⟨r, rfl⟩
          exact r.2

end NFh

end Foliation.Curves.LocalToGlobal
