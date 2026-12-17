import Mathlib
import Foliation.Statement.LogCanonicalModification

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels

universe u

section Basic
variable {K : Type*} [Field K]

theorem isUnit_iff_ne_zero_and_inv_mem_subring {S : Type*} [SetLike S K] [SubringClass S K] (O : S) (z : O) :
    IsUnit z ↔ (z : K) ≠ 0 ∧ (z : K)⁻¹ ∈ O := by
  constructor
  · rintro ⟨v, rfl⟩
    have h1 : ((v : O) : K) * ((v⁻¹ : Oˣ) : O) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact ((v⁻¹ : Oˣ) : O).2
  · rintro ⟨h0, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem isNonunitIn_coe_iff_not_isUnit {S : Type*} [SetLike S K] [SubringClass S K] (O : S) (z : O) : IsNonunitIn (O : Set K) (z : K) ↔ ¬ IsUnit z := by
  rw [isUnit_iff_ne_zero_and_inv_mem_subring, IsNonunitIn]
  tauto

def compositeValuationSubring (V1 : ValuationSubring K) (R1 : ValuationSubring (IsLocalRing.ResidueField V1)) :
    ValuationSubring K where
  toSubring := (R1.toSubring.comap (IsLocalRing.residue V1)).map V1.subtype
  mem_or_inv_mem' := by
    have key : ∀ z ∈ V1, (∃ h : z ∈ V1, IsLocalRing.residue V1 ⟨z, h⟩ ∈ R1) ∨
        (∃ h : z⁻¹ ∈ V1, IsLocalRing.residue V1 ⟨z⁻¹, h⟩ ∈ R1) := by
      intro z hz
      by_cases ht : IsLocalRing.residue V1 ⟨z, hz⟩ = 0
      · exact Or.inl ⟨hz, by rw [ht]; exact R1.zero_mem⟩
      · have hu : IsUnit (⟨z, hz⟩ : V1) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ht
        rcases R1.mem_or_inv_mem (IsLocalRing.residue V1 ⟨z, hz⟩) with h | h
        · exact Or.inl ⟨hz, h⟩
        · right
          obtain ⟨v, hv⟩ := hu
          have h1 : (z : K) * (((v⁻¹ : V1ˣ) : V1) : K) = 1 := by
            have := congrArg (fun t : V1 => (t : K)) (Units.mul_inv v)
            simp only [hv] at this
            exact this
          have hzi : z⁻¹ = (((v⁻¹ : V1ˣ) : V1) : K) := (eq_inv_of_mul_eq_one_right h1).symm
          refine ⟨hzi ▸ ((v⁻¹ : V1ˣ) : V1).2, ?_⟩
          have he : (⟨z⁻¹, hzi ▸ ((v⁻¹ : V1ˣ) : V1).2⟩ : V1) = ((v⁻¹ : V1ˣ) : V1) := Subtype.ext hzi
          rw [he]
          have hm : IsLocalRing.residue V1 ((v⁻¹ : V1ˣ) : V1) * IsLocalRing.residue V1 ⟨z, hz⟩ = 1 := by
            rw [← map_mul, ← hv, Units.inv_mul, map_one]
          rw [eq_inv_of_mul_eq_one_left hm]
          exact h
    have hmem : ∀ z : K, z ∈ (R1.toSubring.comap (IsLocalRing.residue V1)).map V1.subtype ↔
        ∃ h : z ∈ V1, IsLocalRing.residue V1 ⟨z, h⟩ ∈ R1 := by
      intro z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.2, ht⟩
      · rintro ⟨h, ht⟩
        exact ⟨⟨z, h⟩, ht, rfl⟩
    intro z
    rcases V1.mem_or_inv_mem z with hz | hz
    · rcases key z hz with h | h
      · exact Or.inl ((hmem _).2 h)
      · exact Or.inr ((hmem _).2 h)
    · rcases key z⁻¹ hz with h | h
      · exact Or.inr ((hmem _).2 h)
      · left
        obtain ⟨h1, h2⟩ := h
        simp only [inv_inv] at h1 h2
        exact (hmem _).2 ⟨h1, h2⟩

theorem mem_compositeValuationSubring (V1 : ValuationSubring K) (R1 : ValuationSubring (IsLocalRing.ResidueField V1)) (z : K) :
    z ∈ compositeValuationSubring V1 R1 ↔ ∃ h : z ∈ V1, IsLocalRing.residue V1 ⟨z, h⟩ ∈ R1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.2, ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨⟨z, h⟩, ht, rfl⟩

theorem exists_valuationSubring_comap_ringHom_eq {F E : Type*} [Field F] [Field E] (r : F →+* E) (R0 : ValuationSubring F) :
    ∃ R1 : ValuationSubring E, ∀ t : F, r t ∈ R1 ↔ t ∈ R0 := by
  obtain ⟨R1, hle, hloc⟩ := (LocalSubring.map r R0.toLocalSubring).exists_le_valuationSubring
  refine ⟨R1, fun t => ⟨fun ht => ?_, fun ht => hle ⟨t, ht, rfl⟩⟩⟩
  by_contra hn
  have ht0 : t ≠ 0 := fun h => hn (h ▸ R0.zero_mem)
  have hti : t⁻¹ ∈ R0 := (R0.mem_or_inv_mem t).resolve_left hn
  let x : (R0.toSubring.map r : Subring E) := ⟨r t⁻¹, t⁻¹, hti, rfl⟩
  have hux : IsUnit (Subring.inclusion hle x) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨r t, ht⟩, Subtype.ext ?_⟩
    change r t⁻¹ * r t = 1
    rw [← map_mul, inv_mul_cancel₀ ht0, map_one]
  obtain ⟨y, hy⟩ := (hloc.map_nonunit x hux).exists_right_inv
  obtain ⟨t', ht', hty⟩ := y.2
  have h1 : r (t⁻¹ * t') = 1 := by
    rw [map_mul, hty]
    exact congrArg Subtype.val hy
  have h2 : t⁻¹ * t' = 1 := by
    rw [← map_one r] at h1
    exact r.injective h1
  have : t' = t := by
    field_simp at h2
    exact h2
  exact hn (this ▸ ht')

end Basic

section Loc
variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

def localizationSubalgebra (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) : Subalgebra k K where
  carrier := localizationSet k A P
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * c, b * d, fun h => (hP.mem_or_mem h).elim hb hd, ?_⟩
    push_cast
    rw [div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact P.zero_mem)
    have hd0 : (d : K) ≠ 0 := fun h => hd (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact P.zero_mem)
    refine ⟨a * d + b * c, b * d, fun h => (hP.mem_or_mem h).elim hb hd, ?_⟩
    push_cast
    rw [div_add_div _ _ hb0 hd0]
  algebraMap_mem' := by
    intro c
    refine ⟨algebraMap k A c, 1, (Ideal.ne_top_iff_one P).1 hP.ne_top, ?_⟩
    simp

theorem coe_localizationSubalgebra (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) :
    (localizationSubalgebra k A P hP : Set K) = localizationSet k A P := rfl

theorem coe_mem_localizationSet (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) (a : A) :
    (a : K) ∈ localizationSet k A P :=
  ⟨a, 1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp⟩

theorem coe_ne_zero_of_not_mem_ideal {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 := by
  intro h
  apply hb
  rw [show b = 0 from Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]
  exact P.zero_mem

theorem isNonunitIn_localizationSet_div_iff (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) (a b : A) (hb : b ∉ P) :
    IsNonunitIn (localizationSet k A P) ((a : K) / b) ↔ a ∈ P := by
  have hb0 := coe_ne_zero_of_not_mem_ideal k hb
  constructor
  · intro h
    by_contra ha
    have ha0 := coe_ne_zero_of_not_mem_ideal k ha
    rcases h with h | h
    · exact div_ne_zero ha0 hb0 h
    · exact h ⟨b, a, ha, by rw [inv_div]⟩
  · intro ha
    by_cases h0 : (a : K) / b = 0
    · exact Or.inl h0
    · right
      rintro ⟨c, d, hd, hcd⟩
      have hd0 := coe_ne_zero_of_not_mem_ideal k hd
      have ha0 : (a : K) ≠ 0 := fun h => h0 (by rw [h, zero_div])
      have hc : (a : K) * c = b * d := by
        rw [inv_div, eq_div_iff hd0] at hcd
        field_simp at hcd
        linear_combination -hcd
      have hA : a * c = b * d := Subtype.ext (by push_cast; exact hc)
      have : b * d ∈ P := hA ▸ P.mul_mem_right c ha
      exact (hP.mem_or_mem this).elim hb hd

end Loc

section Centre
variable (k : Type u) {K L : Type u} [Field k] [Field K] [Algebra k K] [Field L]

theorem exists_piece_map_mem_valuationSubring_of_isCompleteModel {s : ℕ} (A : Fin s → Subalgebra k K) (hA : IsCompleteModel k A) (O : Subalgebra k K)
    (hO : IsLocalRingOfModel k A O) (ρ : O →+* L)
    (hρ : ∀ z : O, ρ z = 0 ↔ IsNonunitIn (O : Set K) (z : K)) (R : ValuationSubring L)
    (hk : ∀ c : k, ρ (algebraMap k O c) ∈ R) :
    ∃ (j : Fin s) (P : Ideal (A j)) (_ : P.IsPrime), localizationSet k (A j) P = (O : Set K) ∧
      ∀ a : A j, ∃ ha : (a : K) ∈ O, ρ ⟨a, ha⟩ ∈ R := by
  have hnu : ∀ z : O, z ∈ nonunits O ↔ ρ z = 0 := by
    intro z
    rw [hρ, mem_nonunits_iff]
    exact (isNonunitIn_coe_iff_not_isUnit O z).symm
  have : IsLocalRing O := IsLocalRing.of_nonunits_add (fun a b ha hb => by
    rw [hnu] at ha hb ⊢
    rw [map_add, ha, hb, add_zero])
  have : IsLocalHom ρ := ⟨fun z hz => by
    by_contra hn
    have h0 : ρ z = 0 := (hnu z).1 hn
    rw [h0] at hz
    exact not_isUnit_zero hz⟩
  let OL : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨V1, hle, hloc⟩ := OL.exists_le_valuationSubring
  let ι1 : O →+* V1 :=
    { toFun := fun z => ⟨z, hle z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have : IsLocalHom ι1 := ⟨fun z hz => hloc.map_nonunit z hz⟩
  let ρb := IsLocalRing.ResidueField.lift ρ
  let rb := IsLocalRing.ResidueField.map ι1
  obtain ⟨R1, hR1⟩ := exists_valuationSubring_comap_ringHom_eq rb (R.comap ρb)
  have hres : ∀ z : O, IsLocalRing.residue V1 (ι1 z) ∈ R1 ↔ ρ z ∈ R := by
    intro z
    rw [← IsLocalRing.ResidueField.map_residue, hR1, ValuationSubring.mem_comap,
      IsLocalRing.ResidueField.lift_residue_apply]
  have hVk : IsValuationRingOver k (compositeValuationSubring V1 R1) := by
    intro c
    rw [mem_compositeValuationSubring]
    exact ⟨hle (algebraMap k O c).2, (hres (algebraMap k O c)).2 (hk c)⟩
  obtain ⟨Q, ⟨j, P', hP', hQ⟩, hQV⟩ := hA.2.2 (compositeValuationSubring V1 R1) hVk
  have hAjV : ∀ a : A j, (a : K) ∈ compositeValuationSubring V1 R1 := fun a =>
    hQV.1 (by rw [hQ]; exact coe_mem_localizationSet k (A j) P' hP' a)
  have hAjV1 : ∀ a : A j, (a : K) ∈ V1 := fun a => ((mem_compositeValuationSubring V1 R1 a).1 (hAjV a)).1
  let g : A j →+* V1 :=
    { toFun := fun a => ⟨a, hAjV1 a⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let P := (IsLocalRing.maximalIdeal V1).comap g
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hmemP : ∀ a : A j, a ∈ P ↔ ¬ IsUnit (g a) := fun a => by
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hdom1 : RingDominates (localizationSet k (A j) P) (V1 : Set K) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, b, hb, rfl⟩
      have hbu : IsUnit (g b) := by
        rw [hmemP] at hb
        exact not_not.1 hb
      obtain ⟨-, hi⟩ := (isUnit_iff_ne_zero_and_inv_mem_subring V1 (g b)).1 hbu
      rw [div_eq_mul_inv]
      exact mul_mem (hAjV1 a) hi
    · rintro _ ⟨a, b, hb, rfl⟩
      rw [isNonunitIn_localizationSet_div_iff k (A j) P hP a b hb, hmemP]
      have hbu : IsUnit (g b) := by
        rw [hmemP] at hb
        exact not_not.1 hb
      obtain ⟨hb0, hi⟩ := (isUnit_iff_ne_zero_and_inv_mem_subring V1 (g b)).1 hbu
      have hmem : (a : K) / b ∈ V1 := by
        rw [div_eq_mul_inv]
        exact mul_mem (hAjV1 a) hi
      rw [isNonunitIn_coe_iff_not_isUnit V1 ⟨_, hmem⟩]
      have hx : (⟨(a : K) / b, hmem⟩ : V1) * g b = g a := Subtype.ext (div_mul_cancel₀ _ hb0)
      rw [← hx, IsUnit.mul_iff]
      tauto
  have hdomO : RingDominates (O : Set K) (V1 : Set K) := by
    refine ⟨fun z hz => hle hz, fun z hz => ?_⟩
    rw [isNonunitIn_coe_iff_not_isUnit O ⟨z, hz⟩, isNonunitIn_coe_iff_not_isUnit V1 ⟨z, hle hz⟩]
    exact not_congr ⟨fun h => h.map ι1, fun h => isUnit_of_map_unit ι1 _ h⟩
  have hV1k : IsValuationRingOver k V1 := fun c => hle (algebraMap k O c).2
  have heq : localizationSubalgebra k (A j) P hP = O :=
    hA.2.1 V1 hV1k (localizationSubalgebra k (A j) P hP) O ⟨j, P, hP, rfl⟩ hO hdom1 hdomO
  refine ⟨j, P, hP, by rw [← heq]; rfl, fun a => ?_⟩
  have haO : (a : K) ∈ O := by
    rw [← heq]
    exact coe_mem_localizationSet k (A j) P hP a
  refine ⟨haO, ?_⟩
  rw [← hres]
  exact ((mem_compositeValuationSubring V1 R1 a).1 (hAjV a)).2

end Centre

end Foliation.Curves.GaloisCharts
