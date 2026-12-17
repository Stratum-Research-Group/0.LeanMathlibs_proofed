import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenRingOfDVR
import Mathlib.Order.Zorn
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

variable (p : ℕ) (Ω : Type u) [Field Ω] (κ : Type u) [Field κ] (B : Set κ)

structure PartialCohenSubring where
  S : Subring Ω
  ι : Ω → κ
  one : ι 1 = 1
  add : ∀ x ∈ S, ∀ y ∈ S, ι (x + y) = ι x + ι y
  mul : ∀ x ∈ S, ∀ y ∈ S, ι (x * y) = ι x * ι y
  inv : ∀ x ∈ S, ι x ≠ 0 → x⁻¹ ∈ S
  divp : ∀ x ∈ S, ι x = 0 → x / (p : Ω) ∈ S
  sep : ∀ x ∈ S, x ≠ 0 → ∃ n : ℕ, x / (p : Ω) ^ n ∈ S ∧ ι (x / (p : Ω) ^ n) ≠ 0
  base : ∀ b ∈ B, ∃ x ∈ S, ι x = b

instance instPreorderPartialCohenSubring : Preorder (PartialCohenSubring p Ω κ B) where
  le a b := a.S ≤ b.S ∧ ∀ x ∈ a.S, b.ι x = a.ι x
  le_refl a := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1, fun x hx => (hbc.2 x (hab.1 hx)).trans (hab.2 x hx)⟩

variable {p Ω κ B}

def PartialCohenSubring.toRingHom (a : PartialCohenSubring p Ω κ B) : a.S →+* κ where
  toFun x := a.ι x
  map_one' := a.one
  map_mul' x y := a.mul x x.2 y y.2
  map_zero' := by
    have h := a.add 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    exact (left_eq_add.1 h).symm ▸ rfl
  map_add' x y := a.add x x.2 y y.2

theorem PartialCohenSubring.toRingHom_apply (a : PartialCohenSubring p Ω κ B) (x : a.S) : a.toRingHom x = a.ι x := rfl

theorem PartialCohenSubring.residueMap_zero (a : PartialCohenSubring p Ω κ B) : a.ι 0 = 0 := a.toRingHom.map_zero

theorem PartialCohenSubring.ne_zero_of_residueMap_ne_zero (a : PartialCohenSubring p Ω κ B) {x : Ω} (h : a.ι x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h a.residueMap_zero

theorem PartialCohenSubring.isUnit_of_residueMap_ne_zero (a : PartialCohenSubring p Ω κ B) {x : Ω} (hx : x ∈ a.S) (h : a.ι x ≠ 0) :
    IsUnit (⟨x, hx⟩ : a.S) :=
  IsUnit.of_mul_eq_one ⟨x⁻¹, a.inv x hx h⟩ (Subtype.ext (mul_inv_cancel₀ (a.ne_zero_of_residueMap_ne_zero h)))

theorem PartialCohenSubring.irreducible_natCast_prime [Fact p.Prime] [CharP κ p] [CharZero Ω] (a : PartialCohenSubring p Ω κ B) :
    Irreducible ((p : ℕ) : a.S) := by
  have hp0 : ((p : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hrp : a.toRingHom ((p : ℕ) : a.S) = 0 := by rw [map_natCast, CharP.cast_eq_zero κ p]
  refine ⟨fun h => ?_, fun x y hxy => ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_right_inv
    have := congrArg a.toRingHom hv
    rw [map_mul, hrp, zero_mul, map_one] at this
    exact zero_ne_one this
  · have h0 : a.toRingHom x * a.toRingHom y = 0 := by rw [← map_mul, ← hxy, hrp]
    have key : ∀ x y : a.S, ((p : ℕ) : a.S) = x * y → a.toRingHom x = 0 → IsUnit y := by
      intro x y hxy hx
      have hxp : (x : Ω) / p ∈ a.S := a.divp x x.2 hx
      have h1 : ((p : ℕ) : Ω) * 1 = (p : Ω) * ((x : Ω) / p * y) := by
        rw [mul_one]; have := congrArg (Subtype.val) hxy
        simp only [Subring.coe_mul, SubringClass.coe_natCast] at this
        rw [this]; field_simp
      have h2 := mul_left_cancel₀ hp0 h1
      exact IsUnit.of_mul_eq_one_right (⟨(x : Ω) / p, hxp⟩ : a.S) (Subtype.ext h2.symm)
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inr (key x y hxy h)
    · exact Or.inl (key y x (by rw [hxy, mul_comm]) h)

theorem PartialCohenSubring.isDiscreteValuationRing_subring [Fact p.Prime] [CharP κ p] [CharZero Ω] (a : PartialCohenSubring p Ω κ B) :
    IsDiscreteValuationRing a.S := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨((p : ℕ) : a.S), a.irreducible_natCast_prime, fun {x} hx => ?_⟩
  have hx0 : (x : Ω) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨n, hn, hι⟩ := a.sep x x.2 hx0
  refine ⟨n, (a.isUnit_of_residueMap_ne_zero hn hι).unit, Subtype.ext ?_⟩
  have hp0 : ((p : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [IsUnit.unit_spec, Subring.coe_mul, Subring.coe_pow, SubringClass.coe_natCast]
  field_simp

theorem PartialCohenSubring.toRingHom_eq_zero_iff [Fact p.Prime] [CharP κ p] [CharZero Ω] (a : PartialCohenSubring p Ω κ B) (y : a.S) :
    a.toRingHom y = 0 ↔ y ∈ Ideal.span {((p : ℕ) : a.S)} := by
  have hp0 : ((p : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Ideal.mem_span_singleton']
  constructor
  · intro h
    refine ⟨⟨(y : Ω) / p, a.divp y y.2 h⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, SubringClass.coe_natCast]
    field_simp
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero κ p, mul_zero]

def PartialCohenSubring.residueSubfield [CharZero Ω] (a : PartialCohenSubring p Ω κ B) : Subfield κ :=
  { a.toRingHom.range with
    inv_mem' := by
      intro z hz
      obtain ⟨x, rfl⟩ := RingHom.mem_range.1 hz
      by_cases h : a.toRingHom x = 0
      · rw [h, inv_zero (G₀ := κ)]; exact RingHom.mem_range.2 ⟨0, map_zero _⟩
      · refine RingHom.mem_range.2 ⟨⟨(x : Ω)⁻¹, a.inv x x.2 h⟩, ?_⟩
        refine eq_inv_of_mul_eq_one_right (a := a.toRingHom x) ?_
        rw [← map_mul]
        have : x * (⟨(x : Ω)⁻¹, a.inv x x.2 h⟩ : a.S) = 1 :=
          Subtype.ext (mul_inv_cancel₀ (a.ne_zero_of_residueMap_ne_zero h))
        rw [this, map_one] }

theorem PartialCohenSubring.mem_residueSubfield [CharZero Ω] (a : PartialCohenSubring p Ω κ B) (z : κ) : z ∈ a.residueSubfield ↔ ∃ x : a.S, a.toRingHom x = z :=
  RingHom.mem_range

section

variable (c : Set (PartialCohenSubring p Ω κ B)) (hc : IsChain (· ≤ ·) c)

include hc in
theorem exists_mem_ge_of_mem_chain {a b : PartialCohenSubring p Ω κ B} (ha : a ∈ c) (hb : b ∈ c) :
    ∃ d ∈ c, a ≤ d ∧ b ≤ d := by
  rcases hc.total ha hb with h | h
  · exact ⟨b, hb, h, le_rfl⟩
  · exact ⟨a, ha, le_rfl, h⟩

noncomputable def chainUpperBound (a0 : PartialCohenSubring p Ω κ B) (ha0 : a0 ∈ c) : PartialCohenSubring p Ω κ B := by
  classical
  let S : Subring Ω :=
    { carrier := {x | ∃ a ∈ c, x ∈ a.S}
      mul_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
        obtain ⟨d, hd, had, hbd⟩ := exists_mem_ge_of_mem_chain c hc ha hb
        exact ⟨d, hd, mul_mem (had.1 hx) (hbd.1 hy)⟩
      one_mem' := ⟨a0, ha0, one_mem _⟩
      add_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
        obtain ⟨d, hd, had, hbd⟩ := exists_mem_ge_of_mem_chain c hc ha hb
        exact ⟨d, hd, add_mem (had.1 hx) (hbd.1 hy)⟩
      zero_mem' := ⟨a0, ha0, zero_mem _⟩
      neg_mem' := by
        rintro x ⟨a, ha, hx⟩
        exact ⟨a, ha, neg_mem hx⟩ }
  let ι : Ω → κ := fun x => if h : ∃ a ∈ c, x ∈ a.S then (Classical.choose h).ι x else 0
  have key : ∀ a ∈ c, ∀ x ∈ a.S, ι x = a.ι x := by
    intro a ha x hx
    have h : ∃ a ∈ c, x ∈ a.S := ⟨a, ha, hx⟩
    simp only [ι, dif_pos h]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    rcases hc.total h1 ha with h3 | h3
    · exact (h3.2 x h2).symm
    · exact h3.2 x hx
  exact
    { S := S
      ι := ι
      one := by rw [key a0 ha0 1 (one_mem _), a0.one]
      add := by
        rintro x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩
        obtain ⟨d, hd, had, hbd⟩ := exists_mem_ge_of_mem_chain c hc ha hb
        rw [key d hd _ (add_mem (had.1 hx) (hbd.1 hy)), key d hd x (had.1 hx), key d hd y (hbd.1 hy),
          d.add x (had.1 hx) y (hbd.1 hy)]
      mul := by
        rintro x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩
        obtain ⟨d, hd, had, hbd⟩ := exists_mem_ge_of_mem_chain c hc ha hb
        rw [key d hd _ (mul_mem (had.1 hx) (hbd.1 hy)), key d hd x (had.1 hx), key d hd y (hbd.1 hy),
          d.mul x (had.1 hx) y (hbd.1 hy)]
      inv := by
        rintro x ⟨a, ha, hx⟩ h
        rw [key a ha x hx] at h
        exact ⟨a, ha, a.inv x hx h⟩
      divp := by
        rintro x ⟨a, ha, hx⟩ h
        rw [key a ha x hx] at h
        exact ⟨a, ha, a.divp x hx h⟩
      sep := by
        rintro x ⟨a, ha, hx⟩ h
        obtain ⟨n, hn, hι⟩ := a.sep x hx h
        exact ⟨n, ⟨a, ha, hn⟩, by rw [key a ha _ hn]; exact hι⟩
      base := by
        intro b hb
        obtain ⟨x, hx, hxb⟩ := a0.base b hb
        exact ⟨x, ⟨a0, ha0, hx⟩, by rw [key a0 ha0 x hx, hxb]⟩ }

theorem le_chainUpperBound (a0 : PartialCohenSubring p Ω κ B) (ha0 : a0 ∈ c) {a : PartialCohenSubring p Ω κ B} (ha : a ∈ c) :
    a ≤ chainUpperBound c hc a0 ha0 := by
  classical
  refine ⟨fun x hx => ⟨a, ha, hx⟩, fun x hx => ?_⟩
  have h : ∃ a ∈ c, x ∈ a.S := ⟨a, ha, hx⟩
  show (if h : ∃ a ∈ c, x ∈ a.S then (Classical.choose h).ι x else 0) = a.ι x
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  rcases hc.total h1 ha with h3 | h3
  · exact (h3.2 x h2).symm
  · exact h3.2 x hx

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing
