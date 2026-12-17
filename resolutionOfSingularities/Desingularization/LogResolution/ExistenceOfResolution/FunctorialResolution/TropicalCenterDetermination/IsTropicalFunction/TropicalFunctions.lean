import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.TropicalFunctions
universe u v

section

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction {B : Type u} [CommRing B] {L : Type v} [Field L] (e : B →+* L) (T : B → ENNReal) : Prop where
  map_mul : ∀ a b, T (a * b) = T a + T b
  min_le_map_add : ∀ a b, min (T a) (T b) ≤ T (a + b)
  map_one : T 1 = 0
  eq_top_iff : ∀ a, T a = ⊤ ↔ e a = 0
  exists_mul_eq : ∀ z : L, ∃ a b, e b ≠ 0 ∧ z * e b = e a

section

variable {B : Type u} [CommRing B] {L : Type v} [Field L] {e : B →+* L} {T : B → ENNReal} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction e T)
include hT

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.map_neg (a : B) : T (-a) = T a := by
  have h1 : T (-1) = 0 := by
    have e1 := hT.map_mul (-1) (-1)
    rw [neg_one_mul, neg_neg, hT.map_one] at e1
    exact (add_eq_zero.mp e1.symm).1
  rw [← neg_one_mul, hT.map_mul, h1, zero_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.eq_of_map_sub_eq_zero (a a' : B) (h : e (a - a') = 0) : T a = T a' := by
  have h1 : T (a - a') = ⊤ := (hT.eq_top_iff _).mpr h
  have h2 : T (a' - a) = ⊤ := by rw [← neg_sub, hT.map_neg, h1]
  apply le_antisymm
  · have := hT.min_le_map_add a (a' - a)
    rw [h2, min_top_right, add_sub_cancel] at this
    exact this
  · have := hT.min_le_map_add a' (a - a')
    rw [h1, min_top_right, add_sub_cancel] at this
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.ne_top_of_map_ne_zero {b : B} (hb : e b ≠ 0) : T b ≠ ⊤ := fun h => hb ((hT.eq_top_iff b).mp h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.le_of_mul_eq_of_mul_eq {z : L} {a b a' b' : B} (hb : e b ≠ 0) (h : z * e b = e a) (_hb' : e b' ≠ 0) (h' : z * e b' = e a')
    (hle : T b ≤ T a) : T b' ≤ T a' := by
  have he : e (a * b' - a' * b) = 0 := by
    rw [map_sub, _root_.map_mul, _root_.map_mul, ← h, ← h']; ring
  have hT1 := hT.eq_of_map_sub_eq_zero _ _ he
  rw [hT.map_mul, hT.map_mul] at hT1
  have h3 : T b + T b' ≤ T b + T a' := by
    calc T b + T b' ≤ T a + T b' := add_le_add_left hle _
      _ = T a' + T b := hT1
      _ = T b + T a' := add_comm _ _
  exact (ENNReal.add_le_add_iff_left (hT.ne_top_of_map_ne_zero hb)).mp h3

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.valuationSubring : ValuationSubring L where
  carrier := {z | ∃ a b, e b ≠ 0 ∧ z * e b = e a ∧ T b ≤ T a}
  mul_mem' := by
    rintro z1 z2 ⟨a1, b1, hb1, h1, l1⟩ ⟨a2, b2, hb2, h2, l2⟩
    refine ⟨a1 * a2, b1 * b2, by rw [_root_.map_mul]; exact mul_ne_zero hb1 hb2, ?_, ?_⟩
    · rw [_root_.map_mul, _root_.map_mul, ← h1, ← h2]; ring
    · rw [hT.map_mul, hT.map_mul]; exact add_le_add l1 l2
  one_mem' := ⟨1, 1, by rw [_root_.map_one]; exact one_ne_zero, by rw [one_mul], le_rfl⟩
  add_mem' := by
    rintro z1 z2 ⟨a1, b1, hb1, h1, l1⟩ ⟨a2, b2, hb2, h2, l2⟩
    refine ⟨a1 * b2 + a2 * b1, b1 * b2, by rw [_root_.map_mul]; exact mul_ne_zero hb1 hb2, ?_, ?_⟩
    · rw [map_add, _root_.map_mul, _root_.map_mul, _root_.map_mul, ← h1, ← h2]; ring
    · refine le_trans ?_ (hT.min_le_map_add _ _)
      rw [hT.map_mul, hT.map_mul, hT.map_mul]
      refine le_min ?_ ?_
      · exact add_le_add l1 le_rfl
      · rw [add_comm (T b1)]; exact add_le_add l2 le_rfl
  zero_mem' := ⟨0, 1, by rw [_root_.map_one]; exact one_ne_zero, by rw [zero_mul, map_zero],
    by rw [hT.map_one]; exact bot_le⟩
  neg_mem' := by
    rintro z ⟨a, b, hb, h, l⟩
    exact ⟨-a, b, hb, by rw [_root_.map_neg, ← h]; ring, by rw [hT.map_neg]; exact l⟩
  mem_or_inv_mem' := by
    intro z
    obtain ⟨a, b, hb, h⟩ := hT.exists_mul_eq z
    rcases le_total (T b) (T a) with l | l
    · exact Or.inl ⟨a, b, hb, h, l⟩
    · by_cases hz : z = 0
      · left; exact ⟨0, 1, by rw [_root_.map_one]; exact one_ne_zero, by rw [hz, zero_mul, map_zero],
          by rw [hT.map_one]; exact bot_le⟩
      · right
        have ha : e a ≠ 0 := by rw [← h]; exact mul_ne_zero hz hb
        refine ⟨b, a, ha, ?_, l⟩
        rw [← h, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.mem_valuationSubring_iff {z : L} {a b : B} (hb : e b ≠ 0) (h : z * e b = e a) : z ∈ hT.valuationSubring ↔ T b ≤ T a := by
  constructor
  · rintro ⟨a', b', hb', h', l'⟩
    exact hT.le_of_mul_eq_of_mul_eq hb' h' hb h l'
  · intro l; exact ⟨a, b, hb, h, l⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.isUnit_iff {z : L} {a b : B} (hb : e b ≠ 0) (h : z * e b = e a) (hz : z ∈ hT.valuationSubring) :
    IsUnit (⟨z, hz⟩ : hT.valuationSubring) ↔ T a = T b := by
  have l : T b ≤ T a := (hT.mem_valuationSubring_iff hb h).mp hz
  constructor
  · rintro ⟨u, hu⟩
    have h1 := congrArg (fun t : hT.valuationSubring => (t : L)) u.val_inv
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
    rw [hu] at h1
    change z * (u.inv : L) = 1 at h1
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have ha : e a ≠ 0 := by rw [← h]; exact mul_ne_zero hz0 hb
    have hinv : z⁻¹ ∈ hT.valuationSubring := by
      rw [← eq_inv_of_mul_eq_one_right h1]; exact u.inv.2
    have h2 : z⁻¹ * e a = e b := by rw [← h, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
    exact le_antisymm ((hT.mem_valuationSubring_iff ha h2).mp hinv) l
  · intro hab
    have ha : e a ≠ 0 := by
      intro h0; exact hT.ne_top_of_map_ne_zero hb (hab ▸ (hT.eq_top_iff a).mpr h0)
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h; exact ha h.symm
    have h2 : z⁻¹ * e a = e b := by rw [← h, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
    have hinv : z⁻¹ ∈ hT.valuationSubring := (hT.mem_valuationSubring_iff ha h2).mpr hab.le
    refine ⟨⟨⟨z, hz⟩, ⟨z⁻¹, hinv⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext; show z * z⁻¹ = 1; exact mul_inv_cancel₀ hz0
    · apply Subtype.ext; show z⁻¹ * z = 1; exact inv_mul_cancel₀ hz0

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.TropicalFunctions
