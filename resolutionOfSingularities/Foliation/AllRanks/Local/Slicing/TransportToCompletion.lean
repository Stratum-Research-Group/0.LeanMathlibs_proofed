import Foliation.AllRanks.Local.Slicing.Statements
import Foliation.AllRanks.Local.Slicing.LiftedChart

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Polynomial

section Frac

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E] {Rb : Type u} [CommRing Rb] [IsDomain Rb]
  [Algebra k Rb] {R'E : Subalgebra k E} (ι : R'E →ₐ[k] Rb)

theorem exists_preimage_of_mul_eq (hι : Function.Injective ι) {T : Subalgebra k Rb}
    (hT : ∀ r : Rb, (∃ z, ι z = r) ↔ IsAlgebraic T r) (a b : R'E) (r : Rb) (hb : b ≠ 0)
    (h : ι a = ι b * r) : ∃ z : R'E, ι z = r ∧ z * b = a := by
  have hb' : ι b ≠ 0 := fun h0 => hb (hι (h0.trans (_root_.map_zero ι).symm))
  have h1 : IsAlgebraic T (ι b) := (hT _).1 ⟨b, rfl⟩
  have h2 : IsAlgebraic T (ι b * r) := h ▸ (hT _).1 ⟨a, rfl⟩
  obtain ⟨z, hz⟩ := (hT r).2 (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hb') h1 h2)
  refine ⟨z, hz, hι ?_⟩
  rw [_root_.map_mul, hz, h, mul_comm]

theorem exists_unit_preimage_of_mul_eq (hι : Function.Injective ι) {T : Subalgebra k Rb}
    (hT : ∀ r : Rb, (∃ z, ι z = r) ↔ IsAlgebraic T r) (a b : R'E) (w : Rb) (hw : IsUnit w) (hb : b ≠ 0)
    (h : ι a = ι b * w) : ∃ z : R'E, IsUnit z ∧ ι z = w ∧ z * b = a := by
  obtain ⟨z, hz, hzb⟩ := exists_preimage_of_mul_eq ι hι hT a b w hb h
  have hb' : ι b ≠ 0 := fun h0 => hb (hι (h0.trans (_root_.map_zero ι).symm))
  have ha : a ≠ 0 := by
    rintro rfl
    rw [_root_.map_zero] at h
    exact hb' ((mul_eq_zero.1 h.symm).resolve_right hw.ne_zero)
  obtain ⟨z', hz', -⟩ := exists_preimage_of_mul_eq ι hι hT b a (↑hw.unit⁻¹) ha (by
    rw [h, mul_assoc, IsUnit.mul_val_inv, mul_one])
  refine ⟨z, IsUnit.of_mul_eq_one (b := z') (hι ?_), hz, hzb⟩
  rw [_root_.map_mul, hz, hz', IsUnit.mul_val_inv, _root_.map_one]

variable {Fb : Type u} [Field Fb] [Algebra Rb Fb] [IsFractionRing Rb Fb]

def IsFractionImageUnder (w : E) (x : Fb) : Prop :=
  ∃ a b : R'E, (b : E) ≠ 0 ∧ w = (a : E) / b ∧ algebraMap Rb Fb (ι a) = algebraMap Rb Fb (ι b) * x

theorem algebraMap_comp_injective (hι : Function.Injective ι) : Function.Injective ((algebraMap Rb Fb).comp ι.toRingHom) :=
  (IsFractionRing.injective Rb Fb).comp hι

noncomputable def fractionRingToAmbient : FractionRing R'E →+* E :=
  IsFractionRing.lift (g := (R'E.val : R'E →ₐ[k] E).toRingHom) Subtype.val_injective

noncomputable def fractionRingToExtendedFraction (hι : Function.Injective ι) : FractionRing R'E →+* Fb :=
  IsFractionRing.lift (algebraMap_comp_injective ι hι)

theorem isFractionImageUnder_iff (hι : Function.Injective ι) (w : E) (x : Fb) :
    IsFractionImageUnder ι w x ↔ ∃ f : FractionRing R'E, fractionRingToAmbient (R'E := R'E) f = w ∧ fractionRingToExtendedFraction ι hι f = x := by
  constructor
  · rintro ⟨a, b, hb, rfl, hx⟩
    have hb0 : b ≠ 0 := fun h => hb (by rw [h]; rfl)
    have hbm : b ∈ nonZeroDivisors R'E := mem_nonZeroDivisors_of_ne_zero hb0
    refine ⟨IsLocalization.mk' _ a ⟨b, hbm⟩, ?_, ?_⟩
    · exact IsFractionRing.lift_mk' _ _ _
    · rw [fractionRingToExtendedFraction, IsFractionRing.lift_mk']
      have hbF : algebraMap Rb Fb (ι b) ≠ 0 := fun h => hb0 (algebraMap_comp_injective ι hι (h.trans (_root_.map_zero _).symm))
      show algebraMap Rb Fb (ι a) / algebraMap Rb Fb (ι b) = x
      rw [hx, mul_div_cancel_left₀ _ hbF]
  · rintro ⟨f, rfl, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R'E) f
    have hs0 : (s : R'E) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have hsE : ((s : R'E) : E) ≠ 0 := fun h => hs0 (Subtype.ext h)
    have hbF : algebraMap Rb Fb (ι s) ≠ 0 := fun h => hs0 (algebraMap_comp_injective ι hι (h.trans (_root_.map_zero _).symm))
    refine ⟨a, s, hsE, ?_, ?_⟩
    · exact IsFractionRing.lift_mk' _ _ _
    · rw [fractionRingToExtendedFraction, IsFractionRing.lift_mk']
      show _ = algebraMap Rb Fb (ι s) * (algebraMap Rb Fb (ι a) / algebraMap Rb Fb (ι s))
      rw [mul_div_cancel₀ _ hbF]

variable {ι}

theorem isFractionImageUnder_coe (z : R'E) : IsFractionImageUnder (Fb := Fb) ι z (algebraMap Rb Fb (ι z)) :=
  ⟨z, 1, by simp, by simp, by simp⟩

theorem isFractionImageUnder_unique (hι : Function.Injective ι) {w : E} {x x' : Fb} (h : IsFractionImageUnder ι w x) (h' : IsFractionImageUnder ι w x') : x = x' := by
  obtain ⟨f, hf, rfl⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  obtain ⟨f', hf', rfl⟩ := (isFractionImageUnder_iff ι hι w x').1 h'
  rw [(fractionRingToAmbient (R'E := R'E)).injective (hf.trans hf'.symm)]

theorem isFractionImageUnder_inj (hι : Function.Injective ι) {w w' : E} {x : Fb} (h : IsFractionImageUnder ι w x) (h' : IsFractionImageUnder ι w' x) : w = w' := by
  obtain ⟨f, rfl, hf⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  obtain ⟨f', rfl, hf'⟩ := (isFractionImageUnder_iff ι hι w' x).1 h'
  rw [(fractionRingToExtendedFraction ι hι).injective (hf.trans hf'.symm)]

theorem isFractionImageUnder_mul (hι : Function.Injective ι) {w w' : E} {x x' : Fb} (h : IsFractionImageUnder ι w x) (h' : IsFractionImageUnder ι w' x') :
    IsFractionImageUnder ι (w * w') (x * x') := by
  obtain ⟨f, rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  obtain ⟨f', rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w' x').1 h'
  exact (isFractionImageUnder_iff ι hι _ _).2 ⟨f * f', _root_.map_mul _ _ _, _root_.map_mul _ _ _⟩

theorem isFractionImageUnder_add (hι : Function.Injective ι) {w w' : E} {x x' : Fb} (h : IsFractionImageUnder ι w x) (h' : IsFractionImageUnder ι w' x') :
    IsFractionImageUnder ι (w + w') (x + x') := by
  obtain ⟨f, rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  obtain ⟨f', rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w' x').1 h'
  exact (isFractionImageUnder_iff ι hι _ _).2 ⟨f + f', RingHom.map_add _ _ _, RingHom.map_add _ _ _⟩

theorem isFractionImageUnder_sub (hι : Function.Injective ι) {w w' : E} {x x' : Fb} (h : IsFractionImageUnder ι w x) (h' : IsFractionImageUnder ι w' x') :
    IsFractionImageUnder ι (w - w') (x - x') := by
  obtain ⟨f, rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  obtain ⟨f', rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w' x').1 h'
  exact (isFractionImageUnder_iff ι hι _ _).2 ⟨f - f', RingHom.map_sub _ _ _, RingHom.map_sub _ _ _⟩

theorem isFractionImageUnder_div (hι : Function.Injective ι) {w w' : E} {x x' : Fb} (h : IsFractionImageUnder ι w x) (h' : IsFractionImageUnder ι w' x') :
    IsFractionImageUnder ι (w / w') (x / x') := by
  obtain ⟨f, rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  obtain ⟨f', rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w' x').1 h'
  exact (isFractionImageUnder_iff ι hι _ _).2 ⟨f / f', map_div₀ _ _ _, map_div₀ _ _ _⟩

theorem isFractionImageUnder_inv (hι : Function.Injective ι) {w : E} {x : Fb} (h : IsFractionImageUnder ι w x) : IsFractionImageUnder ι w⁻¹ x⁻¹ := by
  obtain ⟨f, rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  exact (isFractionImageUnder_iff ι hι _ _).2 ⟨f⁻¹, map_inv₀ _ _, map_inv₀ _ _⟩

theorem isFractionImageUnder_pow (hι : Function.Injective ι) {w : E} {x : Fb} (h : IsFractionImageUnder ι w x) (n : ℕ) : IsFractionImageUnder ι (w ^ n) (x ^ n) := by
  obtain ⟨f, rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  exact (isFractionImageUnder_iff ι hι _ _).2 ⟨f ^ n, _root_.map_pow _ _ _, _root_.map_pow _ _ _⟩

theorem isFractionImageUnder_zpow (hι : Function.Injective ι) {w : E} {x : Fb} (h : IsFractionImageUnder ι w x) (n : ℤ) : IsFractionImageUnder ι (w ^ n) (x ^ n) := by
  obtain ⟨f, rfl, rfl⟩ := (isFractionImageUnder_iff ι hι w x).1 h
  exact (isFractionImageUnder_iff ι hι _ _).2 ⟨f ^ n, map_zpow₀ _ _ _, map_zpow₀ _ _ _⟩

theorem isFractionImageUnder_one : IsFractionImageUnder (Fb := Fb) ι (1 : E) 1 := by
  simpa using isFractionImageUnder_coe (Fb := Fb) (ι := ι) 1

theorem isFractionImageUnder_zero : IsFractionImageUnder (Fb := Fb) ι (0 : E) 0 := by
  simpa using isFractionImageUnder_coe (Fb := Fb) (ι := ι) 0

theorem isFractionImageUnder_prod (hι : Function.Injective ι) {α : Type*} (s : Finset α) {w : α → E} {x : α → Fb}
    (h : ∀ a ∈ s, IsFractionImageUnder ι (w a) (x a)) : IsFractionImageUnder ι (∏ a ∈ s, w a) (∏ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFractionImageUnder_one (Fb := Fb) (ι := ι)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isFractionImageUnder_mul hι (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isFractionImageUnder_sum (hι : Function.Injective ι) {α : Type*} (s : Finset α) {w : α → E} {x : α → Fb}
    (h : ∀ a ∈ s, IsFractionImageUnder ι (w a) (x a)) : IsFractionImageUnder ι (∑ a ∈ s, w a) (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFractionImageUnder_zero (Fb := Fb) (ι := ι)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isFractionImageUnder_add hι (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isFractionImageUnder_eq_zero_iff (hι : Function.Injective ι) {w : E} {x : Fb} (h : IsFractionImageUnder ι w x) : w = 0 ↔ x = 0 := by
  constructor
  · rintro rfl
    exact isFractionImageUnder_unique hι h isFractionImageUnder_zero
  · rintro rfl
    exact isFractionImageUnder_inj hι h isFractionImageUnder_zero

theorem isFractionImageUnder_eval (hι : Function.Injective ι) {S : Type*} [CommRing S] (σE : S →+* E) (σF : S →+* Fb)
    (hσ : ∀ c, IsFractionImageUnder ι (σE c) (σF c)) (Pl : Polynomial S) {α : E} {x : Fb} (h : IsFractionImageUnder ι α x) :
    IsFractionImageUnder ι ((Pl.map σE).eval α) ((Pl.map σF).eval x) := by
  rw [eval_map, eval_map, eval₂_eq_sum_range, eval₂_eq_sum_range]
  exact isFractionImageUnder_sum hι _ fun i _ => isFractionImageUnder_mul hι (hσ _) (isFractionImageUnder_pow hι h i)

theorem isFractionImageUnder_isRoot_iff (hι : Function.Injective ι) {S : Type*} [CommRing S] (σE : S →+* E) (σF : S →+* Fb)
    (hσ : ∀ c, IsFractionImageUnder ι (σE c) (σF c)) (Pl : Polynomial S) {α : E} {x : Fb} (h : IsFractionImageUnder ι α x) :
    (Pl.map σE).IsRoot α ↔ (Pl.map σF).IsRoot x :=
  isFractionImageUnder_eq_zero_iff hι (isFractionImageUnder_eval hι σE σF hσ Pl h)

theorem exists_mem_of_isFractionImageUnder_algebraMap (hι : Function.Injective ι) {T : Subalgebra k Rb}
    (hT : ∀ r : Rb, (∃ z, ι z = r) ↔ IsAlgebraic T r) {w : E} {r : Rb} (h : IsFractionImageUnder ι w (algebraMap Rb Fb r)) :
    ∃ z : R'E, (z : E) = w ∧ ι z = r := by
  obtain ⟨a, b, hb, rfl, hx⟩ := h
  have hb0 : b ≠ 0 := fun h => hb (by rw [h]; rfl)
  obtain ⟨z, hz, hzb⟩ := exists_preimage_of_mul_eq ι hι hT a b r hb0 (IsFractionRing.injective Rb Fb (by rw [_root_.map_mul, hx]))
  refine ⟨z, ?_, hz⟩
  rw [eq_div_iff hb, ← hzb]
  rfl

theorem exists_isUnit_of_isFractionImageUnder_algebraMap (hι : Function.Injective ι) {T : Subalgebra k Rb}
    (hT : ∀ r : Rb, (∃ z, ι z = r) ↔ IsAlgebraic T r) {w : E} {r : Rb} (hr : IsUnit r)
    (h : IsFractionImageUnder ι w (algebraMap Rb Fb r)) : ∃ z : R'E, IsUnit z ∧ (z : E) = w ∧ ι z = r := by
  obtain ⟨a, b, hb, rfl, hx⟩ := h
  have hb0 : b ≠ 0 := fun h => hb (by rw [h]; rfl)
  obtain ⟨z, hzu, hz, hzb⟩ := exists_unit_preimage_of_mul_eq ι hι hT a b r hr hb0 (IsFractionRing.injective Rb Fb (by rw [_root_.map_mul, hx]))
  refine ⟨z, hzu, ?_, hz⟩
  rw [eq_div_iff hb, ← hzb]
  rfl

end Frac

end

end Foliation.AllRanks.Local.Slicing
