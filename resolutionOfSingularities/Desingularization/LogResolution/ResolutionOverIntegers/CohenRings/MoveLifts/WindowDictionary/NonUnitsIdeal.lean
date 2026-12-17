import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace LiftConstOnBlowupTransfer

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem isUnitIn_of_not_mem_nonUnitsIn {R : Subalgebra k K} {f : K} (h : f ∈ R) (h' : f ∉ nonUnitsIn R) : IsUnitIn R f := by
  by_contra hU; exact h' ⟨h, hU⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem div_mem_nonUnitsIn_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a b : A) (hb : b ∉ p) :
    (a : K) / b ∈ nonUnitsIn (localizationAt A p) ↔ a ∈ p := by
  have hb0 := coe_ne_zero_of_not_mem hb
  have hmem : (a : K) / b ∈ localizationAt A p := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩
  constructor
  · rintro ⟨-, hU⟩
    by_contra ha
    apply hU
    refine ⟨hmem, div_ne_zero (coe_ne_zero_of_not_mem ha) hb0, ?_⟩
    rw [inv_div]
    exact (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).2 ⟨b, a, ha, rfl⟩
  · intro ha
    refine ⟨hmem, fun hU => ?_⟩
    obtain ⟨-, hne, hinv⟩ := hU
    have ha0 : (a : K) ≠ 0 := fun h => hne (by rw [h, zero_div])
    rw [inv_div] at hinv
    obtain ⟨e, f, hf, hef⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).1 hinv
    have h1 : (b : K) * f = e * a := (div_eq_div_iff ha0 (coe_ne_zero_of_not_mem hf)).1 hef
    have h2 : b * f = e * a := Subtype.ext (by exact_mod_cast h1)
    have : b * f ∈ p := by rw [h2]; exact p.mul_mem_left e ha
    rcases hp.mem_or_mem this with h | h
    · exact hb h
    · exact hf h

theorem add_mem_nonUnitsIn {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x y : K} (hx : x ∈ nonUnitsIn (localizationAt A p))
    (hy : y ∈ nonUnitsIn (localizationAt A p)) : x + y ∈ nonUnitsIn (localizationAt A p) := by
  obtain ⟨a, b, hb, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).1 hx.1
  obtain ⟨c, d, hd, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).1 hy.1
  have ha := (div_mem_nonUnitsIn_iff hp a b hb).1 hx
  have hc := (div_mem_nonUnitsIn_iff hp c d hd).1 hy
  have hbd : b * d ∉ p := fun h => (hp.mem_or_mem h).elim hb hd
  have e : (a : K) / b + c / d = ((a * d + c * b : A) : K) / ((b * d : A) : K) := by
    push_cast
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hd)]
    ring
  rw [e]
  exact (div_mem_nonUnitsIn_iff hp _ _ hbd).2 (p.add_mem (p.mul_mem_right d ha) (p.mul_mem_right b hc))

theorem mul_mem_nonUnitsIn {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {r x : K} (hr : r ∈ localizationAt A p)
    (hx : x ∈ nonUnitsIn (localizationAt A p)) : r * x ∈ nonUnitsIn (localizationAt A p) := by
  obtain ⟨e, f, hf, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).1 hr
  obtain ⟨a, b, hb, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).1 hx.1
  have ha := (div_mem_nonUnitsIn_iff hp a b hb).1 hx
  have hfb : f * b ∉ p := fun h => (hp.mem_or_mem h).elim hf hb
  have e' : (e : K) / f * (a / b) = ((e * a : A) : K) / ((f * b : A) : K) := by
    push_cast
    rw [div_mul_div_comm]
  rw [e']
  exact (div_mem_nonUnitsIn_iff hp _ _ hfb).2 (p.mul_mem_left e ha)

def nonUnitsIdeal {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) : Ideal (localizationAt A p) where
  carrier := {x | (x : K) ∈ nonUnitsIn (localizationAt A p)}
  add_mem' := fun hx hy => add_mem_nonUnitsIn hp hx hy
  zero_mem' := ⟨zero_mem _, fun h => h.2.1 rfl⟩
  smul_mem' := fun c x hx => by
    show (c : K) * x ∈ nonUnitsIn (localizationAt A p)
    exact mul_mem_nonUnitsIn hp c.2 hx

theorem mem_nonUnitsIdeal_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (x : localizationAt A p) :
    x ∈ nonUnitsIdeal hp ↔ (x : K) ∈ nonUnitsIn (localizationAt A p) := Iff.rfl

theorem nonUnitsIdeal_isPrime {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) : (nonUnitsIdeal hp).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_nonUnitsIdeal_iff]
    rintro ⟨-, h⟩
    exact h ⟨one_mem _, one_ne_zero, by simp⟩
  · intro x y hxy
    by_contra h
    obtain ⟨hx, hy⟩ := not_or.1 h
    rw [mem_nonUnitsIdeal_iff] at hx hy hxy
    exact hxy.2 (isUnitIn_mul (isUnitIn_of_not_mem_nonUnitsIn x.2 hx) (isUnitIn_of_not_mem_nonUnitsIn y.2 hy))

end

end LiftConstOnBlowupTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
