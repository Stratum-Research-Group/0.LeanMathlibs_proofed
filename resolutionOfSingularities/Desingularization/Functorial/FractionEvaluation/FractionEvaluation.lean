import Mathlib
namespace Desingularization.Functorial.FractionEvaluation

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] (ev : A →+* B)

def IsAdmissibleFraction (z : FractionRing A) (a s : A) : Prop :=
  IsUnit (ev s) ∧ z * algebraMap A (FractionRing A) s = algebraMap A (FractionRing A) a

def IsEvaluable (z : FractionRing A) : Prop := ∃ a s, Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev z a s

open Classical in
noncomputable def evalFraction (z : FractionRing A) : B :=
  if h : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev z then ev h.choose * Ring.inverse (ev h.choose_spec.choose) else 0

theorem eq_mul_ring_inverse {x y c : B} (hx : IsUnit x) (h : y * x = c) : y = c * Ring.inverse x := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel x hx, mul_one]

theorem map_ring_inverse {B' : Type*} [CommRing B'] (φ : B →+* B') {x : B} (hx : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) := by
  have hmul : φ (Ring.inverse x) * φ x = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel x hx, map_one]
  simpa using eq_mul_ring_inverse (hx.map φ) hmul

theorem admissibleFraction_value_eq {z : FractionRing A} {a s a' s' : A} (h : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev z a s) (h' : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev z a' s') :
    ev a * Ring.inverse (ev s) = ev a' * Ring.inverse (ev s') := by
  obtain ⟨hs, hz⟩ := h
  obtain ⟨hs', hz'⟩ := h'
  have key : a * s' = a' * s := by
    apply IsFractionRing.injective A (FractionRing A)
    simp only [map_mul]
    rw [← hz, ← hz']
    ring
  apply eq_mul_ring_inverse hs'
  calc ev a * Ring.inverse (ev s) * ev s' = ev (a * s') * Ring.inverse (ev s) := by
        rw [map_mul]; ring
    _ = ev a' * (ev s * Ring.inverse (ev s)) := by rw [key, map_mul]; ring
    _ = ev a' := by rw [Ring.mul_inverse_cancel _ hs, mul_one]

theorem evalFraction_eq {z : FractionRing A} {a s : A} (h : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev z a s) : Desingularization.Functorial.FractionEvaluation.evalFraction ev z = ev a * Ring.inverse (ev s) := by
  have he : IsEvaluable ev z := ⟨a, s, h⟩
  unfold evalFraction
  rw [dif_pos he]
  exact admissibleFraction_value_eq ev he.choose_spec.choose_spec h

theorem isAdmissibleFraction_algebraMap (a : A) : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev (algebraMap A (FractionRing A) a) a 1 := by
  refine ⟨?_, ?_⟩
  · rw [map_one]; exact isUnit_one
  · rw [map_one, mul_one]

theorem isAdmissibleFraction_add {z w : FractionRing A} {a s b t : A} (h : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev z a s) (h' : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev w b t) :
    Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev (z + w) (a * t + b * s) (s * t) := by
  obtain ⟨hs, hz⟩ := h
  obtain ⟨ht, hw⟩ := h'
  refine ⟨?_, ?_⟩
  · rw [map_mul]; exact hs.mul ht
  · simp only [map_mul, map_add]
    rw [← hz, ← hw]
    ring

theorem isAdmissibleFraction_mul {z w : FractionRing A} {a s b t : A} (h : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev z a s) (h' : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev w b t) :
    Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction ev (z * w) (a * b) (s * t) := by
  obtain ⟨hs, hz⟩ := h
  obtain ⟨ht, hw⟩ := h'
  refine ⟨?_, ?_⟩
  · rw [map_mul]; exact hs.mul ht
  · simp only [map_mul]
    rw [← hz, ← hw]
    ring

theorem evalFraction_algebraMap (a : A) : Desingularization.Functorial.FractionEvaluation.evalFraction ev (algebraMap A (FractionRing A) a) = ev a := by
  rw [evalFraction_eq ev (isAdmissibleFraction_algebraMap ev a), map_one, Ring.inverse_one, mul_one]

theorem evalFraction_add {z w : FractionRing A} (hz : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev z) (hw : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev w) : Desingularization.Functorial.FractionEvaluation.evalFraction ev (z + w) = Desingularization.Functorial.FractionEvaluation.evalFraction ev z + Desingularization.Functorial.FractionEvaluation.evalFraction ev w := by
  obtain ⟨a, s, h⟩ := hz
  obtain ⟨b, t, h'⟩ := hw
  rw [evalFraction_eq ev (isAdmissibleFraction_add ev h h'), evalFraction_eq ev h,
    evalFraction_eq ev h']
  symm
  apply eq_mul_ring_inverse (by rw [map_mul]; exact h.1.mul h'.1)
  have e1 := Ring.inverse_mul_cancel _ h.1
  have e2 := Ring.inverse_mul_cancel _ h'.1
  simp only [map_mul, map_add]
  linear_combination (ev a * ev t) * e1 + (ev b * ev s) * e2

theorem evalFraction_mul {z w : FractionRing A} (hz : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev z) (hw : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev w) : Desingularization.Functorial.FractionEvaluation.evalFraction ev (z * w) = Desingularization.Functorial.FractionEvaluation.evalFraction ev z * Desingularization.Functorial.FractionEvaluation.evalFraction ev w := by
  obtain ⟨a, s, h⟩ := hz
  obtain ⟨b, t, h'⟩ := hw
  rw [evalFraction_eq ev (isAdmissibleFraction_mul ev h h'), evalFraction_eq ev h,
    evalFraction_eq ev h']
  symm
  apply eq_mul_ring_inverse (by rw [map_mul]; exact h.1.mul h'.1)
  have e1 := Ring.inverse_mul_cancel _ h.1
  have e2 := Ring.inverse_mul_cancel _ h'.1
  simp only [map_mul]
  linear_combination (ev a * ev b * Ring.inverse (ev t) * ev t) * e1 + (ev a * ev b) * e2

theorem isEvaluable_algebraMap (a : A) : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev (algebraMap A (FractionRing A) a) := by
  exact ⟨a, 1, isAdmissibleFraction_algebraMap ev a⟩

theorem IsEvaluable.add {z w : FractionRing A} (hz : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev z) (hw : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev w) : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev (z + w) := by
  obtain ⟨a, s, h⟩ := hz
  obtain ⟨b, t, h'⟩ := hw
  exact ⟨_, _, isAdmissibleFraction_add ev h h'⟩

theorem IsEvaluable.mul {z w : FractionRing A} (hz : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev z) (hw : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev w) : Desingularization.Functorial.FractionEvaluation.IsEvaluable ev (z * w) := by
  obtain ⟨a, s, h⟩ := hz
  obtain ⟨b, t, h'⟩ := hw
  exact ⟨_, _, isAdmissibleFraction_mul ev h h'⟩

end Desingularization.Functorial.FractionEvaluation
