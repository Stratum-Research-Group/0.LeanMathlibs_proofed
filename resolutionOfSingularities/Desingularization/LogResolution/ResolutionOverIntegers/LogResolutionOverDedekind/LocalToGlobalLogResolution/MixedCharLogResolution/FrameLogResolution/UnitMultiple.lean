import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupPointLiesOverBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

section
variable {A B : Type u} [CommRing A] [CommRing B]

def IsUnitMultipleOf (x y : A) : Prop := ∃ u v : A, u * v = 1 ∧ x = y * u

theorem isUnitMultipleOf_refl (x : A) : IsUnitMultipleOf x x := ⟨1, 1, mul_one 1, (mul_one x).symm⟩

theorem isUnitMultipleOf_mul {x y x' y' : A} (h : IsUnitMultipleOf x y) (h' : IsUnitMultipleOf x' y') : IsUnitMultipleOf (x * x') (y * y') := by
  obtain ⟨u, v, huv, rfl⟩ := h
  obtain ⟨u', v', huv', rfl⟩ := h'
  exact ⟨u * u', v * v', by linear_combination u' * v' * huv + huv', by ring⟩

theorem isUnitMultipleOf_symm {x y : A} (h : IsUnitMultipleOf x y) : IsUnitMultipleOf y x := by
  obtain ⟨u, v, huv, rfl⟩ := h
  exact ⟨v, u, by rw [mul_comm]; exact huv, by rw [mul_assoc, huv, mul_one]⟩

theorem span_range_eq_of_isUnitMultipleOf {n : ℕ} (v w : Fin n → A) (h : ∀ i, IsUnitMultipleOf (v i) (w i)) :
    Ideal.span (Set.range v) = Ideal.span (Set.range w) := by
  have key : ∀ (v w : Fin n → A), (∀ i, IsUnitMultipleOf (v i) (w i)) →
      Ideal.span (Set.range v) ≤ Ideal.span (Set.range w) := by
    intro v w h
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, -, -, hu⟩ := h i
    rw [hu]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  exact le_antisymm (key v w h) (key w v fun i => isUnitMultipleOf_symm (h i))

theorem isPartOfRegularSystemOfParameters_of_ringEquiv [IsLocalRing A] [IsLocalRing B] (e : B ≃+* A) {m : ℕ} (s : Fin m → B)
    (hs : IsPartOfRegularSystemOfParameters B s) (s' : Fin m → A) (hs' : ∀ i, IsUnitMultipleOf (s' i) (e (s i))) : IsPartOfRegularSystemOfParameters A s' := by
  obtain ⟨n, t, hspan, hdim⟩ := hs
  refine ⟨n, fun j => e (t j), ?_, ?_⟩
  · rw [span_range_eq_of_isUnitMultipleOf _ (fun i => e (Fin.append s t i)) (fun i => ?_)]
    · rw [show (fun i => e (Fin.append s t i)) = (e : B →+* A) ∘ Fin.append s t from rfl, Set.range_comp,
        ← Ideal.map_span, hspan]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]; exact hs' i
      · simp only [Fin.append_right]; exact isUnitMultipleOf_refl _
  · rw [hdim]
    exact ringKrullDim_eq_of_ringEquiv e

theorem isUnitMultipleOf_prod_pow {r : ℕ} (v w : Fin r → A) (h : ∀ l, IsUnitMultipleOf (v l) (w l)) (γ : Fin r → ℕ) :
    IsUnitMultipleOf (∏ l, v l ^ γ l) (∏ l, w l ^ γ l) := by
  have : ∀ s : Finset (Fin r), IsUnitMultipleOf (∏ l ∈ s, v l ^ γ l) (∏ l ∈ s, w l ^ γ l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isUnitMultipleOf_refl (1 : A)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine isUnitMultipleOf_mul ?_ ih
      induction γ a with
      | zero => simpa using isUnitMultipleOf_refl (1 : A)
      | succ n ihn => rw [pow_succ, pow_succ]; exact isUnitMultipleOf_mul ihn (h a)
  exact this _

theorem span_singleton_eq_of_bijective {A' : Type u} [CommSemiring A'] (φ : A' →+* B) (hφ : Function.Bijective φ) {a b : B}
    (h : Ideal.span {a} = Ideal.span {b}) {a' b' : A'} (ha : IsUnitMultipleOf (φ a') a) (hb : IsUnitMultipleOf (φ b') b) :
    Ideal.span {a'} = Ideal.span {b'} := by
  have key : ∀ x y : A', Ideal.span {φ x} ≤ Ideal.span {φ y} → Ideal.span {x} ≤ Ideal.span {y} := by
    intro x y hle
    rw [Ideal.span_singleton_le_span_singleton] at hle ⊢
    obtain ⟨d, hd⟩ := hle
    obtain ⟨d', rfl⟩ := hφ.2 d
    exact ⟨d', hφ.1 (by rw [map_mul]; exact hd)⟩
  obtain ⟨u, v, huv, hu⟩ := ha
  obtain ⟨u', v', huv', hu'⟩ := hb
  have h1 : Ideal.span {φ a'} = Ideal.span {φ b'} := by
    rw [hu, hu', Ideal.span_singleton_mul_right_unit (IsUnit.of_mul_eq_one v huv),
      Ideal.span_singleton_mul_right_unit (IsUnit.of_mul_eq_one v' huv'), h]
  exact le_antisymm (key _ _ h1.le) (key _ _ h1.ge)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates
