import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_coe_iff {R : Subalgebra Λ K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_mul {R : Subalgebra Λ K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem dominates_trans {R R' R'' : Subalgebra Λ K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Sˣ) : S).2

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra Λ K} (h : IsLocalSubalgebra R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases h a a.2 with h | h
    · exact Or.inl ((isUnitIn_coe_iff a).1 h)
    · exact Or.inr ((isUnitIn_coe_iff (1 - a)).1 (by push_cast; exact h))

theorem exists_isValuationSubalgebra_dominates {R : Subalgebra Λ K} (hR : IsLocalSubalgebra R) : ∃ O, IsValuationSubalgebra O ∧ Dominates O R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  let L : LocalSubring K := ⟨R.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra Λ K := { B.toSubring with algebraMap_mem' := fun r => hle (R.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxR, hxu⟩
  refine ⟨hle hxR, fun hu => hxu ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨x, hxR⟩) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
  exact ⟨hxR, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩

theorem le_localizationAt (A : Subalgebra Λ K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra Λ K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem inv_mem_localizationAt {A : Subalgebra Λ K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem isUnitIn_localizationAt {A : Subalgebra Λ K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt A p b.2, coe_ne_zero_of_not_mem hb, inv_mem_localizationAt hb⟩

theorem not_isUnitIn_of_mem {A : Subalgebra Λ K} {p : Ideal A} (hp : p.IsPrime) {a : A} (ha : a ∈ p) :
    ¬ IsUnitIn (localizationAt A p) (a : K) := by
  rintro ⟨-, h0, hi⟩
  obtain ⟨c, s, hs, e⟩ := (mem_localizationAt_iff hp).1 hi
  apply hs
  have h1 : (c : K) = (a : K)⁻¹ * s := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hs)]
  have : s = a * c := Subtype.ext (by
    show (s : K) = a * c
    rw [h1, ← mul_assoc, mul_inv_cancel₀ h0, one_mul])
  rw [this]; exact p.mul_mem_right _ ha

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
