import Mathlib
namespace Desingularization.FunctorialResolution.FractionSubalgebraMaps.NonZeroDivisors
section

variable {A : Type*} [CommRing A]

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_nonZeroDivisors_of_mul_eq_zero {R : Type*} [CommRing R] {r : R} (h : ∀ x, x * r = 0 → x = 0) : r ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_iff.2 ⟨fun x hx => h x (by rw [mul_comm]; exact hx), h⟩

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.algebraMap_mem_nonZeroDivisors_subalgebra (C : Subalgebra A (FractionRing A)) {s : A} (hs : s ∈ nonZeroDivisors A) :
    algebraMap A C s ∈ nonZeroDivisors C := by
  refine _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_nonZeroDivisors_of_mul_eq_zero fun x hx => ?_
  have hu : IsUnit (algebraMap A (FractionRing A) s) := IsLocalization.map_units _ ⟨s, hs⟩
  have h1 : (x : FractionRing A) * algebraMap A (FractionRing A) s = 0 := by
    have := congrArg (fun y : C => (y : FractionRing A)) hx
    simpa using this
  exact Subtype.ext ((hu.mul_left_eq_zero).1 h1)

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.algebraMap_mem_nonZeroDivisors_localization {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (M : Submonoid R) [IsLocalization M L]
    {r : R} (hr : r ∈ nonZeroDivisors R) : algebraMap R L r ∈ nonZeroDivisors L := by
  refine _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_nonZeroDivisors_of_mul_eq_zero fun x hx => ?_
  obtain ⟨⟨c, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  have h1 : algebraMap R L (c * r) = 0 := by
    rw [map_mul, ← IsLocalization.mk'_spec L c m, mul_assoc, mul_comm (algebraMap R L m), ← mul_assoc]
    simp only at hx
    rw [hx, zero_mul]
  obtain ⟨m', hm'⟩ := (IsLocalization.map_eq_zero_iff M L _).1 h1
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨m', ?_⟩
  rw [← mul_assoc] at hm'
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hr).1 hm'

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.ringEquiv_mem_nonZeroDivisors {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R} (hr : r ∈ nonZeroDivisors R) :
    e r ∈ nonZeroDivisors S := by
  refine _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_nonZeroDivisors_of_mul_eq_zero fun x hx => ?_
  have : e.symm x * r = 0 := by
    apply e.injective; rw [map_mul, e.apply_symm_apply, hx, map_zero]
  have := (mul_right_mem_nonZeroDivisors_eq_zero_iff hr).1 this
  simpa using congrArg e this

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.ringHom_ext_of_eq_on_base (C : Subalgebra A (FractionRing A)) {B : Type*} [CommRing B] (f g : C →+* B)
    (h : ∀ a, f (algebraMap A C a) = g (algebraMap A C a))
    (hn : ∀ s ∈ nonZeroDivisors A, g (algebraMap A C s) ∈ nonZeroDivisors B) : f = g := by
  ext x
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors A) (x : FractionRing A)
  have hC : x * algebraMap A C s = algebraMap A C a := Subtype.ext (by simpa using hx)
  have h1 := congrArg f hC
  have h2 := congrArg g hC
  rw [map_mul, h a, h s] at h1
  rw [map_mul] at h2
  have : (f x - g x) * g (algebraMap A C s) = 0 := by rw [sub_mul, h1, h2, sub_self]
  exact sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff (hn s s.2)).1 this)

section

variable (C C' : Subalgebra A (FractionRing A)) {B : Type*} [CommRing B] (f : C →+* B) (f' : C' →+* B)

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.span_image_le_of_eq_on_base (hff : ∀ a, f (algebraMap A C a) = f' (algebraMap A C' a))
    (hn : ∀ s ∈ nonZeroDivisors A, f (algebraMap A C s) ∈ nonZeroDivisors B)
    (G G' : Set (FractionRing A)) (_hG : G ⊆ C) (hG' : G' ⊆ C')
    (hspan : Submodule.span (Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C')) G =
      Submodule.span (Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C')) G') :
    Ideal.span (f '' {x : C | (x : FractionRing A) ∈ G}) ≤
      Ideal.span (f' '' {x : C' | (x : FractionRing A) ∈ G'}) := by
  classical
  set g : A →+* B := f.comp (algebraMap A C) with hg
  set M : Submonoid B := Submonoid.map g (nonZeroDivisors A)
  have hM : M ≤ nonZeroDivisors B := by
    rintro _ ⟨s, hs, rfl⟩; exact hn s hs
  let L := Localization M
  let lam : B →+* L := algebraMap B L
  have hlam : Function.Injective lam := IsLocalization.injective L hM
  have hu : ∀ s : nonZeroDivisors A, IsUnit ((lam.comp g) s) := fun s =>
    IsLocalization.map_units L (⟨g s, Submonoid.mem_map_of_mem g s.2⟩ : M)
  let Θ : FractionRing A →+* L := IsLocalization.lift (M := nonZeroDivisors A) hu
  have hΘa : ∀ a, Θ (algebraMap A (FractionRing A) a) = lam (g a) := fun a => IsLocalization.lift_eq hu a
  have hΘ : ∀ (D : Subalgebra A (FractionRing A)) (F : D →+* B), (∀ a, F (algebraMap A D a) = g a) →
      ∀ x : D, Θ x = lam (F x) := by
    intro D F hF x
    obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors A) (x : FractionRing A)
    have hD : x * algebraMap A D s = algebraMap A D a := Subtype.ext (by simpa using hx)
    have h1 := congrArg (fun y => lam (F y)) hD
    simp only [map_mul, hF] at h1
    have h2 := congrArg Θ hx
    rw [map_mul, hΘa, hΘa] at h2
    exact (hu s).mul_left_inj.1 (h2.trans h1.symm)
  have hC : ∀ x : C, Θ x = lam (f x) := hΘ C f fun a => rfl
  have hC' : ∀ x : C', Θ x = lam (f' x) := hΘ C' f' fun a => (hff a).symm
  have hadj : ∀ d ∈ Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C'), Θ d ∈ lam.range := by
    intro d hd
    let S' : Subalgebra A (FractionRing A) :=
      { carrier := {x | Θ x ∈ lam.range}
        mul_mem' := fun {a b} ha hb => by
          obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
          exact ⟨p * q, by simp only [map_mul, hp, hq]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := fun {a b} ha hb => by
          obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
          exact ⟨p + q, by simp only [map_add, hp, hq]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun a => ⟨g a, (hΘa a).symm⟩ }
    have hle : Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C') ≤ S' := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact ⟨f ⟨x, hx⟩, (hC ⟨x, hx⟩).symm⟩
      · exact ⟨f' ⟨x, hx⟩, (hC' ⟨x, hx⟩).symm⟩
    exact hle hd
  set I' := Ideal.span (f' '' {x : C' | (x : FractionRing A) ∈ G'})
  have hspan' : ∀ v ∈ Submodule.span (Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C')) G',
      ∃ b ∈ I', Θ v = lam b := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact ⟨f' ⟨x, hG' hx⟩, Ideal.subset_span ⟨⟨x, hG' hx⟩, hx, rfl⟩, hC' ⟨x, hG' hx⟩⟩
    | zero => exact ⟨0, I'.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, hpx⟩ := hx; obtain ⟨q, hq, hqy⟩ := hy
      exact ⟨p + q, I'.add_mem hp hq, by rw [map_add, hpx, hqy, map_add]⟩
    | smul d x _ hx =>
      obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨q, hq⟩ := hadj d d.2
      refine ⟨q * p, I'.mul_mem_left q hp, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hpx, ← hq, map_mul]
  rw [Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hxs : (x : FractionRing A) ∈ Submodule.span (Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C')) G' := by
    rw [← hspan]; exact Submodule.subset_span hx
  obtain ⟨b, hb, hbx⟩ := hspan' _ hxs
  rw [hC x] at hbx
  rw [hlam hbx]
  exact hb

end

section

variable {C : Type*} [CommRing C] (Q : Ideal C) [Q.IsPrime] {B : Type*} [CommRing B] [IsLocalRing B]
  (ψ : Localization.AtPrime Q ≃+* B)

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_maximalIdeal_comp_localization :
    (IsLocalRing.maximalIdeal B).comap ((ψ : Localization.AtPrime Q →+* B).comp
      (algebraMap C (Localization.AtPrime Q))) = Q := by
  rw [← Ideal.comap_comap]
  have : (IsLocalRing.maximalIdeal B).comap (ψ : Localization.AtPrime Q →+* B) =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
    ext t
    simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingEquiv.coe_toRingHom]
    exact not_congr (isUnit_map_iff ψ t)
  rw [this]
  exact Localization.AtPrime.under_maximalIdeal

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.map_regular_system_of_parameters {d : ℕ} (y : Fin d → C)
    (h1 : Ideal.span (Set.range (fun j => algebraMap C (Localization.AtPrime Q) (y j))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q))
    (h2 : ringKrullDim (Localization.AtPrime Q) = d) :
    Ideal.span (Set.range (fun j => ψ (algebraMap C (Localization.AtPrime Q) (y j)))) =
      IsLocalRing.maximalIdeal B ∧ ringKrullDim B = d := by
  refine ⟨?_, ?_⟩
  · have := congrArg (Ideal.map ψ) h1
    rw [Ideal.map_span, IsLocalRing.map_ringEquiv_maximalIdeal] at this
    rw [← this, ← Set.range_comp]
    rfl
  · rw [← h2]; exact (ringKrullDim_eq_of_ringEquiv ψ).symm

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.le_comap_iff_mem_of_map_eq_span_singleton (I : Ideal C) (y : C)
    (hI : I.map (algebraMap C (Localization.AtPrime Q)) = Ideal.span {algebraMap C _ y}) (P : Ideal B) :
    I ≤ P.comap ((ψ : Localization.AtPrime Q →+* B).comp (algebraMap C (Localization.AtPrime Q))) ↔
      ψ (algebraMap C _ y) ∈ P := by
  rw [← Ideal.map_le_iff_le_comap, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem]
  rfl

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.not_isUnit_iff_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (t : R) :
    ¬ IsUnit t ↔ t ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

end

end

end Desingularization.FunctorialResolution.FractionSubalgebraMaps.NonZeroDivisors
