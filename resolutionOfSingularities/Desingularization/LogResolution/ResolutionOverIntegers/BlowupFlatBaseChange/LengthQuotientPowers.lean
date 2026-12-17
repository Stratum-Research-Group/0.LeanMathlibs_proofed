import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.AbhyankarInequality

variable {R : Type*} [CommRing R]

theorem length_quotient_eq_length_map_add {I I' : Ideal R} (h : I ≤ I') :
    Module.length R (R ⧸ I) =
      Module.length R (Submodule.map I.mkQ I') + Module.length R (R ⧸ I') := by
  refine Module.length_eq_add_of_exact (Submodule.map I.mkQ I').subtype (Submodule.factor h)
    Subtype.val_injective (Submodule.factor_surjective h) ?_
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H a =>
    change Submodule.Quotient.mk (p := I') a = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype, Subtype.range_coe]
    constructor
    · intro ha
      exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, hba⟩
      have hab : b - a ∈ I := by
        rw [← Submodule.Quotient.eq]
        exact hba
      have hab' := h hab
      simpa using I'.sub_mem hb hab'

theorem length_quotient_lt_of_lt {I I' : Ideal R} (h : I < I') (hfin : Module.length R (R ⧸ I) ≠ ⊤) :
    Module.length R (R ⧸ I') < Module.length R (R ⧸ I) := by
  have e := length_quotient_eq_length_map_add h.le
  have hne : Submodule.map I.mkQ I' ≠ ⊥ := by
    intro h0
    apply h.not_ge
    intro a ha
    have hm : I.mkQ a ∈ Submodule.map I.mkQ I' := Submodule.mem_map_of_mem ha
    rw [h0, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
    exact hm
  have hpos : 0 < Module.length R (Submodule.map I.mkQ I') := by
    rw [Module.length_pos_iff, Submodule.nontrivial_iff_ne_bot]
    exact hne
  have hfin' : Module.length R (R ⧸ I') ≠ ⊤ := by
    intro ht
    rw [e, ht, add_top] at hfin
    exact hfin rfl
  rw [e, add_comm]
  calc Module.length R (R ⧸ I') = Module.length R (R ⧸ I') + 0 := (add_zero _).symm
    _ < Module.length R (R ⧸ I') + Module.length R (Submodule.map I.mkQ I') :=
      (ENat.add_lt_add_iff_left hfin').2 hpos

theorem length_quotient_sup_span_singleton_pow_le (J : Ideal R) (y : R) (n : ℕ) :
    Module.length R (R ⧸ (J ⊔ Ideal.span {y ^ n})) ≤
      n * Module.length R (R ⧸ (J ⊔ Ideal.span {y})) := by
  induction n with
  | zero =>
    have h : J ⊔ Ideal.span {y ^ 0} = ⊤ := by simp
    have : Subsingleton (R ⧸ (J ⊔ Ideal.span {y ^ 0})) := by
      rw [h]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    simp [Module.length_eq_zero]
  | succ n ih =>
    set I : Ideal R := J ⊔ Ideal.span {y ^ (n + 1)} with hI
    set I' : Ideal R := J ⊔ Ideal.span {y ^ n} with hI'
    have hle : I ≤ I' := sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr
      (Dvd.intro y (pow_succ y n).symm)) J
    have hJI : J ≤ I := le_sup_left
    have hyI : y ^ (n + 1) ∈ I := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    let g0 : R →ₗ[R] R ⧸ I := I.mkQ ∘ₗ LinearMap.mulRight R (y ^ n)
    have hg0 : ∀ r, g0 r ∈ Submodule.map I.mkQ I' := fun r =>
      Submodule.mem_map_of_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ r
        (Ideal.mem_span_singleton_self _)))
    let g : R →ₗ[R] Submodule.map I.mkQ I' := LinearMap.codRestrict _ g0 hg0
    have hker : J ⊔ Ideal.span {y} ≤ LinearMap.ker g := by
      rw [LinearMap.ker_codRestrict]
      refine sup_le (fun a ha => ?_) ?_
      · change I.mkQ (a * y ^ n) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hJI (J.mul_mem_right _ ha)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change I.mkQ (y * y ^ n) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← pow_succ']
        exact hyI
    let f := (J ⊔ Ideal.span {y}).liftQ g hker
    have hf : Function.Surjective f := by
      rintro ⟨z, hz⟩
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨j, hj, b, hb, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨Submodule.Quotient.mk t, Subtype.ext ?_⟩
      change I.mkQ (t * y ^ n) = I.mkQ (j + t * y ^ n)
      rw [map_add, Submodule.mkQ_apply I j, (Submodule.Quotient.mk_eq_zero I).mpr (hJI hj),
        zero_add]
    have h1 := Module.length_le_of_surjective f hf
    rw [length_quotient_eq_length_map_add hle]
    calc Module.length R (Submodule.map I.mkQ I') + Module.length R (R ⧸ I')
        ≤ Module.length R (R ⧸ (J ⊔ Ideal.span {y})) +
            n * Module.length R (R ⧸ (J ⊔ Ideal.span {y})) := add_le_add h1 ih
      _ = ((n + 1 : ℕ) : ℕ∞) * Module.length R (R ⧸ (J ⊔ Ideal.span {y})) := by
        push_cast
        ring

theorem length_quotient_sup_span_pow_le (s : Finset R) (n : ℕ) (J : Ideal R) :
    Module.length R (R ⧸ (J ⊔ Ideal.span ((fun y => y ^ n) '' (s : Set R)))) ≤
      (n : ℕ∞) ^ s.card * Module.length R (R ⧸ (J ⊔ Ideal.span (s : Set R))) := by
  classical
  induction s using Finset.induction_on generalizing J with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    apply le_of_eq
    congr 4
    all_goals norm_num
  | insert a t hat ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Ideal.span_insert,
      Finset.card_insert_of_notMem hat, ← sup_assoc]
    refine (ih (J ⊔ Ideal.span {a ^ n})).trans ?_
    have h2 := length_quotient_sup_span_singleton_pow_le (J ⊔ Ideal.span (t : Set R)) a n
    rw [sup_right_comm] at h2
    rw [pow_succ, mul_assoc, ← sup_assoc, sup_right_comm J (Ideal.span {a})]
    gcongr

end Desingularization.LogResolution.ExistenceOfResolution.AbhyankarInequality
