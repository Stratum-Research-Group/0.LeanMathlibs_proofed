import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.ChainSuprema
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.MaximalLifts
open Polynomial

universe u v

section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p]
  {B : Type v} [CommRing B] [CharP B p] {I : Ideal B} {hI : I ^ 2 = ⊥} {f : K →+* B ⧸ I}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.subfield_eq_top_of_isMax (m : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f) (hm : IsMax m) : m.subfield = ⊤ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ m.subfield := by
    by_contra h
    push_neg at h
    exact hne (eq_top_iff.mpr fun y _ => h y)
  set a : m.subfield := ⟨x ^ p, m.pow_mem_subfield x⟩ with ha
  have hirr : Irreducible (X ^ p - C a : m.subfield[X]) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    apply hx
    have h1 : (b : K) ^ p = x ^ p := congrArg Subtype.val hb
    have h2 : (b : K) = x := (frobenius_inj K p) (by rw [frobenius_def, frobenius_def, h1])
    rw [← h2]
    exact b.2
  have hmon : (X ^ p - C a : m.subfield[X]).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have haev : aeval x (X ^ p - C a : m.subfield[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [sub_eq_zero]
    rfl
  have hint : IsIntegral m.subfield x := ⟨_, hmon, haev⟩
  have hmin : (X ^ p - C a : m.subfield[X]) = minpoly m.subfield x :=
    minpoly.eq_of_irreducible_of_monic hirr haev hmon
  obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective (f x)
  have hβp : m.lift a = β ^ p := by
    rw [ha, m.lift_pow_char x]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusLift, RingHom.comp_apply, ← hβ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusOfQuotient_mk]
  have hev : (minpoly m.subfield x).eval₂ m.lift β = 0 := by
    rw [← hmin, eval₂_sub, eval₂_X_pow, eval₂_C, hβp, sub_self]
  let E := IntermediateField.adjoin m.subfield {x}
  let e := IntermediateField.adjoinRootEquivAdjoin m.subfield hint
  let h : E →+* B := (AdjoinRoot.lift m.lift β hev).comp e.symm.toRingEquiv.toRingHom
  have hi : ∀ l : m.subfield, h (algebraMap m.subfield E l) = m.lift l := fun l => by
    simp only [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  let φ1 : m.subfield[X] →+* B ⧸ I :=
    ((Ideal.Quotient.mk I).comp (AdjoinRoot.lift m.lift β hev)).comp (AdjoinRoot.mk (minpoly m.subfield x))
  let φ2 : m.subfield[X] →+* B ⧸ I :=
    (f.comp ((E.val : E →ₐ[m.subfield] K).toRingHom.comp e.toRingEquiv.toRingHom)).comp
      (AdjoinRoot.mk (minpoly m.subfield x))
  have hφ : φ1 = φ2 := by
    apply Polynomial.ringHom_ext
    · intro l
      simp only [φ1, φ2, RingHom.comp_apply, AdjoinRoot.mk_C, AdjoinRoot.lift_of,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [m.mk_lift l, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes]
      rfl
    · simp only [φ1, φ2, RingHom.comp_apply, AdjoinRoot.mk_X, AdjoinRoot.lift_root,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        IntermediateField.adjoinRootEquivAdjoin_apply_root, IntermediateField.coe_val,
        IntermediateField.AdjoinSimple.coe_gen, hβ]
      have hr : ((e (AdjoinRoot.root (minpoly m.subfield x)) : E) : K) = x := by
        simp only [e, IntermediateField.adjoinRootEquivAdjoin_apply_root,
          IntermediateField.AdjoinSimple.coe_gen]
      rw [hr]
  have hgfE : ∀ w : E, Ideal.Quotient.mk I (h w) = f w := fun w => by
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (e.symm w)
    have h1 := RingHom.congr_fun hφ q
    simp only [φ1, φ2, RingHom.comp_apply, hq, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.apply_symm_apply, IntermediateField.coe_val] at h1
    simpa only [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv] using h1
  have hLE : ∀ y ∈ m.subfield, y ∈ E := fun y hy => E.algebraMap_mem (⟨y, hy⟩ : m.subfield)
  let new : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f :=
    { subfield := E.toSubfield
      pow_mem_subfield := fun c => hLE _ (m.pow_mem_subfield c)
      lift := { toFun := fun y => h ⟨y.1, y.2⟩
                map_one' := h.map_one
                map_mul' := fun y z => h.map_mul ⟨y.1, y.2⟩ ⟨z.1, z.2⟩
                map_zero' := h.map_zero
                map_add' := fun y z => h.map_add ⟨y.1, y.2⟩ ⟨z.1, z.2⟩ }
      lift_pow_char := fun c => by
        show h ⟨c ^ p, _⟩ = _
        rw [show (⟨c ^ p, hLE _ (m.pow_mem_subfield c)⟩ : E) = algebraMap m.subfield E ⟨c ^ p, m.pow_mem_subfield c⟩ from rfl, hi]
        exact m.lift_pow_char c
      mk_lift := fun y => hgfE ⟨y.1, y.2⟩ }
  have hle : m ≤ new := ⟨fun y hy => hLE y hy, fun y => by
    show h ⟨y.1, _⟩ = _
    rw [show (⟨y.1, hLE _ y.2⟩ : E) = algebraMap m.subfield E y from rfl, hi]⟩
  have hxE : x ∈ E := IntermediateField.mem_adjoin_simple_self m.subfield x
  exact hx ((hm hle).1 hxE)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.exists_ringHom_lift (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p] {B : Type v}
    [CommRing B] [CharP B p]
    (I : Ideal B) (hI : I ^ 2 = ⊥) (f : K →+* B ⧸ I) :
    ∃ g : K →+* B, ∀ c, Ideal.Quotient.mk I (g c) = f c := by
  obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.exists_isMax_partialLift (p := p) (K := K) (I := I) (hI := hI) (f := f)
  have hmem : ∀ c : K, c ∈ m.subfield := fun c => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.subfield_eq_top_of_isMax m hm]; exact Subfield.mem_top c
  exact ⟨{ toFun := fun c => m.lift ⟨c, hmem c⟩
           map_one' := m.lift.map_one
           map_mul' := fun a b => m.lift.map_mul ⟨a, hmem a⟩ ⟨b, hmem b⟩
           map_zero' := m.lift.map_zero
           map_add' := fun a b => m.lift.map_add ⟨a, hmem a⟩ ⟨b, hmem b⟩ }, fun c => m.mk_lift _⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.MaximalLifts
