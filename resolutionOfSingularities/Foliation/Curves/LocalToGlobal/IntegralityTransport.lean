import Foliation.Curves.LocalToGlobal.LocalToGlobalMissingLinks

universe u

namespace Foliation.Curves.LocalToGlobal

open Compat.Torification GlobalStep

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

theorem isIntegral_iff_of_embedding {L : Type u} [Field L] (φ : K →+* L) (v : L →+* E) (hv : Function.Injective v)
    (ι : K →ₐ[k] E) (hvφ : ∀ a, v (φ a) = ι a) (A₀ : Subalgebra k K) (x : L) :
    (∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ A₀) ∧ p.eval₂ φ x = 0) ↔
      IsIntegral (A₀.map ι) (v x) := by
  let eA := A₀.equivMapOfInjective ι ι.toRingHom.injective
  have heA : ∀ a : A₀, ((eA a : A₀.map ι) : E) = ι a := fun a => rfl
  have hvφ' : v.comp φ = (ι : K →+* E) := RingHom.ext hvφ
  constructor
  · rintro ⟨p, hm, hc, h0⟩
    have hl : p ∈ Polynomial.lifts (algebraMap A₀ K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
    refine ⟨q.map (eA : A₀ →+* A₀.map ι), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap (A₀.map ι) E).comp (eA : A₀ →+* A₀.map ι) =
        (ι : K →+* E).comp (algebraMap A₀ K) := by
      ext a; exact heA a
    rw [h1, ← Polynomial.eval₂_map, hq]
    have h2 := congrArg v h0
    rw [Polynomial.hom_eval₂, map_zero, hvφ'] at h2
    exact h2
  · rintro ⟨q, hqm, hq0⟩
    refine ⟨(q.map (eA.symm : A₀.map ι →+* A₀)).map (algebraMap A₀ K), (hqm.map _).map _, ?_, ?_⟩
    · intro j; rw [Polynomial.coeff_map]; exact Subtype.prop _
    · apply hv
      rw [Polynomial.hom_eval₂, map_zero, hvφ', Polynomial.eval₂_map, Polynomial.eval₂_map]
      have h1 : (((ι : K →+* E).comp (algebraMap A₀ K)).comp (eA.symm : A₀.map ι →+* A₀)) =
          algebraMap (A₀.map ι) E := by
        ext y
        show ι ((eA.symm y : A₀) : K) = (y : E)
        rw [← heA, AlgEquiv.apply_symm_apply]
      rw [h1]; exact hq0

theorem exists_monic_intermediateField_iff (F : IntermediateField k E) (PL : Set F) (PE : Set E)
    (hP : ∀ z : F, z ∈ PL ↔ (z : E) ∈ PE) (hPE : PE ⊆ F) (y : F) :
    (∃ p : Polynomial F, p.Monic ∧ (∀ j, p.coeff j ∈ PL) ∧ p.eval y = 0) ↔
      (∃ p : Polynomial E, p.Monic ∧ (∀ j, p.coeff j ∈ PE) ∧ p.eval (y : E) = 0) := by
  constructor
  · rintro ⟨p, hm, hc, h0⟩
    refine ⟨p.map F.val.toRingHom, hm.map _, fun j => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (hP _).1 (hc j)
    · change (p.map F.val.toRingHom).eval (F.val.toRingHom y) = 0
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
  · rintro ⟨p, hm, hc, h0⟩
    have hl : p ∈ Polynomial.lifts F.val.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨_, hPE (hc n)⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
    refine ⟨q, hqm, fun j => ?_, ?_⟩
    · rw [hP]
      have := hc j
      rw [← hq, Polynomial.coeff_map] at this
      exact this
    · apply Subtype.val_injective
      have : F.val.toRingHom (q.eval y) = (q.map F.val.toRingHom).eval (F.val.toRingHom y) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [hq] at this
      change F.val.toRingHom (q.eval y) = F.val.toRingHom 0
      rw [this, map_zero]; exact h0

open Classical in

theorem mem_adjoin_finset_intermediateField_iff (F : IntermediateField k E) (Co : Finset E) (hCo : (Co : Set E) ⊆ F) (z : F) :
    z ∈ Algebra.adjoin k ((Co.subtype (· ∈ F) : Finset F) : Set F) ↔ (z : E) ∈ Algebra.adjoin k (Co : Set E) := by
  have himg : (F.val : F →ₐ[k] E) '' ((Co.subtype (· ∈ F) : Finset F) : Set F) = (Co : Set E) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact Finset.mem_subtype.1 hy
    · intro hx; exact ⟨⟨x, hCo hx⟩, Finset.mem_subtype.2 hx, rfl⟩
  rw [← himg, ← AlgHom.map_adjoin]
  constructor
  · intro h; exact ⟨z, h, rfl⟩
  · rintro ⟨y, hy, hyz⟩
    have : y = z := Subtype.val_injective hyz
    rwa [← this]

end Foliation.Curves.LocalToGlobal
