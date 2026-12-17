import Mathlib
open Polynomial TensorProduct

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NoetherNormalization

theorem comp_zero {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (A B : IntermediateField K Ω)
    (H : A.LinearDisjoint B) (π : B →ₗ[K] K) (a0 : A) (b0 : B) {ι ι' : Type*} (s : Finset ι)
    (s' : ι → Finset ι') (a : ι → ι' → A) (b : ι → ι' → B)
    (h : (a0 : Ω) * (b0 : Ω) + ∑ i ∈ s, ∑ j ∈ s' i, (a i j : Ω) * (b i j : Ω) = 0) :
    π b0 • (a0 : Ω) + ∑ i ∈ s, ∑ j ∈ s' i, π (b i j) • (a i j : Ω) = 0 := by
  have hinj := Subalgebra.linearDisjoint_iff_injective.1 (IntermediateField.linearDisjoint_iff'.1 H)
  let t : A.toSubalgebra ⊗[K] B.toSubalgebra :=
    a0 ⊗ₜ b0 + ∑ i ∈ s, ∑ j ∈ s' i, (a i j) ⊗ₜ (b i j)
  have ht : t = 0 := hinj (by
    simp only [t, map_add, map_sum, map_zero]
    exact h)
  let L := TensorProduct.lift ((LinearMap.lsmul K A.toSubalgebra).flip.compl₂ π)
  have h1 := congrArg L ht
  simp only [t, map_add, map_sum, L, TensorProduct.lift.tmul, map_zero] at h1
  have h2 := congrArg (fun x : A.toSubalgebra => (x : Ω)) h1
  simpa using h2

theorem exists_uniformizer {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (v : V) (hv : v ≠ 0) :
    ∃ π : V →ₗ[K] K, π v = 1 := by
  by_contra hc
  push Not at hc
  apply hv
  rw [← Module.forall_dual_apply_eq_zero_iff K v]
  intro φ
  by_contra h0
  exact hc ((φ v)⁻¹ • φ) (by simp [h0])

theorem isAlgebraic_transfer {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] (φ : R →+* S) (hφ : Function.Injective φ) (g : A →+* B)
    (h : ∀ r, algebraMap S B (φ r) = g (algebraMap R A r)) {x : A} (hx : IsAlgebraic R x) :
    IsAlgebraic S (g x) := by
  obtain ⟨p, hp0, hp⟩ := hx
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : (algebraMap S B).comp φ = g.comp (algebraMap R A) := RingHom.ext h
  rw [hc, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp, map_zero]

theorem isIntegral_transfer {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] (φ : R →+* S) (g : A →+* B)
    (h : ∀ r, algebraMap S B (φ r) = g (algebraMap R A r)) {x : A} (hx : IsIntegral R x) :
    IsIntegral S (g x) := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap S B).comp φ = g.comp (algebraMap R A) := RingHom.ext h
  rw [hc, ← Polynomial.hom_eval₂, hp, map_zero]

theorem isIntegral_trans {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (T U : Subalgebra R A)
    (hU : ∀ u ∈ U, IsIntegral T u) {x : A} (hx : IsIntegral U x) : IsIntegral T x := by
  let C := integralClosure T A
  have hx' : IsIntegral C x := by
    have key := isIntegral_transfer (S := C) (B := A)
      { toFun := fun u : U => (⟨(u : A), hU u u.2⟩ : C), map_one' := rfl,
        map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      (RingHom.id A) (fun _ => rfl) hx
    simpa using key
  have hxC : x ∈ (⊥ : Subalgebra C A) := by
    rw [← integralClosure_idem (R := T) (A := A)]
    exact hx'
  obtain ⟨y, rfl⟩ := Algebra.mem_bot.mp hxC
  exact y.2

theorem isIntegral_of_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (U : Subalgebra R A)
    (f : A) (n : ℕ) (a : Fin n → A) (ha : ∀ i, a i ∈ U) (h : f ^ n + ∑ i, a i * f ^ (i : ℕ) = 0) :
    IsIntegral U f := by
  refine ⟨X ^ n + ∑ i : Fin n, C (⟨a i, ha i⟩ : U) * X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  simpa [Polynomial.eval₂_finsetSum] using h

theorem eq_of_isIntegral {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (U : Subalgebra R A)
    (f : A) (hf : IsIntegral U f) :
    ∃ (n : ℕ) (a : Fin n → A), (∀ i, a i ∈ U) ∧ f ^ n + ∑ i, a i * f ^ (i : ℕ) = 0 := by
  obtain ⟨p, hm, hp⟩ := hf
  refine ⟨p.natDegree, fun i => (p.coeff i : A), fun i => (p.coeff i).2, ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree] at hp
  rw [Fin.sum_univ_eq_sum_range (fun i => (p.coeff i : A) * f ^ i), add_comm]
  simpa using hp

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NoetherNormalization
