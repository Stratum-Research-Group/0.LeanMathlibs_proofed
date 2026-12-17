import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SeparabilityLinearDisjointness
open scoped TensorProduct IntermediateField

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LinearDisjointness

section
variable {k Ω Ω' : Type*} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
  (f : Ω →ₐ[k] Ω')

theorem linearlyDisjoint_of_map (A B : IntermediateField k Ω) (H : (A.map f).LinearDisjoint (B.map f)) :
    A.LinearDisjoint B := by
  let b := Module.Basis.ofVectorSpace k B
  apply IntermediateField.LinearDisjoint.of_basis_right b
  have hb' : LinearIndependent k (IntermediateField.equivMap B f ∘ b) :=
    b.linearIndependent.map' (IntermediateField.equivMap B f).toLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr (IntermediateField.equivMap B f).injective)
  have h1 := H.linearIndependent_right hb'
  rw [linearIndependent_iff'] at h1 ⊢
  intro s g hg i hi
  have hg' : ∑ j ∈ s, (g j : Ω) * (b j : Ω) = 0 := by simpa [Algebra.smul_def] using hg
  have key := h1 s (fun j => IntermediateField.equivMap A f (g j)) (by
    have := congrArg f hg'
    simpa [Algebra.smul_def, IntermediateField.coe_equivMap_apply, map_sum] using this) i hi
  exact (IntermediateField.equivMap A f).injective (key.trans (map_zero _).symm)

theorem algebraicIndependent_map (B : IntermediateField k Ω) {ι : Type*} (y : ι → Ω)
    (hy : AlgebraicIndependent B y) : AlgebraicIndependent (B.map f) (f ∘ y) := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro q hq
  let e := IntermediateField.equivMap B f
  let q0 := MvPolynomial.map (e.symm : B.map f →+* B) q
  have hc : ((f : Ω →+* Ω').comp (algebraMap B Ω)).comp (e.symm : B.map f →+* B) =
      algebraMap (B.map f) Ω' := by
    ext x
    simp only [RingHom.comp_apply]
    have := IntermediateField.coe_equivMap_apply B f (e.symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have h0 : f (MvPolynomial.aeval y q0) = 0 := by
    rw [MvPolynomial.aeval_def]
    change (f : Ω →+* Ω') (MvPolynomial.eval₂ (algebraMap B Ω) y q0) = 0
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hc]
    exact hq
  have h0' : MvPolynomial.aeval y q0 = 0 := f.injective (h0.trans (map_zero _).symm)
  have hq0 : q0 = 0 := hy q0 h0'
  have hid : (e : B →+* B.map f).comp (e.symm : B.map f →+* B) = RingHom.id _ := by
    ext x; simp
  have : q = MvPolynomial.map (e : B →+* B.map f) q0 := by
    simp only [q0, MvPolynomial.map_map, hid, MvPolynomial.map_id]
  rw [this, hq0, map_zero]

theorem isAlgebraic_map (K : IntermediateField k Ω) {a : Ω} (h : IsAlgebraic K a) :
    IsAlgebraic (K.map f) (f a) := by
  obtain ⟨q, hq0, hq⟩ := h
  let e := IntermediateField.equivMap K f
  refine ⟨q.map (e : K →+* K.map f), (Polynomial.map_ne_zero_iff e.injective).mpr hq0, ?_⟩
  have hc : (algebraMap (K.map f) Ω').comp (e : K →+* K.map f) =
      (f : Ω →+* Ω').comp (algebraMap K Ω) := by
    ext x; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
  calc _ = (f : Ω →+* Ω') (Polynomial.eval₂ (algebraMap K Ω) a q) :=
        (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = 0 := by rw [← Polynomial.aeval_def, hq, map_zero]

theorem isSeparable_map (A : IntermediateField k Ω)
    (hsep : ∀ a ∈ A, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω)) :
    ∀ a ∈ A.map f, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω') := by
  intro a' ha' hs
  obtain ⟨a, ha, rfl⟩ := ha'
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hsep a ha (IsSeparable.of_algHom _ f hs))
  refine IntermediateField.mem_bot.mpr ⟨c, ?_⟩
  rw [← hc]
  exact (f.commutes c).symm

theorem separable_iff_linearlyDisjoint_map (p : ℕ) (B : IntermediateField k Ω)
    (hML : ∀ (r : ℕ) (b : Fin r → B), LinearIndependent k b → LinearIndependent k fun i => b i ^ p) :
    ∀ (r : ℕ) (b : Fin r → B.map f), LinearIndependent k b →
      LinearIndependent k fun i => b i ^ p := by
  intro r b' hb'
  let e := IntermediateField.equivMap B f
  have h1 : LinearIndependent k (e.symm ∘ b') :=
    hb'.map' e.symm.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  have h2 := (hML r _ h1).map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have eq : ((e.toLinearEquiv.toLinearMap : B →ₗ[k] B.map f) ∘ fun i => (e.symm ∘ b') i ^ p) =
      fun i => b' i ^ p := by
    funext i; simp
  rw [eq] at h2
  exact h2

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LinearDisjointness
