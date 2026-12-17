import Foliation.AllRanks.Global.InvariantIdeals.GeneratorChange

universe u

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Compat.Torification
open Statement.RationalCharts

section Div

variable {k : Type u} [Field k]

theorem addValuation_comap_apply_eq {F₁ F₂ : Type*} [Field F₁] [Field F₂] (μ : AddValuation F₂ (WithTop ℤ)) (f : F₁ →+* F₂)
    (x : F₁) : μ.comap f x = μ (f x) := rfl

theorem isDivisorial_comap_algEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
    (τ : F₁ ≃ₐ[k] F₂) (μ : AddValuation F₂ (WithTop ℤ)) (hμ : Statement.CompleteModels.IsDivisorial k μ) :
    Statement.CompleteModels.IsDivisorial k (μ.comap (τ : F₁ →+* F₂)) := by
  obtain ⟨h1, h2, A, hfg, hnorm, hfrac, P, hP, hht, hset⟩ := hμ
  refine ⟨fun c hc => ?_, fun n => ?_, ?_⟩
  · rw [addValuation_comap_apply_eq]
    have : (τ : F₁ →+* F₂) (algebraMap k F₁ c) = algebraMap k F₂ c := τ.commutes c
    rw [this]; exact h1 c hc
  · obtain ⟨f, hf⟩ := h2 n
    refine ⟨τ.symm f, ?_⟩
    rw [addValuation_comap_apply_eq]
    have : (τ : F₁ →+* F₂) (τ.symm f) = f := τ.apply_symm_apply f
    rw [this]; exact hf
  · let A' : Subalgebra k F₁ := A.map (τ.symm : F₂ →ₐ[k] F₁)
    let eA : A ≃ₐ[k] A' := Subalgebra.equivMapOfInjective A (τ.symm : F₂ →ₐ[k] F₁) τ.symm.injective
    have heA : ∀ a : A, ((eA a : A') : F₁) = τ.symm a := fun a => rfl
    have heAs : ∀ y : A', ((eA.symm y : A) : F₂) = τ y := by
      intro y
      have : τ.symm ((eA.symm y : A) : F₂) = y := by rw [← heA, eA.apply_symm_apply]
      rw [← this, τ.apply_symm_apply]
    haveI := hnorm
    refine ⟨A', hfg.map _, IsIntegrallyClosed.of_equiv eA.toRingEquiv, ?_, P.comap (eA.symm : A' →+* A),
      Ideal.comap_isPrime _ _, ?_, ?_⟩
    · intro x
      obtain ⟨a, ha, b, hb, hb0, hab⟩ := hfrac (τ x)
      refine ⟨τ.symm a, ⟨a, ha, rfl⟩, τ.symm b, ⟨b, hb, rfl⟩,
        fun h0 => hb0 (τ.symm.injective (by rw [h0, map_zero])), ?_⟩
      rw [← map_div₀, ← hab, τ.symm_apply_apply]
    · exact (RingEquiv.height_comap eA.symm.toRingEquiv P).trans hht
    · ext f
      simp only [Set.mem_ofPred_eq, addValuation_comap_apply_eq]
      constructor
      · intro hf
        have hf' : (τ : F₁ →+* F₂) f ∈ {f : F₂ | 0 ≤ μ f} := hf
        rw [hset] at hf'
        obtain ⟨a, b, hb, hab⟩ := hf'
        refine ⟨eA a, eA b, ?_, ?_⟩
        · show eA.symm (eA b) ∉ P
          rw [eA.symm_apply_apply]; exact hb
        · rw [heA, heA, ← map_div₀]
          have hab' : τ f = (a : F₂) / (b : F₂) := hab
          rw [← hab', τ.symm_apply_apply]
      · rintro ⟨a, b, hb, hab⟩
        have hmem : (τ : F₁ →+* F₂) f ∈ Statement.CompleteModels.localizationSet k A P := by
          refine ⟨eA.symm a, eA.symm b, hb, ?_⟩
          rw [heAs, heAs, hab]
          exact map_div₀ (τ : F₁ →+* F₂) _ _
        rw [← hset] at hmem
        exact hmem

end Div

section Map

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem conj_derivation_sum_smul (σ : E ≃ₐ[k] E) {n : ℕ} (c : Fin n → E) (δ : Fin n → Derivation k E E) :
    conjDerivation σ (∑ i, c i • δ i) = ∑ i, σ (c i) • conjDerivation σ (δ i) := by
  apply Derivation.ext
  intro x
  rw [conjDerivation_apply, derivation_finsetSum_apply, derivation_finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, conjDerivation_apply]

theorem conj_derivation_conj_symm_derivation (σ : E ≃ₐ[k] E) (θ : Derivation k E E) : conjDerivation σ (conjDerivation σ.symm θ) = θ := by
  apply Derivation.ext
  intro x
  rw [conjDerivation_apply, conjDerivation_apply]
  simp

theorem map_mem_fractionFieldIn_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) {x : E} (hx : x ∈ fractionFieldIn C) :
    σ x ∈ fractionFieldIn (C.map σ.toAlgHom) := by
  rw [fractionFieldIn_map σ C]; exact ⟨x, hx, rfl⟩

theorem symm_mem_fractionFieldIn_of_mem_fractionFieldIn_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) {y : E} (hy : y ∈ fractionFieldIn (C.map σ.toAlgHom)) :
    σ.symm y ∈ fractionFieldIn C := by
  rw [fractionFieldIn_map σ C] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  show σ.symm (σ z) ∈ fractionFieldIn C
  rw [σ.symm_apply_apply]; exact hz

def fractionFieldMapEquiv (σ : E ≃ₐ[k] E) (C : Subalgebra k E) : fractionFieldIn C ≃ₐ[k] fractionFieldIn (C.map σ.toAlgHom) where
  toFun x := ⟨σ x, map_mem_fractionFieldIn_map σ C x.2⟩
  invFun y := ⟨σ.symm y, symm_mem_fractionFieldIn_of_mem_fractionFieldIn_map σ C y.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply (x : E))
  right_inv y := Subtype.ext (σ.apply_symm_apply (y : E))
  map_mul' x y := Subtype.ext (map_mul σ (x : E) (y : E))
  map_add' x y := Subtype.ext (map_add σ (x : E) (y : E))
  commutes' c := Subtype.ext (σ.commutes c)

theorem fractionFieldMapEquiv_apply (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (x : fractionFieldIn C) :
    (fractionFieldMapEquiv σ C x : E) = σ x := rfl

theorem fractionFieldMapEquiv_comap_apply (σ : E ≃ₐ[k] E) (C : Subalgebra k E)
    (μ' : AddValuation (fractionFieldIn (C.map σ.toAlgHom)) (WithTop ℤ)) (x : E) (hx : x ∈ fractionFieldIn C)
    (hx' : σ x ∈ fractionFieldIn (C.map σ.toAlgHom)) :
    μ'.comap ((fractionFieldMapEquiv σ C : fractionFieldIn C ≃ₐ[k] fractionFieldIn (C.map σ.toAlgHom)) : fractionFieldIn C →+* fractionFieldIn (C.map σ.toAlgHom))
      ⟨x, hx⟩ = μ' ⟨σ x, hx'⟩ := by
  rw [addValuation_comap_apply_eq]
  congr 1
  all_goals exact Subtype.ext rfl

theorem mem_valuationRingIn_comap_fractionFieldMapEquiv_iff (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (μ' : AddValuation (fractionFieldIn (C.map σ.toAlgHom)) (WithTop ℤ))
    (x : E) :
    x ∈ valuationRingIn (fractionFieldIn C) (μ'.comap ((fractionFieldMapEquiv σ C : fractionFieldIn C ≃ₐ[k] fractionFieldIn (C.map σ.toAlgHom)) :
      fractionFieldIn C →+* fractionFieldIn (C.map σ.toAlgHom))) ↔ σ x ∈ valuationRingIn (fractionFieldIn (C.map σ.toAlgHom)) μ' := by
  constructor
  · rintro ⟨hx, hv⟩
    exact ⟨map_mem_fractionFieldIn_map σ C hx, by rwa [← fractionFieldMapEquiv_comap_apply σ C μ' x hx]⟩
  · rintro ⟨hx', hv⟩
    have hx : x ∈ fractionFieldIn C := by
      have := symm_mem_fractionFieldIn_of_mem_fractionFieldIn_map σ C hx'
      rwa [σ.symm_apply_apply] at this
    exact ⟨hx, by rwa [fractionFieldMapEquiv_comap_apply σ C μ' x hx hx']⟩

theorem mem_valuationMaximalIdealIn_comap_fractionFieldMapEquiv_iff (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (μ' : AddValuation (fractionFieldIn (C.map σ.toAlgHom)) (WithTop ℤ))
    (x : E) :
    x ∈ valuationMaximalIdealIn (fractionFieldIn C) (μ'.comap ((fractionFieldMapEquiv σ C : fractionFieldIn C ≃ₐ[k] fractionFieldIn (C.map σ.toAlgHom)) :
      fractionFieldIn C →+* fractionFieldIn (C.map σ.toAlgHom))) ↔ σ x ∈ valuationMaximalIdealIn (fractionFieldIn (C.map σ.toAlgHom)) μ' := by
  constructor
  · rintro ⟨hx, hv⟩
    exact ⟨map_mem_fractionFieldIn_map σ C hx, by rwa [← fractionFieldMapEquiv_comap_apply σ C μ' x hx]⟩
  · rintro ⟨hx', hv⟩
    have hx : x ∈ fractionFieldIn C := by
      have := symm_mem_fractionFieldIn_of_mem_fractionFieldIn_map σ C hx'
      rwa [σ.symm_apply_apply] at this
    exact ⟨hx, by rwa [fractionFieldMapEquiv_comap_apply σ C μ' x hx hx']⟩

theorem conj_derivation_symm_apply (σ : E ≃ₐ[k] E) (θ : Derivation k E E) (x : E) :
    conjDerivation σ.symm θ x = σ.symm (θ (σ x)) := by
  rw [conjDerivation_apply]; simp

theorem derivations_le_valuationRingIn_map_of_fixes (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (σ : E ≃ₐ[k] E)
    (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P : Set E) (hP : P ⊆ C) (h : LatticesInValuationSpans K F C P) :
    LatticesInValuationSpans K F (C.map σ.toAlgHom) (σ '' P) := by
  have hσsK : ∀ a ∈ K, σ.symm a = a := fun a ha => (σ.symm_apply_eq).2 (hσK a ha).symm
  intro μ' hμ'
  obtain ⟨hdiv, hcen, hZ⟩ := hμ'
  set μ := μ'.comap ((fractionFieldMapEquiv σ C : fractionFieldIn C ≃ₐ[k] fractionFieldIn (C.map σ.toAlgHom)) :
    fractionFieldIn C →+* fractionFieldIn (C.map σ.toAlgHom)) with hμdef
  have hO := mem_valuationRingIn_comap_fractionFieldMapEquiv_iff σ C μ'
  have hM := mem_valuationMaximalIdealIn_comap_fractionFieldMapEquiv_iff σ C μ'
  have hcent := (⟨isDivisorial_comap_algEquiv (fractionFieldMapEquiv σ C) μ' hdiv, fun x hx => (hO x).2 (hcen _ ⟨x, hx, rfl⟩),
    fun x hx => (hM x).2 (hZ _ ⟨x, hx, rfl⟩)⟩ : IsDivisorialCenteredOver (fractionFieldIn C) C P μ)
  intro θ' hθ'
  obtain ⟨hθ'F, hθ'D, hθ'O, hθ'M⟩ := hθ'
  have hθL : conjDerivation σ.symm θ' ∈ foliationValuationLattice K F (fractionFieldIn C) μ := by
    refine ⟨conjDerivation_mem_extendedFoliation K F σ.symm hσsK θ' hθ'F, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [conj_derivation_symm_apply]; exact symm_mem_fractionFieldIn_of_mem_fractionFieldIn_map σ C (hθ'D _ (map_mem_fractionFieldIn_map σ C hx))
    · rw [conj_derivation_symm_apply, hO, σ.apply_symm_apply]; exact hθ'O _ ((hO x).1 hx)
    · rw [conj_derivation_symm_apply, hM, σ.apply_symm_apply]; exact hθ'M _ ((hM x).1 hx)
  obtain ⟨n, c, δ, hc, hδ, hsum⟩ := h _ hcent hθL
  refine ⟨n, fun i => σ (c i), fun i => conjDerivation σ (δ i), fun i => (hO (c i)).1 (hc i),
    fun i => conjDerivation_mem_foliationLogDerivationExtensions K F σ hσK C P (δ i) (hδ i), ?_⟩
  rw [← conj_derivation_sum_smul, ← hsum, conj_derivation_conj_symm_derivation]

end Map

end Foliation.AllRanks.Global.InvariantIdeals
