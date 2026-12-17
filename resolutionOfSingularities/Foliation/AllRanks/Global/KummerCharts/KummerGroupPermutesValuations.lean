import Foliation.AllRanks.Global.KummerCharts.KummerChartAffineOpen

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section K7d

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable def kummerAlgEquiv {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) : kummerField K G m h e ≃ₐ[k] kummerField K G m h e where
  toFun x := ⟨kummerAct σ x, kummerAct_mem_kummerExtension σ x.2⟩
  invFun x := ⟨kummerAct σ⁻¹ x, kummerAct_mem_kummerExtension σ⁻¹ x.2⟩
  left_inv x := Subtype.ext (by
    show kummerAct σ⁻¹ (kummerAct σ (x : E)) = x
    rw [← kummerAct_mul σ⁻¹ σ x.2, inv_mul_cancel, kummerAct_one])
  right_inv x := Subtype.ext (by
    show kummerAct σ (kummerAct σ⁻¹ (x : E)) = x
    rw [← kummerAct_mul σ σ⁻¹ x.2, mul_inv_cancel, kummerAct_one])
  map_mul' x y := Subtype.ext (kummerAct_map_mul σ x.2 y.2)
  map_add' x y := Subtype.ext (kummerAct_map_add σ x.2 y.2)
  commutes' c := Subtype.ext (by
    show kummerAct σ (algebraMap k E c) = algebraMap k E c
    exact kummerAct_of_mem_base σ (K.algebraMap_mem c))

theorem kummerAlgEquiv_coe {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) (x : kummerField K G m h e) :
    ((kummerAlgEquiv σ x : kummerField K G m h e) : E) = kummerAct σ x := rfl

theorem kummerAlgEquiv_symm_coe {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) (x : kummerField K G m h e) :
    (((kummerAlgEquiv σ).symm x : kummerField K G m h e) : E) = kummerAct σ⁻¹ x := rfl

theorem addValuation_comap_apply {F : Type*} [Field F] (μ : AddValuation F (WithTop ℤ)) (f : F →+* F) (x : F) :
    μ.comap f x = μ (f x) := rfl

theorem isDivisorial_comap {F : Type*} [Field F] [Algebra k F] (τ : F ≃ₐ[k] F) (μ : AddValuation F (WithTop ℤ))
    (hμ : Statement.CompleteModels.IsDivisorial k μ) :
    Statement.CompleteModels.IsDivisorial k (μ.comap (τ.symm : F →+* F)) := by
  obtain ⟨h1, h2, A, hfg, hnorm, hfrac, P, hP, hht, hset⟩ := hμ
  refine ⟨fun c hc => ?_, fun n => ?_, ?_⟩
  · rw [addValuation_comap_apply]
    have : (τ.symm : F →+* F) (algebraMap k F c) = algebraMap k F c := τ.symm.commutes c
    rw [this]; exact h1 c hc
  · obtain ⟨f, hf⟩ := h2 n
    refine ⟨τ f, ?_⟩
    rw [addValuation_comap_apply]
    have : (τ.symm : F →+* F) (τ f) = f := τ.symm_apply_apply f
    rw [this]; exact hf
  · let A' := A.map (τ : F →ₐ[k] F)
    let eA : A ≃ₐ[k] A' := Subalgebra.equivMapOfInjective A (τ : F →ₐ[k] F) τ.injective
    have heA : ∀ a : A, ((eA a : A') : F) = τ a := fun a => rfl
    have heAs : ∀ y : A', ((eA.symm y : A) : F) = τ.symm y := by
      intro y
      have : τ ((eA.symm y : A) : F) = y := by rw [← heA, eA.apply_symm_apply]
      rw [← this, τ.symm_apply_apply]
    haveI := hnorm
    refine ⟨A', hfg.map _, IsIntegrallyClosed.of_equiv eA.toRingEquiv, ?_, P.comap (eA.symm : A' →+* A),
      Ideal.comap_isPrime _ _, ?_, ?_⟩
    · intro x
      obtain ⟨a, ha, b, hb, hb0, hab⟩ := hfrac (τ.symm x)
      refine ⟨τ a, ⟨a, ha, rfl⟩, τ b, ⟨b, hb, rfl⟩, fun h0 => hb0 (τ.injective (by rw [h0, _root_.map_zero])), ?_⟩
      rw [← map_div₀, ← hab, τ.apply_symm_apply]
    · exact (RingEquiv.height_comap eA.symm.toRingEquiv P).trans hht
    · ext f
      simp only [Set.mem_setOf_eq, addValuation_comap_apply]
      constructor
      · intro hf
        have hf' : (τ.symm : F →+* F) f ∈ {f : F | 0 ≤ μ f} := hf
        rw [hset] at hf'
        obtain ⟨a, b, hb, hab⟩ := hf'
        refine ⟨eA a, eA b, ?_, ?_⟩
        · show eA.symm (eA b) ∉ P
          rw [eA.symm_apply_apply]; exact hb
        · rw [heA, heA, ← map_div₀, ← hab]
          exact (τ.apply_symm_apply f).symm
      · rintro ⟨a, b, hb, hab⟩
        have hmem : (τ.symm : F →+* F) f ∈ Statement.CompleteModels.localizationSet k A P := by
          refine ⟨eA.symm a, eA.symm b, hb, ?_⟩
          rw [heAs, heAs, hab]
          exact map_div₀ (τ.symm : F →+* F) _ _
        rw [← hset] at hmem
        exact hmem

theorem exists_isDivisorial_centred_comp_kummerAct (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e)
    (σ : KummerGroup K G m h e) (μ : AddValuation (kummerField K G m h e) (WithTop ℤ))
    (hμ : Statement.CompleteModels.IsDivisorial k μ) (hc : IsCenteredOnKummerChart K A piA G m h e μ) :
    ∃ μ' : AddValuation (kummerField K G m h e) (WithTop ℤ), Statement.CompleteModels.IsDivisorial k μ' ∧
      IsCenteredOnKummerChart K A piA G m h e μ' ∧
      ∀ x y : kummerField K G m h e, (y : E) = kummerAct σ x → μ' y = μ x := by
  refine ⟨μ.comap ((kummerAlgEquiv σ).symm : kummerField K G m h e →+* kummerField K G m h e),
    isDivisorial_comap (kummerAlgEquiv σ) μ hμ, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x y hxy => ?_⟩
  · rw [addValuation_comap_apply]
    apply hc.1
    show kummerAct σ⁻¹ (x : E) ∈ kummerChart K A G m h e
    exact kummerAct_mem_kummerChart K A G m h e hD.mem_functionField σ⁻¹ hx
  · rw [addValuation_comap_apply]
    have hxK : (x : E) ∈ K := by
      obtain ⟨a, -, ha⟩ := hx
      rw [← ha]; exact hD.mem_functionField _ a.2
    have : ((kummerAlgEquiv σ).symm : kummerField K G m h e →+* kummerField K G m h e) x = x :=
      Subtype.ext (kummerAct_of_mem_base σ⁻¹ hxK)
    rw [this]
    exact hc.2 x hx
  · rw [addValuation_comap_apply]
    have : ((kummerAlgEquiv σ).symm : kummerField K G m h e →+* kummerField K G m h e) y = x := by
      have hy : y = kummerAlgEquiv σ x := Subtype.ext hxy
      rw [hy]
      exact (kummerAlgEquiv σ).symm_apply_apply x
    rw [this]

end K7d

end Foliation.AllRanks.Global.KummerCharts
