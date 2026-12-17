import LargeCharacteristic.Mixed.LogDescent.GenericLogBaseChange
import LargeCharacteristic.Descent.GenericRankCharpoly

noncomputable section

universe u

open scoped TensorProduct

namespace LargeCharacteristic.Mixed

section Generic

private theorem genericLogInv1ConeMap_eval₂ {σ A₁ A₂ G₁ G₂ : Type*} [CommRing A₁] [CommRing A₂] [CommRing G₁]
    [CommRing G₂] (k₁ : A₁ →+* G₁) (k₂ : A₂ →+* G₂) (g₁ : σ → G₁) (g₂ : σ → G₂) (α : A₁ →+* A₂)
    (θ : G₁ →+* G₂) (hk : ∀ t, θ (k₁ t) = k₂ (α t)) (hg : ∀ v, θ (g₁ v) = g₂ v) (p : MvPolynomial σ A₁) :
    θ (MvPolynomial.eval₂Hom k₁ g₁ p) = MvPolynomial.eval₂Hom k₂ g₂ (MvPolynomial.map α p) := by
  induction p using MvPolynomial.induction_on with
  | C t => rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, hk]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.eval₂Hom_X', map_mul, map_mul, MvPolynomial.map_X,
      MvPolynomial.eval₂Hom_X', hg]

private theorem genericLogInv1ConeMap_algebraMap {D₁ D₂ G₁ G₂ : Type*} [CommRing D₁] [CommRing D₂] [CommRing G₁]
    [CommRing G₂] [Algebra D₁ D₂] [Algebra D₁ G₁] [Algebra D₂ G₂] (Φ : D₂ ⊗[D₁] G₁ ≃ₐ[D₂] G₂) (d : D₁) :
    Φ ((1 : D₂) ⊗ₜ[D₁] algebraMap D₁ G₁ d) = algebraMap D₂ G₂ (algebraMap D₁ D₂ d) := by
  have h1 : ((1 : D₂) ⊗ₜ[D₁] algebraMap D₁ G₁ d) = algebraMap D₂ (D₂ ⊗[D₁] G₁) (algebraMap D₁ D₂ d) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact Algebra.TensorProduct.includeRight.commutes d
  rw [h1, Φ.commutes]

private theorem genericLogInv1ConeMap_span {D₁ D₂ G₁ G₂ P₂ : Type*} [CommRing D₁] [CommRing D₂] [CommRing G₁]
    [CommRing G₂] [CommRing P₂] [Algebra D₁ D₂] [Algebra D₁ G₁] [Algebra D₂ G₂] (Φ : D₂ ⊗[D₁] G₁ ≃ₐ[D₂] G₂)
    (c₂ : P₂ →+* G₂) (s₂ : D₂ → P₂) (hs : ∀ d, c₂ (s₂ d) = algebraMap D₂ G₂ d) (g : G₂) :
    letI := c₂.toAlgebra
    g ∈ Submodule.span P₂ (Set.range fun γ : G₁ => Φ ((1 : D₂) ⊗ₜ[D₁] γ)) := by
  letI := c₂.toAlgebra
  obtain ⟨z, rfl⟩ := Φ.surjective g
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul d γ =>
    have h3 : d ⊗ₜ[D₁] γ = algebraMap D₂ (D₂ ⊗[D₁] G₁) d * ((1 : D₂) ⊗ₜ[D₁] γ) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    rw [h3, map_mul, Φ.commutes, ← hs d]
    exact Submodule.smul_mem _ (s₂ d) (Submodule.subset_span ⟨γ, rfl⟩)
  | add z w hz hw => rw [map_add]; exact add_mem hz hw

private theorem genericLogInv1ConeMap_finite {P₁ P₂ G₁ G₂ : Type*} [CommRing P₁] [CommRing P₂] [CommRing G₁]
    [CommRing G₂] (c₁ : P₁ →+* G₁) (c₂ : P₂ →+* G₂) (φ : P₁ →+* P₂) (θ : G₁ →+* G₂)
    (hθc : ∀ p, θ (c₁ p) = c₂ (φ p))
    (hfin : letI := c₁.toAlgebra; Module.Finite P₁ G₁)
    (hspan : ∀ g, letI := c₂.toAlgebra; g ∈ Submodule.span P₂ (Set.range θ)) :
    letI := c₂.toAlgebra; Module.Finite P₂ G₂ := by
  classical
  letI := c₁.toAlgebra
  letI := c₂.toAlgebra
  obtain ⟨S, hS⟩ := hfin.fg_top
  refine ⟨⟨S.image θ, ?_⟩⟩
  rw [eq_top_iff]
  intro g _
  have hle : Submodule.span P₂ (Set.range θ) ≤ Submodule.span P₂ (↑(S.image θ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    have hγ : γ ∈ Submodule.span P₁ (S : Set G₁) := hS ▸ Submodule.mem_top
    induction hγ using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (by rw [Finset.coe_image]; exact Set.mem_image_of_mem θ hy)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy =>
      have h4 : θ (c • y) = φ c • θ y := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        exact congrArg (· * θ y) (hθc c)
      rw [h4]
      exact Submodule.smul_mem _ (φ c) hy
  exact hle (hspan g)

private theorem genericLogInv1ConeMap_charpoly {P₁ P₂ G₁ G₂ : Type*} [CommRing P₁] [IsDomain P₁] [CommRing P₂]
    [IsDomain P₂] [CommRing G₁] [CommRing G₂] (c₁ : P₁ →+* G₁) (c₂ : P₂ →+* G₂) (φ : P₁ →+* P₂)
    (hφ : Function.Injective φ) (θ : G₁ →+* G₂) (hθc : ∀ p, θ (c₁ p) = c₂ (φ p))
    (hspan : ∀ g, letI := c₂.toAlgebra; g ∈ Submodule.span P₂ (Set.range θ))
    (hfin₁ : letI := c₁.toAlgebra; Module.Finite P₁ G₁) (hfin₂ : letI := c₂.toAlgebra; Module.Finite P₂ G₂)
    (hrank : (letI := c₂.toAlgebra; genericRank P₂ G₂) = (letI := c₁.toAlgebra; genericRank P₁ G₁))
    (f : Polynomial P₁) (x₁ : G₁)
    (hf : letI := c₁.toAlgebra; f.map (algebraMap P₁ (FractionRing P₁)) = genericCharpoly P₁ G₁ x₁) :
    letI := c₂.toAlgebra
    (f.map φ).map (algebraMap P₂ (FractionRing P₂)) = genericCharpoly P₂ G₂ (θ x₁) := by
  letI := c₁.toAlgebra
  letI := c₂.toAlgebra
  have hθa : ∀ (p : P₁) (γ : G₁), θ (algebraMap P₁ G₁ p * γ) = algebraMap P₂ G₂ (φ p) * θ γ := by
    intro p γ
    rw [map_mul]
    exact congrArg (· * θ γ) (hθc p)
  rw [genericRankCharpoly_eq φ hφ θ hθa hspan hrank x₁, ← hf, Polynomial.map_map, Polynomial.map_map]
  refine congrArg (fun ψ => Polynomial.map ψ f) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply, IsFractionRing.lift_algebraMap]

end Generic

section ConeMap

variable {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [Algebra D₁ D₂] [Module.Flat D₁ D₂] {s m a : ℕ}
  (x : Fin m → D₁) (Y : Fin a → D₁) (e : Fin s → D₁) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem genericLogInv1ConeMap_coneMap_C {D : Type u} [CommRing D] (xx : Fin m → D) (yy : Fin a → D)
    (ee : Fin s → D) (d : D) :
    logConeMap xx yy ee N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d)) =
      algebraMap D (logGr xx yy ee N nY nE) d := by
  rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]

private theorem genericLogInv1ConeMap_coneMap_X {D : Type u} [CommRing D] (xx : Fin m → D) (yy : Fin a → D)
    (ee : Fin s → D) (v : LogConeVar a nE) :
    logConeMap xx yy ee N nY nE (MvPolynomial.X v) = logConeGen xx yy ee N nY nE v := by
  rw [logConeMap, MvPolynomial.eval₂Hom_X']

set_option maxHeartbeats 1000000 in

theorem genericLogInv1ConeMap_isLogConeSystem
    (hker : (logConeKer (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE).comap (algebraMap D₁ D₂) = logConeKer x Y e N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    [IsDomain (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE)]
    (hfin : letI := (logConeMap x Y e N nY nE).toModule;
      Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE))
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) :
    IsLogConeSystem (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE
      (F.map (MvPolynomial.map (Ideal.quotientMap _ (algebraMap D₁ D₂) (le_of_eq hker.symm)))) := by
  obtain ⟨Φ, hΦx, hΦg⟩ := logGr_baseChange (D₂ := D₂) x Y e N nY nE
  have hφ : Function.Injective (MvPolynomial.map (σ := LogConeVar a nE)
      (Ideal.quotientMap _ (algebraMap D₁ D₂) (le_of_eq hker.symm))) :=
    MvPolynomial.map_injective _ (Ideal.quotientMap_injective' hker.le)
  have hk : ∀ t : logConeBase x Y e N nY nE,
      Φ ((1 : D₂) ⊗ₜ[D₁] RingHom.kerLift (algebraMap D₁ (logGr x Y e N nY nE)) t) =
        RingHom.kerLift (algebraMap D₂ (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE))
          (Ideal.quotientMap _ (algebraMap D₁ D₂) (le_of_eq hker.symm) t) := by
    intro t
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [RingHom.kerLift_mk]
    exact (genericLogInv1ConeMap_algebraMap Φ d).trans (RingHom.kerLift_mk _ _).symm
  have hθc := genericLogInv1ConeMap_eval₂ _ _ _ _
    (Ideal.quotientMap _ (algebraMap D₁ D₂) (le_of_eq hker.symm))
    (Φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := D₁) (A := D₂)).toRingHom) hk hΦg
  have hspan := genericLogInv1ConeMap_span Φ (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE)
    (fun d => MvPolynomial.C (Ideal.Quotient.mk _ d))
    (fun d => genericLogInv1ConeMap_coneMap_C N nY nE _ _ _ d)
  have hfin₁ : letI := (logConeMap x Y e N nY nE).toAlgebra;
      Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) := hfin
  have hfin₂ := genericLogInv1ConeMap_finite (logConeMap x Y e N nY nE) (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE) _
    (Φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := D₁) (A := D₂)).toRingHom) hθc hfin₁ hspan
  have hrank := logGr_genericRank_baseChange x Y e N nY nE hker
  refine ⟨?_, fun i => ?_⟩
  · rw [MonicSystem.map_deg, hF.deg_eq]
    exact hrank.symm
  · have hi := hF.map_eq i
    unfold logConeCharpoly at hi ⊢
    rw [dif_pos hfin] at hi
    rw [dif_pos hfin₂, ← hΦx i]
    exact genericLogInv1ConeMap_charpoly (logConeMap x Y e N nY nE) (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE) _ hφ
      (Φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := D₁) (A := D₂)).toRingHom) hθc hspan
      hfin₁ hfin₂ hrank (F.f i) (logConeX x Y e N nY nE i) hi

end ConeMap

end LargeCharacteristic.Mixed

end
