import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.WeightedGaussCompletion.ConjugateAutomorphism
import Desingularization.SemistableReduction.AdditivePolynomials.ReductionSetup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

theorem exists_separableClosure_ringEquiv_extending {κ₁ κ₂ : Type u} [Field κ₁] [Field κ₂] (e : κ₁ ≃+* κ₂) :
    ∃ f : SeparableClosure κ₁ ≃+* SeparableClosure κ₂,
      ∀ c, f (algebraMap κ₁ _ c) = algebraMap κ₂ _ (e c) := by
  letI : Algebra κ₁ (SeparableClosure κ₂) :=
    ((algebraMap κ₂ (SeparableClosure κ₂)).comp e.toRingHom).toAlgebra
  haveI : Algebra.IsSeparable κ₁ (SeparableClosure κ₂) :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl _) (by
      ext c; simp [RingHom.algebraMap_toAlgebra])
  haveI : IsSepClosure κ₁ (SeparableClosure κ₂) := ⟨inferInstance, inferInstance⟩
  refine ⟨(IsSepClosure.equiv κ₁ (SeparableClosure κ₁) (SeparableClosure κ₂)).toRingEquiv,
    fun c => ?_⟩
  have := (IsSepClosure.equiv κ₁ (SeparableClosure κ₁) (SeparableClosure κ₂)).commutes c
  simpa [RingHom.algebraMap_toAlgebra] using this

theorem isWound_map_ringEquiv {κ₁ κ₂ : Type u} [Field κ₁] [Field κ₂] (e : κ₁ ≃+* κ₂) {m : ℕ}
    (J : Set (MvPolynomial (Fin m) κ₁)) (hJ : IsWound J) :
    IsWound (MvPolynomial.map (e : κ₁ →+* κ₂) '' J) := by
  obtain ⟨f, hf⟩ := exists_separableClosure_ringEquiv_extending e
  set Φ : Polynomial (SeparableClosure κ₁) ≃+* Polynomial (SeparableClosure κ₂) :=
    Polynomial.mapEquiv f
  set Ψ : MvPolynomial (Fin m) (Polynomial (SeparableClosure κ₁)) ≃+*
    MvPolynomial (Fin m) (Polynomial (SeparableClosure κ₂)) := MvPolynomial.mapEquiv (Fin m) Φ
  set φ₁ := Polynomial.C.comp (algebraMap κ₁ (SeparableClosure κ₁))
  set φ₂ := Polynomial.C.comp (algebraMap κ₂ (SeparableClosure κ₂))
  have hΨ : ∀ G, Ψ G = MvPolynomial.map (Φ : _ →+* _) G := fun G => rfl
  have hΦφ : (Φ : _ →+* _).comp φ₁ = φ₂.comp (e : κ₁ →+* κ₂) := by
    ext c; simp [Φ, φ₁, φ₂, hf]
  have hgen : ∀ G₀, Ψ (MvPolynomial.map φ₁ G₀) =
      MvPolynomial.map φ₂ (MvPolynomial.map (e : κ₁ →+* κ₂) G₀) := by
    intro G₀; rw [hΨ, MvPolynomial.map_map, MvPolynomial.map_map, hΦφ]
  have hsmul : ∀ (r : Polynomial (SeparableClosure κ₁)) G, Ψ (r • G) = Φ r • Ψ G := by
    intro r G; rw [MvPolynomial.smul_eq_C_mul, map_mul, hΨ (MvPolynomial.C r), MvPolynomial.map_C,
      MvPolynomial.smul_eq_C_mul]; rfl
  have hsmul' : ∀ (r : Polynomial (SeparableClosure κ₂)) G,
      Ψ.symm (r • G) = Φ.symm r • Ψ.symm G := by
    intro r G
    apply Ψ.injective
    rw [hsmul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hfwd : ∀ G ∈ spanMap φ₁ J, Ψ G ∈ spanMap φ₂ (MvPolynomial.map (e : κ₁ →+* κ₂) '' J) := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨G₀, hG₀, rfl⟩ := hx
      rw [hgen]; exact Submodule.subset_span ⟨_, ⟨G₀, hG₀, rfl⟩, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [hsmul]; exact Submodule.smul_mem _ _ hx
  have hbwd : ∀ H ∈ spanMap φ₂ (MvPolynomial.map (e : κ₁ →+* κ₂) '' J), Ψ.symm H ∈ spanMap φ₁ J := by
    intro H hH
    induction hH using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨G₀, hG₀, rfl⟩, rfl⟩ := hx
      rw [← hgen, RingEquiv.symm_apply_apply]; exact Submodule.subset_span ⟨G₀, hG₀, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [hsmul']; exact Submodule.smul_mem _ _ hx
  intro γ₂ hst h0
  set γ₁ := γ₂.map Φ.symm
  have hsubs : ∀ G, Ψ (linearSubst γ₁ G) = linearSubst γ₂ (Ψ G) := by
    intro G
    unfold linearSubst
    rw [hΨ, hΨ, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_eval₂]
    congr 1
    funext a
    simp only [Function.comp_apply, γ₁, Matrix.map_apply, RingHom.map_finsetSum, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_X, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  have hUT : IsUnitriangular γ₁ :=
    ⟨fun a => by simp [γ₁, hst.1.1 a], fun a l h => by simp [γ₁, hst.1.2 a l h]⟩
  have hst1 : StabilizesSpan φ₁ J γ₁ := ⟨hUT, fun G hG => by
    have h1 := hst.2 (Ψ G) (hfwd G hG)
    rw [← hsubs] at h1
    have := hbwd _ h1
    rwa [RingEquiv.symm_apply_apply] at this⟩
  have h01 : γ₁.map (fun f => f.coeff 0) = 1 := by
    ext a l
    have := congrFun (congrFun h0 a) l
    simp only [Matrix.map_apply] at this ⊢
    simp only [γ₁, Matrix.map_apply, Φ, Polynomial.mapEquiv_symm_apply, Polynomial.coeff_map]
    rw [this]; rcases eq_or_ne a l with rfl | hal <;> simp [Matrix.one_apply, *]
  have h1 := hJ γ₁ hst1 h01
  ext a l
  have h2 := congrFun (congrFun h1 a) l
  simp only [γ₁, Matrix.map_apply] at h2
  have : γ₂ a l = Φ (Φ.symm (γ₂ a l)) := (RingEquiv.apply_symm_apply _ _).symm
  rw [this, h2]; rcases eq_or_ne a l with rfl | hal <;> simp [Matrix.one_apply, *]

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
