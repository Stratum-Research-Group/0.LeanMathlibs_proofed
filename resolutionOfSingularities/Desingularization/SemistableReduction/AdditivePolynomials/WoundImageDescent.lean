import Desingularization.SemistableReduction.AdditivePolynomials.WoundLinearSubstitution
open Finset MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent

lemma map_mem_spanMap_comp {κ R R' : Type u} [CommRing κ] [CommRing R] [CommRing R'] (ψ : κ →+* R)
    (Φ : R →+* R') {m : ℕ} (J : Set (MvPolynomial (Fin m) κ)) (H : MvPolynomial (Fin m) R)
    (hH : H ∈ UnipotentFrames.spanMap ψ J) : MvPolynomial.map Φ H ∈ UnipotentFrames.spanMap (Φ.comp ψ) J := by
  unfold UnipotentFrames.spanMap at *
  induction hH using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    rw [MvPolynomial.map_map]
    exact Submodule.subset_span ⟨G, hG, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

lemma isWound_of_isWound_image_map {κ κ' : Type u} [Field κ] [Field κ'] (φ : κ →+* κ') {m : ℕ}
    (J : Set (MvPolynomial (Fin m) κ)) (hW : IsWound (MvPolynomial.map φ '' J)) : IsWound J := by
  intro γ hγ h0
  let F := SeparableClosure κ
  let F' := SeparableClosure κ'
  let _ : Algebra κ F' := ((algebraMap κ' F').comp φ).toAlgebra
  let lam : F →ₐ[κ] F' := IsSepClosed.lift
  let Φ : Polynomial F →+* Polynomial F' := Polynomial.mapRingHom lam.toRingHom
  let ψ : κ →+* Polynomial F := Polynomial.C.comp (algebraMap κ F)
  let ψ' : κ' →+* Polynomial F' := Polynomial.C.comp (algebraMap κ' F')
  have key : ψ'.comp φ = Φ.comp ψ := by
    refine RingHom.ext fun c => ?_
    simp only [ψ, ψ', Φ, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
    congr 1
    change algebraMap κ F' c = _
    rw [← lam.commutes c]
    rfl
  have hext : UnipotentFrames.spanMap ψ' (MvPolynomial.map φ '' J) = UnipotentFrames.spanMap (Φ.comp ψ) J := by
    rw [spanMap_image_map, key]
  have hst : StabilizesSpan ψ' (MvPolynomial.map φ '' J) (γ.map Φ) := by
    refine ⟨isUnitriangular_map Φ γ hγ.1, fun G hG => ?_⟩
    rw [hext] at hG ⊢
    unfold UnipotentFrames.spanMap at hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨G0, hG0, rfl⟩ := hx
      rw [← MvPolynomial.map_map, ← map_linearSubst]
      exact map_mem_spanMap_comp ψ Φ J _ (hγ.2 _ (Submodule.subset_span ⟨G0, hG0, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  have h0' : (γ.map Φ).map (fun f => f.coeff 0) = 1 := by
    have e : (γ.map Φ).map (fun f => f.coeff 0) = (γ.map (fun f => f.coeff 0)).map lam := by
      ext a l
      simp [Φ, Polynomial.coeff_map]
    rw [e, h0, Matrix.map_one _ (map_zero lam) (map_one lam)]
  have h1 := hW _ hst h0'
  have hinj : Function.Injective Φ := Polynomial.map_injective _ lam.toRingHom.injective
  refine Matrix.ext fun a l => hinj ?_
  have := congrFun (congrFun h1 a) l
  simp only [Matrix.map_apply] at this
  rw [this]
  by_cases hal : a = l <;> simp [Matrix.one_apply, hal]

end Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent
