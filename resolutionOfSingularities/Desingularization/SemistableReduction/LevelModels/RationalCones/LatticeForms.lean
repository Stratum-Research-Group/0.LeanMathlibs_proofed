import Mathlib

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

theorem exists_addEquiv_forms_eval {ι : Type*} [Finite ι] (Λ : AddSubgroup (ι → ℤ)) :
    ∃ (r : ℕ) (E : Λ ≃+ ((Fin r → ℤ) →+ ℤ)) (w : ι → Fin r → ℤ), ∀ (l : Λ) (ξ : ι), E l (w ξ) = (l : ι → ℤ) ξ := by
  classical
  cases nonempty_fintype ι
  let M : Submodule ℤ (ι → ℤ) := AddSubgroup.toIntSubmodule Λ
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) M
  let F : (Fin r → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ) :=
    { toFun := fun a => ∑ i, (a i) • (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i)
      invFun := fun φ i => φ (Pi.single i 1)
      left_inv := by
        intro a; funext i
        simp [Pi.single_apply]
      right_inv := by
        intro φ; ext i
        simp [Pi.single_apply]
      map_add' := by
        intro a a'; ext i
        simp [add_mul, Finset.sum_add_distrib] }
  let E0 : M ≃+ (Fin r → ℤ) := (b.equivFun).toAddEquiv
  refine ⟨r, (show Λ ≃+ M from AddEquiv.refl _).trans (E0.trans F), fun ξ i => ((b i : M) : ι → ℤ) ξ, ?_⟩
  intro l ξ
  have h := b.sum_equivFun (⟨l.1, l.2⟩ : M)
  have h3 : (l : ι → ℤ) ξ = ∑ i, b.equivFun (⟨l.1, l.2⟩ : M) i * ((b i : M) : ι → ℤ) ξ := by
    have := congrArg (fun m : M => (m : ι → ℤ) ξ) h
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  rw [h3]
  show (∑ i, (b.equivFun (⟨l.1, l.2⟩ : M) i) • (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i))
    (fun i => ((b i : M) : ι → ℤ) ξ) = _
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul, Pi.smul_apply, Pi.evalAddMonoidHom_apply, smul_eq_mul]

theorem addMonoidHom_eq_sum_single_smul_eval {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) :
    φ = ∑ i, (φ (Pi.single i 1)) • (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i) := by
  ext i; simp [Pi.single_apply]

theorem exists_saturated_embedding_of_restrict {ι ι' : Type*} (inc : ι' → ι) (Λ : AddSubgroup (ι → ℤ)) (Λ' : AddSubgroup (ι' → ℤ))
    (res : Λ →+ Λ') (hres : ∀ (l : Λ) (ξ : ι'), (res l : ι' → ℤ) ξ = (l : ι → ℤ) (inc ξ)) (hsur : Function.Surjective res)
    {r r' : ℕ} (E : Λ ≃+ ((Fin r → ℤ) →+ ℤ)) (w : ι → Fin r → ℤ) (hE : ∀ (l : Λ) (ξ : ι), E l (w ξ) = (l : ι → ℤ) ξ)
    (E' : Λ' ≃+ ((Fin r' → ℤ) →+ ℤ)) (w' : ι' → Fin r' → ℤ) (hE' : ∀ (l : Λ') (ξ : ι'), E' l (w' ξ) = (l : ι' → ℤ) ξ) :
    ∃ gm : (Fin r' → ℤ) →+ (Fin r → ℤ), (∀ l n, E l (gm n) = E' (res l) n) ∧ Function.Injective gm ∧
      (∀ (x : Fin r → ℤ) (a : ℤ), a ≠ 0 → (∃ y, gm y = a • x) → ∃ y, gm y = x) ∧ ∀ ξ, gm (w' ξ) = w (inc ξ) := by
  classical
  let P : (i : Fin r) → ((Fin r → ℤ) →+ ℤ) := fun i => Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i
  let gm : (Fin r' → ℤ) →+ (Fin r → ℤ) :=
    { toFun := fun n i => E' (res (E.symm (P i))) n
      map_zero' := by funext i; simp
      map_add' := by intro a b; funext i; simp }
  have key : ∀ l n, E l (gm n) = E' (res l) n := by
    intro l n
    have h1 : l = ∑ i, (E l (Pi.single i 1)) • E.symm (P i) := by
      apply E.injective
      rw [map_sum]
      simp only [map_zsmul, AddEquiv.apply_symm_apply]
      exact addMonoidHom_eq_sum_single_smul_eval (E l)
    have h2 : E l (gm n) = ∑ i, (E l (Pi.single i 1)) * (gm n i) := by
      conv_lhs => rw [addMonoidHom_eq_sum_single_smul_eval (E l)]
      simp [AddMonoidHom.finsetSum_apply]
    have h3 : E' (res l) n = ∑ i, (E l (Pi.single i 1)) * (E' (res (E.symm (P i))) n) := by
      conv_lhs => rw [h1]
      simp [map_sum, AddMonoidHom.finsetSum_apply]
    rw [h2, h3]; rfl
  have sep : ∀ x y : Fin r → ℤ, (∀ l, E l x = E l y) → x = y := by
    intro x y h; funext i
    have := h (E.symm (P i)); simpa [P] using this
  have sep' : ∀ x y : Fin r' → ℤ, (∀ l, E' (res l) x = E' (res l) y) → x = y := by
    intro x y h; funext i
    obtain ⟨l, hl⟩ := hsur (E'.symm (Pi.evalAddMonoidHom (fun _ : Fin r' => ℤ) i))
    have := h l; rw [hl] at this; simpa using this
  refine ⟨gm, key, ?_, ?_, ?_⟩
  · intro x y hxy
    exact sep' x y fun l => by rw [← key, ← key, hxy]
  · rintro x a ha ⟨y, hy⟩
    have hdiv : ∀ i, a ∣ y i := by
      intro i
      obtain ⟨l, hl⟩ := hsur (E'.symm (Pi.evalAddMonoidHom (fun _ : Fin r' => ℤ) i))
      have h := key l y
      rw [hl, hy, map_zsmul] at h
      simp only [AddEquiv.apply_symm_apply, Pi.evalAddMonoidHom_apply, smul_eq_mul] at h
      exact ⟨_, h.symm⟩
    choose z hz using hdiv
    refine ⟨z, ?_⟩
    have hyz : y = a • z := by funext i; simp [hz i]
    rw [hyz, map_zsmul] at hy
    funext i
    have := congrFun hy i
    simpa [ha] using this
  · intro ξ
    exact sep _ _ fun l => by rw [key, hE', hres, hE]

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
