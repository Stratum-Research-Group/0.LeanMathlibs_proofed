import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.LocalUnramified
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {E : Type u} [NormedField E]

theorem sum_reindex {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (p : ℕ)
    (eq : σ ≃ τ) (z : σ → E) (a : (σ → Fin p) → E) :
    ∑ I : τ → Fin p, (∏ m, (z ∘ eq.symm) m ^ (I m : ℕ)) * (a (I ∘ eq)) ^ p =
      ∑ I : σ → Fin p, (∏ m, z m ^ (I m : ℕ)) * a I ^ p := by
  set F : (τ → Fin p) ≃ (σ → Fin p) := Equiv.arrowCongr eq.symm (Equiv.refl _)
  have hF : ∀ I : τ → Fin p, F I = I ∘ eq := fun I => by
    funext m; simp [F, Equiv.arrowCongr_apply]
  rw [← Equiv.sum_comp F.symm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h1 : (F.symm I) ∘ eq = I := by
    have := hF (F.symm I)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  rw [h1]
  congr 1
  rw [← Equiv.prod_comp eq]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact congrArg (fun k : Fin p => z m ^ (k : ℕ)) (congrFun h1 m)

theorem isOrthogonal_powerBasis_reindex {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (p : ℕ) (eq : σ ≃ τ) (z : σ → E) (hz : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p z) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p (z ∘ eq.symm) := by
  refine ⟨fun x => ?_, fun a' J' => ?_⟩
  · obtain ⟨a, ha⟩ := hz.1 x
    refine ⟨fun I => a (I ∘ eq), ?_⟩
    rw [sum_reindex p eq z a]
    exact ha
  · set a : (σ → Fin p) → E := fun I => a' (I ∘ eq.symm)
    have ha : ∀ I : τ → Fin p, a (I ∘ eq) = a' I := fun I => by
      simp only [a]; congr 1; funext m; simp
    have hs := sum_reindex p eq z a
    simp only [ha] at hs
    rw [hs]
    obtain ⟨h1, h2⟩ := hz.2 a (J' ∘ eq)
    refine ⟨?_, fun m => h2 _⟩
    rw [← ha J']
    exact h1

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
