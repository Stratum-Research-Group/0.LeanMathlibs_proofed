import Desingularization.SemistableReduction.WeightedGaussCompletion.IsometrySubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {E : Type u} [NormedField E] {p : ℕ}

theorem isOrthonormalPBasis_reindex {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) {u : σ → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun t => u (e.symm t)) := by
  set F : (σ → Fin p) ≃ (τ → Fin p) := Equiv.arrowCongr e (Equiv.refl (Fin p))
  have hF : ∀ I : σ → Fin p, ∀ t, F I t = I (e.symm t) := fun I t => rfl
  have hprod : ∀ I : σ → Fin p,
      (∏ t, u (e.symm t) ^ ((F I t : Fin p) : ℕ)) = ∏ s, u s ^ (I s : ℕ) := by
    intro I
    refine (Fintype.prod_equiv e.symm _ _ fun t => ?_)
    rw [hF]
  have hsum : ∀ a : (τ → Fin p) → E,
      (∑ I : τ → Fin p, (∏ t, u (e.symm t) ^ (I t : ℕ)) * a I ^ p) =
      ∑ I : σ → Fin p, (∏ s, u s ^ (I s : ℕ)) * a (F I) ^ p := by
    intro a
    refine (Fintype.sum_equiv F.symm _ _ fun I => ?_)
    rw [← hprod (F.symm I), Equiv.apply_symm_apply]
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := h.1 x
    refine ⟨fun I => a (F.symm I), ?_⟩
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · obtain ⟨h1, h2⟩ := h.2 (fun I => a (F I)) (F.symm J)
    refine ⟨?_, fun t => h2 (e.symm t)⟩
    rw [hsum]
    simpa only [Equiv.apply_symm_apply] using h1

theorem isOrthonormalPBasis_sumElim_left {e : ℕ} {s : Fin e → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p s) (f : Fin 0 → E) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim f s) := by
  have := isOrthonormalPBasis_reindex (Equiv.emptySum (Fin 0) (Fin e)).symm h
  convert this using 1
  funext t
  rcases t with t | t
  · exact t.elim0
  · rfl

theorem isOrthonormalPBasis_sumElim_right {j : ℕ} {s : Fin j → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p s) (f : Fin 0 → E) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim s f) := by
  have := isOrthonormalPBasis_reindex (Equiv.sumEmpty (Fin j) (Fin 0)).symm h
  convert this using 1
  funext t
  rcases t with t | t
  · rfl
  · exact t.elim0

theorem isOrthonormalPBasis_of_sumElim_left {e : ℕ} {s : Fin e → E} (f : Fin 0 → E)
    (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim f s)) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p s := by
  have := isOrthonormalPBasis_reindex (Equiv.emptySum (Fin 0) (Fin e)) h
  convert this using 1
  funext t
  rfl

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
