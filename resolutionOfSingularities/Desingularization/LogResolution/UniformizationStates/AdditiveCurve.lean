import Desingularization.LogResolution.UniformizationStates.AdditiveCurveInZariskiClosure
import Desingularization.CompleteValuedFields.ShearDegreeReduction
import Desingularization.CompleteValuedFields.DeleteCoordinate
universe u

namespace Desingularization.LogResolution.AlgClosedValuedFields.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem exists_isAdditiveCurveInClosure_of_infinite (p : ℕ) [Fact p.Prime] [CharP κ p] (n : ℕ) :
    ∀ A : AddSubgroup (Fin n → κ), (A : Set (Fin n → κ)).Infinite → ∃ c, Desingularization.NonarchimedeanAnalysis.AdditiveCurves.IsAdditiveCurveInClosure A c := by
  induction n with
  | zero =>
    intro A hA
    exact absurd (Set.subsingleton_of_subsingleton.finite) hA
  | succ m ihm =>
    have key : ∀ N, ∀ A : AddSubgroup (Fin (m + 1) → κ), (A : Set (Fin (m + 1) → κ)).Infinite →
        ∀ χ, Desingularization.NonarchimedeanAnalysis.AdditiveCurves.IsAdditiveRelation A χ → ∑ k, (χ k).natDegree < N → ∃ c, Desingularization.NonarchimedeanAnalysis.AdditiveCurves.IsAdditiveCurveInClosure A c := by
      intro N
      induction N with
      | zero => intro _ _ _ _ h; omega
      | succ N ihN =>
        intro A hA χ hχ hN
        by_cases h2 : ∃ i j, i ≠ j ∧ χ i ≠ 0 ∧ χ j ≠ 0
        · obtain ⟨i, j, hij, hi, hj⟩ := h2
          have go : ∀ i j, i ≠ j → χ i ≠ 0 → χ j ≠ 0 → (χ j).natDegree ≤ (χ i).natDegree →
              ∃ c, Desingularization.NonarchimedeanAnalysis.AdditiveCurves.IsAdditiveCurveInClosure A c := by
            intro i j hij hi hj hle
            obtain ⟨γ, e, χ', hχ', hlt⟩ := Desingularization.NonarchimedeanAnalysis.AdditiveCurves.exists_isAdditiveRelation_map_shear_degree_lt (p := p) A χ hχ hij hi hj hle
            have hinj : Function.Injective (Desingularization.NonarchimedeanAnalysis.AdditiveCurves.shear p i j γ e) := by
              intro x y hxy
              rw [← Desingularization.NonarchimedeanAnalysis.AdditiveCurves.evalTuple_shearInvPolynomials_shear hij γ e x, ← Desingularization.NonarchimedeanAnalysis.AdditiveCurves.evalTuple_shearInvPolynomials_shear hij γ e y, hxy]
            obtain ⟨c', hc'⟩ := ihN _ (Desingularization.NonarchimedeanAnalysis.AdditiveCurves.infinite_map_of_injective A _ hinj hA) χ' hχ' (by omega)
            exact ⟨_, Desingularization.NonarchimedeanAnalysis.AdditiveCurves.isAdditiveCurveInClosure_of_map A _ _ (Desingularization.NonarchimedeanAnalysis.AdditiveCurves.evalTuple_shearInvPolynomials_shear hij γ e) (Desingularization.NonarchimedeanAnalysis.AdditiveCurves.shear_evalTuple_shearInvPolynomials hij γ e)
              (Desingularization.NonarchimedeanAnalysis.AdditiveCurves.evalTuple_shearInvPolynomials_add i j γ e) c' hc'⟩
          rcases le_total (χ j).natDegree (χ i).natDegree with hle | hle
          · exact go i j hij hi hj hle
          · exact go j i hij.symm hj hi hle
        · push Not at h2
          obtain ⟨i, hi⟩ : ∃ i, χ i ≠ 0 := by
            by_contra h; push Not at h; exact hχ.2.1 (funext h)
          refine Desingularization.NonarchimedeanAnalysis.AdditiveCurves.exists_isAdditiveCurveInClosure_of_eval_coord_eq_zero A hA i (χ i) hi (fun x hx => ?_) (ihm)
          have := hχ.2.2 x hx
          rw [Finset.sum_eq_single i (fun k _ hk => by rw [h2 i k hk.symm hi]; simp) (by simp)] at this
          exact this
    intro A hA
    by_cases hz : ∃ f : MvPolynomial (Fin (m + 1)) κ, f ≠ 0 ∧ ∀ x ∈ A, MvPolynomial.eval x f = 0
    · obtain ⟨f, hf0, hfA⟩ := hz
      obtain ⟨χ, hχ⟩ := Desingularization.NonarchimedeanAnalysis.AdditiveCurves.exists_isAdditiveRelation_of_eval_eq_zero A f hf0 hfA
      exact key _ A hA χ hχ (Nat.lt_succ_self _)
    · push Not at hz
      refine ⟨fun k => if k = 0 then X else 0, ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · intro k
        show Desingularization.NonarchimedeanAnalysis.AdditiveCurves.IsAdditive (if k = 0 then X else 0)
        split_ifs
        · exact Desingularization.NonarchimedeanAnalysis.AdditiveCurves.isAdditive_X
        · exact Desingularization.NonarchimedeanAnalysis.AdditiveCurves.isAdditive_zero
      · intro f hf a
        by_contra hne
        have h0 : f = 0 := by
          by_contra h0
          obtain ⟨x, hx, hx0⟩ := hz f h0
          exact hx0 (hf x hx)
        rw [h0] at hne; simp at hne

end Desingularization.LogResolution.AlgClosedValuedFields.AdditiveCurves

namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem zariskiClosureContainsAdditiveCurve {p : ℕ} [Fact p.Prime] : ZariskiClosureContainsAdditiveCurve.{u} p := by
  intro κ _ _ _ n A hA
  obtain ⟨c, hc0, hcadd, hcf⟩ := AdditiveCurves.exists_isAdditiveCurveInClosure_of_infinite (κ := κ) p n A hA
  exact ⟨c, hc0, hcadd, hcf⟩

end Desingularization.LogResolution.AlgClosedValuedFields
