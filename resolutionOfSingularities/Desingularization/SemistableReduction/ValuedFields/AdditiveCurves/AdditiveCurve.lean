import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdditiveCurves
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ShearReduction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdditiveCurveDerivative
universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem good (p : ℕ) [Fact p.Prime] [CharP κ p] (n : ℕ) :
    ∀ A : AddSubgroup (Fin n → κ), (A : Set (Fin n → κ)).Infinite → ∃ c, IsAdmissible A c := by
  induction n with
  | zero =>
    intro A hA
    exact absurd (Set.subsingleton_of_subsingleton.finite) hA
  | succ m ihm =>
    have key : ∀ N, ∀ A : AddSubgroup (Fin (m + 1) → κ), (A : Set (Fin (m + 1) → κ)).Infinite →
        ∀ χ, IsRelated A χ → ∑ k, (χ k).natDegree < N → ∃ c, IsAdmissible A c := by
      intro N
      induction N with
      | zero => intro _ _ _ _ h; omega
      | succ N ihN =>
        intro A hA χ hχ hN
        by_cases h2 : ∃ i j, i ≠ j ∧ χ i ≠ 0 ∧ χ j ≠ 0
        · obtain ⟨i, j, hij, hi, hj⟩ := h2
          have go : ∀ i j, i ≠ j → χ i ≠ 0 → χ j ≠ 0 → (χ j).natDegree ≤ (χ i).natDegree →
              ∃ c, IsAdmissible A c := by
            intro i j hij hi hj hle
            obtain ⟨γ, e, χ', hχ', hlt⟩ := good_of_shear (p := p) A χ hχ hij hi hj hle
            have hinj : Function.Injective (shearHom p i j γ e) := by
              intro x y hxy
              rw [← shear_fst hij γ e x, ← shear_fst hij γ e y, hxy]
            obtain ⟨c', hc'⟩ := ihN _ (infinite_image A _ hinj hA) χ' hχ' (by omega)
            exact ⟨_, good_of_equiv A _ _ (shear_fst hij γ e) (shear_snd hij γ e)
              (shear_isAdditive i j γ e) c' hc'⟩
          rcases le_total (χ j).natDegree (χ i).natDegree with hle | hle
          · exact go i j hij hi hj hle
          · exact go j i hij.symm hj hi hle
        · push Not at h2
          obtain ⟨i, hi⟩ : ∃ i, χ i ≠ 0 := by
            by_contra h; push Not at h; exact hχ.2.1 (funext h)
          refine good_of_single A hA i (χ i) hi (fun x hx => ?_) (ihm)
          have := hχ.2.2 x hx
          rw [Finset.sum_eq_single i (fun k _ hk => by rw [h2 i k hk.symm hi]; simp) (by simp)] at this
          exact this
    intro A hA
    by_cases hz : ∃ f : MvPolynomial (Fin (m + 1)) κ, f ≠ 0 ∧ ∀ x ∈ A, MvPolynomial.eval x f = 0
    · obtain ⟨f, hf0, hfA⟩ := hz
      obtain ⟨χ, hχ⟩ := relation_of_vanishing A f hf0 hfA
      exact key _ A hA χ hχ (Nat.lt_succ_self _)
    · push Not at hz
      refine ⟨fun k => if k = 0 then X else 0, ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · intro k
        show IsAdditive (if k = 0 then X else 0)
        split_ifs
        · exact isAdditive_X
        · exact isAdditive_zero
      · intro f hf a
        by_contra hne
        have h0 : f = 0 := by
          by_contra h0
          obtain ⟨x, hx, hx0⟩ := hz f h0
          exact hx0 (hf x hx)
        rw [h0] at hne; simp at hne

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdditiveCurves

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem additiveCurve_exists {p : ℕ} [Fact p.Prime] : AdditiveCurve.{u} p := by
  intro κ _ _ _ n A hA
  obtain ⟨c, hc0, hcadd, hcf⟩ := AdditiveCurves.good (κ := κ) p n A hA
  exact ⟨c, hc0, hcadd, hcf⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
