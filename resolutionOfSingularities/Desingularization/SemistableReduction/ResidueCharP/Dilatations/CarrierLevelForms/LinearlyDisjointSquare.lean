import Mathlib
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearlyDisjointSquare

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LinearlyDisjointSquares

open TensorProduct Desingularization.SemistableReduction.LevelSubrings.EtaleDescent

section
variable {R A S B : Type u} [CommRing R] [CommRing A] [CommRing S] [CommRing B] [Algebra R A] [Algebra R S] [Algebra A B]
  [Algebra S B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R S B]

theorem faithfullyFlat_of_isLinearlyDisjointSquare (hg : Function.Injective (algebraMap R S)) (hH : IsLinearlyDisjointSquare R A S B)
    (hsurj : ∀ b : B, ∃ (n : ℕ) (a : Fin n → A) (s : Fin n → S), b = ∑ i, algebraMap A B (a i) * algebraMap S B (s i)) :
    Module.FaithfullyFlat S B := by
  have := Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.faithfullyFlat_of_isLinearlyDisjointSquare hg hH
  let E : A ⊗[R] S ≃ₐ[A] B := AlgEquiv.ofBijective (squareTensorLift R A S B) (squareTensorLift_bijective hH hsurj)
  let e : S ⊗[R] A ≃+* B := (Algebra.TensorProduct.comm R S A).toRingEquiv.trans E.toRingEquiv
  have he : ∀ s : S, e (s ⊗ₜ 1) = algebraMap S B s := fun s => by
    show squareTensorLift R A S B (Algebra.TensorProduct.comm R S A (s ⊗ₜ 1)) = _
    rw [Algebra.TensorProduct.comm_tmul, squareTensorLift_tmul, map_one, one_mul]
  let l : B ≃ₗ[S] S ⊗[R] A :=
    LinearEquiv.symm { e.toAddEquiv with
      map_smul' := fun s x => by
        show e (s • x) = s • e x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, he] }
  exact Module.FaithfullyFlat.of_linearEquiv S (S ⊗[R] A) l
end

theorem exists_isPrime_comap_eq_of_linearIndep_square {R A S B : Type u} [CommRing R] [CommRing A] [CommRing S] [CommRing B] (f : R →+* A) (g : R →+* S)
    (p : A →+* B) (q : S →+* B) (hcomm : p.comp f = q.comp g) (hg : Function.Injective g)
    (hH : ∀ s : Finset A, ∃ (m : ℕ) (e : Fin (m + 1) → A) (u : A → Fin (m + 1) → R), e 0 = 1 ∧ (∀ a ∈ s, a = ∑ j, f (u a j) * e j) ∧
      ∀ w : Fin (m + 1) → S, ∑ j, p (e j) * q (w j) = 0 → ∀ j, w j = 0)
    (hsurj : ∀ b : B, ∃ (n : ℕ) (a : Fin n → A) (s : Fin n → S), b = ∑ i, p (a i) * q (s i))
    (Q : Ideal S) (hQ : Q.IsPrime) : ∃ P : Ideal B, P.IsPrime ∧ P.comap q = Q := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := p.toAlgebra
  let _ := q.toAlgebra
  let _ := (p.comp f).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hcomm x
  have := faithfullyFlat_of_isLinearlyDisjointSquare (R := R) (A := A) (S := S) (B := B) hg (fun s => by
    obtain ⟨m, e, u, h0, h1, h2⟩ := hH s
    exact ⟨m, e, u, h0, fun a ha => h1 a ha, h2⟩) hsurj
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := B) Q
  exact ⟨P, hP, hPQ.over.symm⟩

open MvPowerSeries in
theorem eval₂Hom_X_injective_of_constantCoeff {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* MvPowerSeries σ S) (ι : R → S) (h00 : ∀ a, ι a = 0 → a = 0)
    (h0 : ∀ a, constantCoeff (φ a) = ι a) :
    Function.Injective (MvPolynomial.eval₂Hom φ (fun i => (X i : MvPowerSeries σ S))) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hne
  obtain ⟨α, hα, hmin⟩ := Finset.exists_min_image P.support (fun d => d.degree) (MvPolynomial.support_nonempty.mpr hne)
  have hmon : ∀ β : σ →₀ ℕ, (∏ i ∈ β.support, (X i : MvPowerSeries σ S) ^ β i) = monomial β (1 : S) := by
    intro β
    have h := MvPolynomial.coe_monomial (R := S) β 1
    rw [← h, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  have h1 := congrArg (coeff α) hP
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, map_sum, map_zero, Finset.sum_eq_single α] at h1
  · rw [hmon, coeff_mul_monomial, if_pos le_rfl, tsub_self, mul_one, coeff_zero_eq_constantCoeff_apply, h0] at h1
    exact (MvPolynomial.mem_support_iff.mp hα) (h00 _ h1)
  · intro β hβ hβα
    rw [hmon, coeff_mul_monomial]
    split_ifs with hle
    · exfalso
      have h2 := hmin β hβ
      have h3 : β.degree ≤ α.degree := Finsupp.degree_mono hle
      apply hβα
      have h4 : (α - β).degree = 0 := by
        have : α = (α - β) + β := (tsub_add_cancel_of_le hle).symm
        have h5 : α.degree = (α - β).degree + β.degree := by
          conv_lhs => rw [this]
          exact map_add _ _ _
        omega
      have h6 : α - β = 0 := (Finsupp.degree_eq_zero_iff _).mp h4
      have : α = (α - β) + β := (tsub_add_cancel_of_le hle).symm
      rw [h6, zero_add] at this
      exact this.symm
    · rfl
  · intro h; exact absurd hα h

end Desingularization.SemistableReduction.LevelIdeals.LinearlyDisjointSquares
