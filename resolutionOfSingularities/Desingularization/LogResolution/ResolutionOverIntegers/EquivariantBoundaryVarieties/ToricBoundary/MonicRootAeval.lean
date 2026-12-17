import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinInverseIntegral
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem exists_aeval_eq_of_monic_eval_eq_zero {K K' : Type u} [Field K] [Field K'] [Algebra K K'] {l : ℕ} (t : Fin l → K'ˣ)
    (ht : AlgebraicIndependent K (fun i => (t i : K')))
    (hadj : IntermediateField.adjoin K (Set.range fun i => (t i : K')) = ⊤) (z : K')
    (Pz : Polynomial K') (hPm : Pz.Monic)
    (hPc : ∀ i, Pz.coeff i ∈ Algebra.adjoin K (Set.range fun i => (t i : K'))) (hPz : Pz.eval z = 0) :
    ∃ P : MvPolynomial (Fin l) K, MvPolynomial.aeval (fun i => (t i : K')) P = z := by
  classical
  set x : Fin l → K' := fun i => (t i : K') with hxdef
  set Φ := ht.aevalEquivField with hΦ
  have hz' : z ∈ IntermediateField.adjoin K (Set.range x) := by rw [hadj]; trivial
  set ψ : FractionRing (MvPolynomial (Fin l) K) →+* K' :=
    (IntermediateField.adjoin K (Set.range x)).val.toRingHom.comp Φ.toAlgHom.toRingHom with hψ
  have hψalg : ∀ p, ψ (algebraMap _ _ p) = MvPolynomial.aeval x p := fun p =>
    ht.aevalEquivField_algebraMap_apply_coe p
  have hψinj : Function.Injective ψ := by
    intro a b h
    apply Φ.injective
    exact Subtype.ext h
  set w := Φ.symm ⟨z, hz'⟩ with hw
  have hψw : ψ w = z := by
    show ((Φ (Φ.symm ⟨z, hz'⟩) : IntermediateField.adjoin K (Set.range x)) : K') = z
    rw [AlgEquiv.apply_symm_apply]
  have hlift : ∀ i, ∃ p : MvPolynomial (Fin l) K, MvPolynomial.aeval x p = Pz.coeff i := by
    intro i
    have h : Pz.coeff i ∈ (MvPolynomial.aeval (R := K) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact hPc i
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp⟩
  choose pc hpc using hlift
  set n := Pz.natDegree with hn
  let Q : Polynomial (MvPolynomial (Fin l) K) :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (pc i) * Polynomial.X ^ (i : ℕ)
  have hQm : Q.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have hint : IsIntegral (MvPolynomial (Fin l) K) w := by
    refine ⟨Q, hQm, hψinj ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, hψw]
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin l) K) (FractionRing (MvPolynomial (Fin l) K))) =
        (MvPolynomial.aeval x).toRingHom := by
      exact RingHom.ext (fun p => hψalg p)
    rw [hcomp]
    simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hpc]
    have h0 := hPz
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, one_mul] at h0
    rw [← h0, Finset.sum_range, add_comm]
  obtain ⟨r, hr⟩ := UniqueFactorizationMonoid.integer_of_integral (A := MvPolynomial (Fin l) K)
    (K := FractionRing (MvPolynomial (Fin l) K)) hint
  refine ⟨r, ?_⟩
  rw [← hψalg, hr, hψw]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
