import Mathlib

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem isIntegrallyClosed_mvPolynomial_fin (K : Type u) [CommRing K] [IsDomain K] [IsIntegrallyClosed K] :
    ∀ r : ℕ, IsIntegrallyClosed (MvPolynomial (Fin r) K)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.toRingEquiv
  | r + 1 => by
    have := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isIntegrallyClosed_mvPolynomial_fin K r
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv K r).symm.toRingEquiv

noncomputable def natToInt (r : ℕ) : (Fin r →₀ ℕ) →+ (Fin r → ℤ) where
  toFun e i := (e i : ℤ)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem natToInt_injective (r : ℕ) : Function.Injective (natToInt r) := by
  intro a b h
  ext i
  have := congrFun h i
  simpa [natToInt] using this

noncomputable def laurentInclusion (K : Type u) [CommRing K] (r : ℕ) :
    MvPolynomial (Fin r) K →+* AddMonoidAlgebra K (Fin r → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom K (natToInt r)

theorem laurentInclusion_single (K : Type u) [CommRing K] (r : ℕ) (e : Fin r →₀ ℕ) (c : K) :
    laurentInclusion K r (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (natToInt r e) c :=
  AddMonoidAlgebra.mapDomain_single

theorem isIntegrallyClosed_laurentPolynomial_fin (K : Type u) [CommRing K] [IsDomain K] [IsIntegrallyClosed K] (r : ℕ) :
    IsIntegrallyClosed (AddMonoidAlgebra K (Fin r → ℤ)) := by
  classical
  have := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isIntegrallyClosed_mvPolynomial_fin K r
  let := (laurentInclusion K r).toAlgebra
  set m : MvPolynomial (Fin r) K := AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun _ => 1) 1
  have hm : laurentInclusion K r m = AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 := by
    rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.laurentInclusion_single]; congr 1
  have hunit : ∀ j : ℕ, IsUnit (laurentInclusion K r (m ^ j)) := by
    intro j
    rw [map_pow, hm]
    refine IsUnit.pow j ⟨⟨AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1,
      AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1, ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, mul_one]; congr 1
    · rw [AddMonoidAlgebra.single_mul_single, mul_one]; congr 1
  have hloc : IsLocalization (Submonoid.powers m) (AddMonoidAlgebra K (Fin r → ℤ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, j, rfl⟩; exact hunit j
    · intro z

      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a ∈ z.coeff.support, ∀ i, 0 ≤ a i + N := by
        refine ⟨∑ a ∈ z.coeff.support, ∑ i, (a i).natAbs, fun a ha i => ?_⟩
        have h1 : (a i).natAbs ≤ ∑ i, (a i).natAbs :=
          Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 : ∑ i, (a i).natAbs ≤ ∑ a ∈ z.coeff.support, ∑ i, (a i).natAbs :=
          Finset.single_le_sum (f := fun a => ∑ i, (a i).natAbs) (fun _ _ => Nat.zero_le _) ha
        omega
      let sh : (Fin r → ℤ) → (Fin r →₀ ℕ) := fun a => Finsupp.equivFunOnFinite.symm fun i => (a i + N).toNat
      refine ⟨⟨∑ a ∈ z.coeff.support, AddMonoidAlgebra.single (sh a) (z.coeff a), ⟨m ^ N, N, rfl⟩⟩, ?_⟩
      change z * laurentInclusion K r (m ^ N) = laurentInclusion K r _
      rw [map_sum, map_pow, hm]
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single z]
      rw [Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.laurentInclusion_single, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      ext i
      have := hN a ha i
      simp [sh, natToInt]
      omega
    · intro x y hxy
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; exact AddMonoidAlgebra.mapDomain_injective (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.natToInt_injective r) hxy⟩
  have hle : Submonoid.powers m ≤ nonZeroDivisors (MvPolynomial (Fin r) K) := by
    rw [Submonoid.powers_le]
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    have := hunit 1
    rw [pow_one, h0, map_zero] at this
    exact not_isUnit_zero this
  exact isIntegrallyClosed_of_isLocalization (AddMonoidAlgebra K (Fin r → ℤ)) (Submonoid.powers m) hle

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
