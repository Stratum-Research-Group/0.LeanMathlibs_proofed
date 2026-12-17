import Mathlib

open TensorProduct

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | n + 1 =>
    have := isIntegrallyClosed_mvPolynomial_fin R n
    IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

theorem isIntegrallyClosed_mvPolynomial (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (σ : Type*) [Finite σ] :
    IsIntegrallyClosed (MvPolynomial σ R) := by
  have := isIntegrallyClosed_mvPolynomial_fin R (Nat.card σ)
  exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv R (Finite.equivFin σ)).symm.toRingEquiv

theorem exists_toIntegralClosure_eq_algebraMap {P E F : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing E] [Algebra P E]
    [Field F] [Algebra P F] [IsFractionRing P F] (y : E ⊗[P] integralClosure P F) :
    ∃ e : E, ((TensorProduct.toIntegralClosure P E F y : integralClosure E (E ⊗[P] F)) : E ⊗[P] F)
      = algebraMap E (E ⊗[P] F) e := by
  induction y with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ← ha, ← hb]; rfl⟩
  | tmul a b =>
    obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp b.2
    refine ⟨p • a, ?_⟩
    have : ((TensorProduct.toIntegralClosure P E F (a ⊗ₜ b) : integralClosure E (E ⊗[P] F)) : E ⊗[P] F)
        = a ⊗ₜ[P] (b : F) := rfl
    rw [this, ← hp, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp

theorem isIntegrallyClosed_of_etale (P E : Type*) [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing E] [IsDomain E]
    [Algebra P E] [Algebra.Etale P E] [Algebra.IsAlgebraic P E] : IsIntegrallyClosed E := by
  have : Module.Flat P E := inferInstance
  have : Module.IsTorsionFree P E := inferInstance
  have : FaithfulSMul P E := inferInstance
  let F := FractionRing P
  let M := Algebra.algebraMapSubmonoid E (nonZeroDivisors P)
  have l1 : IsLocalization M (E ⊗[P] F) := inferInstance
  have l2 : IsLocalization M (FractionRing E) := inferInstance
  let e : (E ⊗[P] F) ≃ₐ[E] FractionRing E := IsLocalization.algEquiv M _ _
  rw [isIntegrallyClosed_iff (FractionRing E)]
  intro x hx
  have hx' : IsIntegral E (e.symm x) := hx.map e.symm
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P) (S := E) (B := F)).2 ⟨_, hx'⟩
  obtain ⟨a, ha⟩ := exists_toIntegralClosure_eq_algebraMap (P := P) (E := E) (F := F) y
  refine ⟨a, ?_⟩
  rw [hy] at ha
  have h2 : e.symm x = algebraMap E (E ⊗[P] F) a := ha
  have h3 := congrArg e h2
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes] at h3
  exact h3.symm

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
