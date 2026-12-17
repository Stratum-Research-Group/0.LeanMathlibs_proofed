import Desingularization.SemistableReduction.SncBlowups.TaylorDerivation
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_eq_zero_of_etaleOver (P A : Subalgebra k K) (h : P ≤ A) (hE : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleInclusion P A h)
    (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    {M : Type u} [CommRing M] [Algebra k M] (σ : K →ₐ[k] M) (δ : K → M)
    (hadd : ∀ f g, δ (f + g) = δ f + δ g) (hmul : ∀ f g, δ (f * g) = σ f * δ g + σ g * δ f)
    (hP : ∀ p ∈ P, δ p = 0) : ∀ f, δ f = 0 := by
  letI : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.Etale P A := hE
  letI : Algebra A M := ((σ : K →+* M).comp A.val.toRingHom).toAlgebra
  letI : Algebra P M := ((σ : K →+* M).comp P.val.toRingHom).toAlgebra
  haveI : IsScalarTower P A M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let D' : Derivation P A M :=
    { toFun := fun a => δ (a : K)
      map_add' := fun a b => by simp only [Subalgebra.coe_add, hadd]
      map_smul' := fun p a => by
        show δ ((p : K) * (a : K)) = σ (p : K) * δ (a : K)
        rw [hmul, hP p p.2, mul_zero, add_zero]
      map_one_eq_zero' := by
        show δ 1 = 0
        have := hmul 1 1
        simp only [mul_one, map_one, one_mul] at this
        have h2 : δ 1 + δ 1 - δ 1 = δ 1 := by abel
        rw [← this, sub_self] at h2
        exact h2.symm
      leibniz' := fun a b => by
        show δ ((a : K) * (b : K)) = σ (a : K) * δ (b : K) + σ (b : K) * δ (a : K)
        exact hmul _ _ }
  have hA : ∀ a ∈ A, δ a = 0 := by
    intro a ha
    have h1 : D' ⟨a, ha⟩ = D'.liftKaehlerDifferential (KaehlerDifferential.D P A ⟨a, ha⟩) :=
      (Derivation.liftKaehlerDifferential_comp_D D' _).symm
    rw [Subsingleton.elim (KaehlerDifferential.D P A ⟨a, ha⟩) 0, map_zero] at h1
    exact h1
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have e1 := hmul (a / b) b
  rw [div_mul_cancel₀ a hb0, hA a ha, hA b hb, mul_zero, zero_add] at e1
  have hu : σ b * σ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  calc δ (a / b) = (σ b⁻¹ * σ b) * δ (a / b) := by rw [mul_comm (σ b⁻¹), hu, one_mul]
    _ = 0 := by rw [mul_assoc, ← e1, mul_zero]

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
