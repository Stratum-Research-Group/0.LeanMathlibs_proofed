import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LaurentMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k L M : Type u} [CommRing k] [Field L] [Algebra k L] [Field M] [Algebra k M] {η : Subalgebra k L}
  (ψ : η →ₐ[k] M)

theorem map_inv_of_isUnitIn {u : L} (hu : IsUnitIn η u) : ψ ⟨u⁻¹, hu.2.2⟩ = (ψ ⟨u, hu.1⟩)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  have hprod : (⟨u, hu.1⟩ : η) * ⟨u⁻¹, hu.2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hu.2.1)
  rw [hprod, map_one]

theorem map_zpow_of_isUnitIn {u : L} (hu : IsUnitIn η u) (z : ℤ) : ∃ h : u ^ z ∈ η, ψ ⟨u ^ z, h⟩ = (ψ ⟨u, hu.1⟩) ^ z := by
  cases z with
  | ofNat n =>
    have hm : u ^ (Int.ofNat n) ∈ η := by simpa using η.pow_mem hu.1 n
    refine ⟨hm, ?_⟩
    have heq : (⟨u ^ (Int.ofNat n), hm⟩ : η) = ⟨u, hu.1⟩ ^ n := Subtype.ext (by simp)
    rw [heq, map_pow]; simp
  | negSucc n =>
    have h1 : u ^ (Int.negSucc n) = (u⁻¹) ^ (n + 1) := by rw [zpow_negSucc, inv_pow]
    have hm : u ^ (Int.negSucc n) ∈ η := by rw [h1]; exact η.pow_mem hu.2.2 _
    refine ⟨hm, ?_⟩
    have heq : (⟨u ^ (Int.negSucc n), hm⟩ : η) = ⟨u⁻¹, hu.2.2⟩ ^ (n + 1) := Subtype.ext (by simp [h1])
    rw [heq, map_pow, map_inv_of_isUnitIn ψ hu, zpow_negSucc, inv_pow]

theorem map_laurentMonomial {n : ℕ} {t : Fin n → L} (hu : ∀ i, IsUnitIn η (t i)) (m : Fin n → ℤ) :
    ∃ h : laurentMonomial t m ∈ η, ψ ⟨_, h⟩ = laurentMonomial (fun i => ψ ⟨t i, (hu i).1⟩) m := by
  classical
  have key : ∀ s : Finset (Fin n), ∃ h : ∏ i ∈ s, t i ^ m i ∈ η,
      ψ ⟨_, h⟩ = ∏ i ∈ s, (ψ ⟨t i, (hu i).1⟩) ^ m i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using η.one_mem, by
        have h0 : (⟨∏ i ∈ (∅ : Finset (Fin n)), t i ^ m i, by simpa using η.one_mem⟩ : η) = 1 :=
          Subtype.ext (by simp)
        rw [h0, map_one]; simp⟩
    | insert a s ha ih =>
      obtain ⟨h1, e1⟩ := map_zpow_of_isUnitIn ψ (hu a) (m a)
      obtain ⟨h2, e2⟩ := ih
      have hm : ∏ i ∈ insert a s, t i ^ m i ∈ η := by
        rw [Finset.prod_insert ha]; exact η.mul_mem h1 h2
      refine ⟨hm, ?_⟩
      have heq : (⟨_, hm⟩ : η) = ⟨t a ^ m a, h1⟩ * ⟨_, h2⟩ :=
        Subtype.ext (by simp [Finset.prod_insert ha])
      rw [heq, map_mul, e1, e2, Finset.prod_insert ha]
  exact key Finset.univ

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
