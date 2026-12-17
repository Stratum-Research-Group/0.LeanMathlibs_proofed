import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory

theorem eq_self_of_isInvariant {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [Field P] [Algebra k P]
    (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) (K' : Subfield P)
    (hB : ∀ h ∈ AffineSemistableModels.chartBasis k t j, η h ∈ K') (ψ : K' →+* PowerSeries K')
    (hk : ∀ (c : k) (x : K'), (x : P) = algebraMap k P c → ψ x = PowerSeries.C x)
    (ht : ∀ m : Fin n, (m : ℕ) < j → ∀ x : K', (x : P) = η (t m) → ψ x = PowerSeries.C x) :
    ∀ (x : K') (h : K), h ∈ AffineSemistableModels.chartBasis k t j → (x : P) = η h → ψ x = PowerSeries.C x := by
  intro x h hh
  revert x
  induction hh using IntermediateField.adjoin_induction with
  | mem a ha =>
    intro x hx
    obtain ⟨m, hm, rfl⟩ := ha
    exact ht m hm x hx
  | algebraMap c =>
    intro x hx
    exact hk c x (by rw [hx, AlgHom.commutes])
  | add a b ha hb iha ihb =>
    intro x hx
    have hx' : x = ⟨η a, hB a ha⟩ + ⟨η b, hB b hb⟩ := by
      apply Subtype.ext
      simp [hx, map_add]
    rw [hx', map_add, map_add, iha _ rfl, ihb _ rfl]
  | mul a b ha hb iha ihb =>
    intro x hx
    have hx' : x = ⟨η a, hB a ha⟩ * ⟨η b, hB b hb⟩ := by
      apply Subtype.ext
      simp [hx, map_mul]
    rw [hx', map_mul, map_mul, iha _ rfl, ihb _ rfl]
  | inv a ha iha =>
    intro x hx
    set y : K' := ⟨η a, hB a ha⟩ with hy
    have hx' : x = y⁻¹ := by
      apply Subtype.ext
      simp [hy, hx, map_inv₀]
    have hyC : ψ y = PowerSeries.C y := iha _ rfl
    rw [hx']
    by_cases h0 : y = 0
    · simp [h0]
    · have h1 : ψ y⁻¹ * ψ y = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      have h2 : PowerSeries.C y * PowerSeries.C y⁻¹ = (1 : PowerSeries K') := by
        rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      calc ψ y⁻¹ = ψ y⁻¹ * (PowerSeries.C y * PowerSeries.C y⁻¹) := by rw [h2, mul_one]
        _ = (ψ y⁻¹ * ψ y) * PowerSeries.C y⁻¹ := by rw [hyC, mul_assoc]
        _ = PowerSeries.C y⁻¹ := by rw [h1, one_mul]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
