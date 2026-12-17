import LargeCharacteristic.LocalInvariant.Improvement
import LargeCharacteristic.LocalInvariant.EqualRanks

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem ClassDD.isReductionProjection_of_projectionRank_eq_mu (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (h : projectionRank D φ = ClassDD.mu D) : IsReductionProjection D φ := by
  by_contra hnot
  obtain ⟨x, hx, P, hPm, hPd, hPχ, l, hl1, hl, hord⟩ :=
    LocalInvariant.exists_coeff_order_lt_of_not_isReductionProjection hD hφ hnot
  obtain ⟨φ', hφ', hlt⟩ :=
    LocalInvariant.exists_projectionRank_lt_of_coeff_order_lt hD hφ hx hPm hPd hPχ hl1 hl hord
  have := ClassDD.mu_le hφ'
  omega

theorem ClassDD.exists_projectionRank_eq_mu (hD : IsClassDD D) :
    ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D),
      IsProjection D φ ∧ projectionRank D φ = ClassDD.mu D := by
  obtain ⟨n, φ, hφ, -⟩ := hD.exists_projection
  have hne : {r : ℕ | ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D),
      IsProjection D φ ∧ projectionRank D φ = r}.Nonempty := ⟨_, n, φ, hφ, rfl⟩
  obtain ⟨m, ψ, hψ, hr⟩ := Nat.sInf_mem hne
  exact ⟨m, ψ, hψ, hr⟩

theorem ClassDD.exists_isReductionProjection (hD : IsClassDD D) :
    ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D),
      IsReductionProjection D φ ∧ projectionRank D φ = ClassDD.mu D := by
  obtain ⟨n, φ, hφ, h⟩ := ClassDD.exists_projectionRank_eq_mu hD
  exact ⟨n, φ, ClassDD.isReductionProjection_of_projectionRank_eq_mu hD hφ h, h⟩

theorem ClassDD.projectionRank_eq_mu (hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) :
    projectionRank D φ = ClassDD.mu D := by
  obtain ⟨n, ψ, hψ, h⟩ := ClassDD.exists_isReductionProjection hD
  rw [← h]
  exact LocalInvariant.projectionRank_eq_of_isReductionProjection hD hφ hψ

end LargeCharacteristic

end
