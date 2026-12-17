import LargeCharacteristic.LocalInvariant.SemicontinuityProof

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

universe u

variable {D D₂ : Type u} [CommRing D] [IsLocalRing D] [CommRing D₂] [IsLocalRing D₂]

theorem sc1_isClassDD_mu_le (hD : IsClassDD D) (p : ℕ) [Fact p.Prime] [CharP (ResidueField D) p]
    (y : Ideal D) [y.IsPrime]
    (hy : ringKrullDim (D ⧸ y) = 1) (hinf : Infinite (ResidueField (Localization.AtPrime y)))
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι) :
    IsClassDD D₂ ∧ ClassDD.mu D₂ ≤ ClassDD.mu D := by
  exact semicontinuityProof_isClassDD_mu_le hD p y hι

theorem sc1_inv_of_mu_eq (hD : IsClassDD D) {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p] {N : ℕ}
    [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) (y : Ideal D) [y.IsPrime] (hy : ringKrullDim (D ⧸ y) = 1)
    (hinf : Infinite (ResidueField (Localization.AtPrime y)))
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι)
    (hmu : ClassDD.mu D₂ = ClassDD.mu D) :
    ClassDD.inv D g ≤ ClassDD.inv D₂ g ∧
      (ClassDD.inv D₂ g = ClassDD.inv D g ↔ ClassDD.pStar D g ≤ y) ∧
      (ClassDD.inv D₂ g = ClassDD.inv D g →
        (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a =
          (ClassDD.dIdeal D g a).map (ι.comp (algebraMap D (Localization.AtPrime y)))) ∧
        ClassDD.pStar D₂ g =
          (ClassDD.pStar D g).map (ι.comp (algebraMap D (Localization.AtPrime y)))) := by
  exact semicontinuityProof_inv_of_mu_eq hD g hg hdim y hy hι hmu

theorem sc1_mu_eq_of_le (hD : IsClassDD D) {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p] {N : ℕ}
    [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) (y : Ideal D) [y.IsPrime] (hy : ringKrullDim (D ⧸ y) = 1)
    (hinf : Infinite (ResidueField (Localization.AtPrime y)))
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι)
    (hle : ClassDD.pStar D g ≤ y) : ClassDD.mu D₂ = ClassDD.mu D := by
  exact semicontinuityProof_mu_eq_of_le hD g hg hdim y hy hι hle

theorem sc1_pStar_mu (hD : IsClassDD D) {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p] {N : ℕ}
    [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) (y : Ideal D) [y.IsPrime] (hy : y = ClassDD.pStar D g)
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι) :
    IsClassDD D₂ ∧ ClassDD.mu D₂ = ClassDD.mu D := by
  exact ⟨(semicontinuityProof_pStar hD g hg hdim y hy hι).1,
    (semicontinuityProof_pStar hD g hg hdim y hy hι).2.1⟩

theorem sc1_pStar_inv (hD : IsClassDD D) {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p] {N : ℕ}
    [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) (y : Ideal D) [y.IsPrime] (hy : y = ClassDD.pStar D g)
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι)
    (hmu : ClassDD.mu D₂ = ClassDD.mu D) :
    ClassDD.inv D₂ g = ClassDD.inv D g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a =
        (ClassDD.dIdeal D g a).map (ι.comp (algebraMap D (Localization.AtPrime y)))) ∧
      ClassDD.pStar D₂ g = maximalIdeal D₂ := by
  exact (semicontinuityProof_pStar hD g hg hdim y hy hι).2.2

end LocalInvariant

end LargeCharacteristic

end
