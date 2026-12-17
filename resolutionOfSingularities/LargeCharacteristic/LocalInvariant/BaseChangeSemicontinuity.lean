import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.LocalInvariant.BaseChange
import LargeCharacteristic.LocalInvariant.Semicontinuity
import LargeCharacteristic.LocalInvariant.Completion

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped ENNReal

universe u

section BaseChange

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [IsLocalRing O₁] [IsNoetherianRing O₁] [CommRing O₂]
  [IsLocalRing O₂] [IsNoetherianRing O₂] [CommRing D₁] [IsLocalRing D₁] [CommRing D₂]
  [IsLocalRing D₂] {p : ℕ} [Fact p.Prime] [CharP (ResidueField D₁) p] [CharP (ResidueField D₂) p]
  {N : ℕ} [NeZero N]

open Classical in

theorem ClassDD.io_eq_of_fs (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) (g : Gauge N)
    (hg : g.Good p) (hdim₁ : ringKrullDim D₁ < N) (hdim₂ : ringKrullDim D₂ < N) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁) (hb : IsPBasis p (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0) :
    ClassDD.io D₂ g = ClassDD.io D₁ g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a = (ClassDD.dIdeal D₁ g a).map θ) ∧
      ClassDD.pStar D₂ g = (ClassDD.pStar D₁ g).map θ := by
  obtain ⟨n, φ₁, s, e, φ₂, θ₀, j, hφ₁, hφ₂, hs, hθ₀, hcomp, htr⟩ :=
    LocalInvariant.exists_tayMap_of_fs hD₁ hD₂ ρ hι₁ hι₂ hflat hθ hS b hb d hd
  exact LocalInvariant.io_eq_of_isTayMap hD₁ hD₂ g hg hdim₁ hdim₂ θ hφ₁ hs hφ₂ hθ₀ hcomp htr

theorem ClassDD.io_eq_of_sep (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) (g : Gauge N)
    (hg : g.Good p) (hdim₁ : ringKrullDim D₁ < N) (hdim₂ : ringKrullDim D₂ < N) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂) (hj : IsPSeparable p (ResidueField.map ρ)) :
    ClassDD.io D₂ g = ClassDD.io D₁ g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a = (ClassDD.dIdeal D₁ g a).map θ) ∧
      ClassDD.pStar D₂ g = (ClassDD.pStar D₁ g).map θ := by
  obtain ⟨n, φ₁, φ₂, j, hφ₁, hφ₂, hj', hcomp, htr⟩ :=
    LocalInvariant.exists_sepMap_of_sep hD₁ hD₂ ρ hι₁ hι₂ hflat hθ hS hj
  exact LocalInvariant.io_eq_of_isPSeparable hD₁ hD₂ g hg hdim₁ hdim₂ θ hφ₁ hφ₂ hj' hcomp htr

end BaseChange

section Semicontinuity

variable {D D₂ : Type u} [CommRing D] [IsLocalRing D] [CommRing D₂] [IsLocalRing D₂]
  {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p] {N : ℕ} [NeZero N]

theorem ClassDD.sc1 (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p) (hdim : ringKrullDim D < N)
    (y : Ideal D) [y.IsPrime] (hy : ringKrullDim (D ⧸ y) = 1)
    (hinf : Infinite (ResidueField (Localization.AtPrime y)))
    {ι : Localization.AtPrime y →+* D₂} (hι : LocalInvariant.IsLocalCompletion ι) :
    IsClassDD D₂ ∧ ClassDD.io D g ≤ ClassDD.io D₂ g ∧
      (ClassDD.io D₂ g = ClassDD.io D g ↔ ClassDD.pStar D g ≤ y) ∧
      (ClassDD.io D₂ g = ClassDD.io D g →
        (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a =
          (ClassDD.dIdeal D g a).map (ι.comp (algebraMap D (Localization.AtPrime y)))) ∧
        ClassDD.pStar D₂ g =
          (ClassDD.pStar D g).map (ι.comp (algebraMap D (Localization.AtPrime y)))) := by
  obtain ⟨hD₂, hmu⟩ := LocalInvariant.sc1_isClassDD_mu_le hD p y hy hinf hι
  rcases Nat.lt_or_eq_of_le hmu with hlt | heq
  · have hnot : ¬ ClassDD.pStar D g ≤ y := fun h => by
      have := LocalInvariant.sc1_mu_eq_of_le hD g hg hdim y hy hinf hι h
      omega
    have hne : ClassDD.io D₂ g ≠ ClassDD.io D g := fun h => by
      simp only [ClassDD.io, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at h
      omega
    refine ⟨hD₂, ?_, ⟨fun h => absurd h hne, fun h => absurd h hnot⟩, fun h => absurd h hne⟩
    unfold ClassDD.io
    rw [Prod.Lex.toLex_le_toLex]
    exact Or.inl (OrderDual.toDual_lt_toDual.mpr hlt)
  · obtain ⟨hle, hiff, himp⟩ := LocalInvariant.sc1_inv_of_mu_eq hD g hg hdim y hy hinf hι heq
    have hio : ClassDD.io D₂ g = ClassDD.io D g ↔ ClassDD.inv D₂ g = ClassDD.inv D g := by
      simp only [ClassDD.io, toLex_inj, Prod.mk.injEq, heq, true_and]
    refine ⟨hD₂, ?_, hio.trans hiff, fun h => himp (hio.mp h)⟩
    unfold ClassDD.io
    rw [Prod.Lex.toLex_le_toLex]
    exact Or.inr ⟨by rw [heq], hle⟩

theorem ClassDD.sc1_pStar (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) (y : Ideal D) [y.IsPrime] (hy : y = ClassDD.pStar D g)
    {ι : Localization.AtPrime y →+* D₂} (hι : LocalInvariant.IsLocalCompletion ι) :
    IsClassDD D₂ ∧ ClassDD.io D₂ g = ClassDD.io D g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a =
        (ClassDD.dIdeal D g a).map (ι.comp (algebraMap D (Localization.AtPrime y)))) ∧
      ClassDD.pStar D₂ g = maximalIdeal D₂ := by
  obtain ⟨hD₂, hmu⟩ := LocalInvariant.sc1_pStar_mu hD g hg hdim y hy hι
  obtain ⟨hinv, hd, hP⟩ := LocalInvariant.sc1_pStar_inv hD g hg hdim y hy hι hmu
  refine ⟨hD₂, ?_, hd, hP⟩
  simp only [ClassDD.io, hmu, hinv]

end Semicontinuity

end LargeCharacteristic

end
