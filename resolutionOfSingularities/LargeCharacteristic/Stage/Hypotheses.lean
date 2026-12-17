import LargeCharacteristic.Stage.Points
import LargeCharacteristic.Statement

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

variable {X : Scheme.{u}}

structure StageHypotheses (U₀ : Set X) (II : X.IdealSheafData) : Prop where
  regular : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)
  not_mem_support : ∀ x ∈ U₀, x ∉ II.support
  generize : ∀ x ∈ U₀, ∀ y : X, y ⤳ x → y ∈ U₀
  generic : ∀ x : X, (∀ y : X, y ⤳ x → y = x) → x ∉ II.support

variable {U₀ : Set X} {II : X.IdealSheafData}

theorem StageHypotheses.primesIn_le (h : StageHypotheses U₀ II) (U : X.affineOpens) :
    ∀ x ∈ primesIn U₀ U, ∀ y : Ideal Γ(X, U), y.IsPrime → y ≤ x → y ∈ primesIn U₀ U := by
  rintro _ ⟨y₀, hy₀, rfl⟩ y hy hle
  let P : PrimeSpectrum Γ(X, U) := ⟨y, hy⟩
  let z : U.1 := U.2.isoSpec.inv P
  have hz : U.2.primeIdealOf z = P := Scheme.inv_hom_apply U.2.isoSpec P
  have hspec : P ⤳ U.2.primeIdealOf y₀ := (PrimeSpectrum.le_iff_specializes _ _).1 hle
  have hzy : z ⤳ y₀ := by
    have h1 := hspec.map (U.2.isoSpec.inv.continuous)
    rwa [show U.2.isoSpec.inv (U.2.primeIdealOf y₀) = y₀ from
      Scheme.hom_inv_apply U.2.isoSpec y₀] at h1
  refine ⟨z, h.generize _ hy₀ _ (hzy.map continuous_subtype_val), ?_⟩
  rw [hz]

theorem StageHypotheses.primesIn_regular (h : StageHypotheses U₀ II) (U : X.affineOpens) :
    ∀ x ∈ primesIn U₀ U, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(U.2.primeIdealOf y).isPrime, ?_⟩
  have hreg := h.regular (y : X) hy
  have := U.2.isLocalization_stalk y
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (U.2.primeIdealOf y).asIdeal.primeCompl
      (X.presheaf.stalk (y : X)) (Localization.AtPrime (U.2.primeIdealOf y).asIdeal)).toRingEquiv

end LargeCharacteristic
