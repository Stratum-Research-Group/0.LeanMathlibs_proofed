import LargeCharacteristic.ClassDD
import LargeCharacteristic.MonicSystem

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped ENNReal

section CharacteristicSystem

variable (D : Type*) [CommRing D] [IsLocalRing D] {σ : Type*}

def projectionCharpoly (φ : MvPowerSeries σ (ResidueField D) →+* D) (x : D) :
    Polynomial (FractionRing (MvPowerSeries σ (ResidueField D))) := by
  classical
  letI := φ.toAlgebra
  haveI : IsDomain (MvPowerSeries σ (ResidueField D)) := NoZeroDivisors.to_isDomain _
  exact if h : Module.Finite (MvPowerSeries σ (ResidueField D)) D then
    (haveI := h; genericCharpoly (MvPowerSeries σ (ResidueField D)) D x) else 1

structure IsCharacteristicSystem {ι : Type*} (φ : MvPowerSeries σ (ResidueField D) →+* D)
    (x : ι → D) (f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι) : Prop where
  deg_eq : f.deg = projectionRank D φ
  map_eq : ∀ i, (f.f i).map (algebraMap (MvPowerSeries σ (ResidueField D))
    (FractionRing (MvPowerSeries σ (ResidueField D)))) = projectionCharpoly D φ (x i)

end CharacteristicSystem

variable (D : Type*) [CommRing D] [IsLocalRing D]

structure WeightedProjection where

  n : ℕ

  φ : MvPowerSeries (Fin n) (ResidueField D) →+* D
  isProjection : IsProjection D φ

  w : Fin n → ℝ
  w_nonneg : ∀ s, 0 ≤ w s

  m : ℕ

  x : Fin m → D
  surjective_eval : Function.Surjective (MvPolynomial.eval₂Hom φ x)

  system : MonicSystem (MvPowerSeries (Fin n) (ResidueField D)) (Fin m)
  isCharacteristicSystem : IsCharacteristicSystem D φ x system
  admissible : system.Admissible 0 (Centre.standard w w_nonneg)

namespace WeightedProjection

variable {D}

def centre (F : WeightedProjection D) : Centre (Fin F.n) (ResidueField D) :=
  Centre.standard F.w F.w_nonneg

def ideal (F : WeightedProjection D) (a : ℝ) : Ideal D :=
  Ideal.span (Set.range F.x) ⊔ (F.centre.ideal a).map F.φ

end WeightedProjection

namespace ClassDD

variable {N : ℕ}

def inv (g : Gauge N) : ℝ≥0∞ :=
  ⨅ F : WeightedProjection D, ENNReal.ofReal (g.psi F.w)

def io (g : Gauge N) : Lex (ℕᵒᵈ × ℝ≥0∞) :=
  toLex (OrderDual.toDual (ClassDD.mu D), ClassDD.inv D g)

def dIdeal (g : Gauge N) (a : ℝ) : Ideal D :=
  ⨅ (F : WeightedProjection D) (_ : ENNReal.ofReal (g.psi F.w) = ClassDD.inv D g), F.ideal a

def pStar (g : Gauge N) : Ideal D :=
  (ClassDD.dIdeal D g 1).radical

end ClassDD

namespace LocalInvariant

structure IsLocalCompletion {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (ι : A →+* B) : Prop where
  isAdicComplete : IsAdicComplete (maximalIdeal B) B
  comap_pow : ∀ k : ℕ, (maximalIdeal B ^ k).comap ι = maximalIdeal A ^ k
  surjective_mod_pow : ∀ k : ℕ,
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal B ^ k)).comp ι)

end LocalInvariant

end LargeCharacteristic

end
