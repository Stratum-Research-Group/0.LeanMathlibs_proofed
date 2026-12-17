import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPolynomialModNat
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricFlatDimension
universe w
open IsLocalRing

theorem ringKrullDim_eq_height_add_of_flat (hD : RingKrullDimEqAddClosedFiberOfFlat.{w}) {P B : Type w} [CommRing P] [CommRing B] [IsNoetherianRing P]
    [IsLocalRing B] [IsNoetherianRing B] (f : P →+* B) (hf : f.Flat) (w : Ideal P) [w.IsPrime]
    (hw : (maximalIdeal B).comap f = w) :
    ringKrullDim B = (w.height : WithBot ℕ∞) + ringKrullDim (B ⧸ w.map f) := by
  let A := Localization.AtPrime w
  have hu : ∀ y : w.primeCompl, IsUnit (f y) := by
    intro y
    by_contra hy
    have hm : (y : P) ∈ (maximalIdeal B).comap f := (mem_maximalIdeal _).2 hy
    rw [hw] at hm
    exact y.2 hm
  let g : A →+* B := IsLocalization.lift (M := w.primeCompl) (S := A) hu
  have hgf : g.comp (algebraMap P A) = f := IsLocalization.lift_comp hu
  letI : Algebra P B := f.toAlgebra
  letI : Algebra A B := g.toAlgebra
  haveI : IsScalarTower P A B :=
    IsScalarTower.of_algebraMap_eq (fun x => (RingHom.congr_fun hgf x).symm)
  haveI : Module.Flat P B := RingHom.flat_algebraMap_iff.mp hf
  haveI : Module.Flat A B :=
    (Module.flat_iff_of_isLocalization A w.primeCompl B).mpr inferInstance
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing w.primeCompl A inferInstance
  have hmax : (maximalIdeal A).map (algebraMap A B) = w.map f := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    exact congrArg (fun φ : P →+* B => w.map φ) hgf
  haveI : IsLocalHom (algebraMap A B) := by
    refine ((local_hom_TFAE (algebraMap A B)).out 1 3).mpr ?_
    rw [hmax, Ideal.map_le_iff_le_comap, hw]
  have h := hD A B
  rw [hmax, IsLocalization.AtPrime.ringKrullDim_eq_height w A] at h
  exact h

end ToricFlatDimension
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricFlatDimension
universe w'
open IsLocalRing

theorem quotientMk_mem_maximalIdeal_iff {R : Type w'} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≤ maximalIdeal R)
    [IsLocalRing (R ⧸ I)] (y : R) :
    Ideal.Quotient.mk I y ∈ maximalIdeal (R ⧸ I) ↔ y ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
  constructor
  · intro hu
    by_contra hy
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hb
    have h1 : y * b' - 1 ∈ maximalIdeal R := hI hb
    have h2 : y * b' ∈ maximalIdeal R :=
      Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hy))
    have h3 : (1 : R) ∈ maximalIdeal R := by simpa using (maximalIdeal R).sub_mem h2 h1
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h3)
  · intro hu
    exact hu.map _

variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w'} [CommRing S]
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPolynomialReduction in
theorem isScalarTower_toricPolynomialEval (T : ToricFPair p Q c S) :
    letI := algebraMonoidAlgebra T
    letI := (toricPolynomialEval T).toAlgebra
    IsScalarTower (AddMonoidAlgebra ULiftInt.{w'} Q) (ToricPolynomialRing ULiftInt.{w'} Q c) S := by
  letI := algebraMonoidAlgebra T
  letI := (toricPolynomialEval T).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun a => by
    show _ = toricPolynomialEval T (MvPolynomial.C a)
    simp [toricPolynomialEval]

end ToricFlatDimension
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
