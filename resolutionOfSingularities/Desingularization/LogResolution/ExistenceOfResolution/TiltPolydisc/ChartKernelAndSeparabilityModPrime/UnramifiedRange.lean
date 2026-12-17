import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.UnramifiedRange
open Polynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.comap_eq_of_isMinimal_over {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [Algebra.HasGoingDown R T] (P : Ideal T) [P.IsPrime] (c : R)
    (hmin : ∀ Q : Ideal T, Q.IsPrime → algebraMap R T c ∈ Q → Q ≤ P → P ≤ Q)
    (I : Ideal R) [I.IsPrime] (hc : c ∈ I) (hI : I ≤ P.comap (algebraMap R T)) :
    P.comap (algebraMap R T) = I := by
  have : P.LiesOver (P.comap (algebraMap R T)) := ⟨rfl⟩
  obtain ⟨Q, hQP, hQ, hlo⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := I) (q := P.comap (algebraMap R T)) P hI
  have hQI : Q.comap (algebraMap R T) = I := hlo.over.symm
  have hcQ : algebraMap R T c ∈ Q := by rw [← Ideal.mem_comap, hQI]; exact hc
  have hPQ := le_antisymm hQP (hmin Q hQ hcQ hQP)
  rw [← hPQ]; exact hQI

section
variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]
attribute [local instance] FractionRing.liftAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isSeparable_fractionRing_range_of_formallyUnramified [Algebra.EssFiniteType A K] [Algebra.FormallyUnramified A K] :
    Algebra.IsSeparable (FractionRing (Algebra.ofId A K).range) K := by
  set D := (Algebra.ofId A K).range
  have : Algebra.FormallyUnramified D K := Algebra.FormallyUnramified.of_restrictScalars A D K
  have : Algebra.EssFiniteType D K := Algebra.EssFiniteType.of_comp A D K
  have : Algebra.FormallyUnramified (FractionRing D) K :=
    Algebra.FormallyUnramified.of_restrictScalars D (FractionRing D) K
  have : Algebra.EssFiniteType (FractionRing D) K :=
    Algebra.EssFiniteType.of_comp D (FractionRing D) K
  exact Algebra.FormallyUnramified.isSeparable _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isAlgebraic_range_of_formallyUnramified [Algebra.EssFiniteType A K] [Algebra.FormallyUnramified A K] :
    Algebra.IsAlgebraic (Algebra.ofId A K).range K := by
  set D := (Algebra.ofId A K).range
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isSeparable_fractionRing_range_of_formallyUnramified (A := A) (K := K)
  have : Algebra.IsAlgebraic (FractionRing D) K := inferInstance
  have : Algebra.IsAlgebraic D (FractionRing D) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors D)
  exact Algebra.IsAlgebraic.trans D (FractionRing D) K

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isAlgebraic_range_of_formallyUnramified_of_isDomain {A X : Type*} [CommRing A] [CommRing X] [IsDomain X] [Algebra A X]
    [Algebra.EssFiniteType A X] [Algebra.FormallyUnramified A X] :
    Algebra.IsAlgebraic (Algebra.ofId A X).range X := by
  set L := FractionRing X
  have : Algebra.FormallyUnramified X L :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors X)
  have : Algebra.FormallyUnramified A L := Algebra.FormallyUnramified.comp A X L
  have : Algebra.EssFiniteType X L :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors X)
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.comp A X L
  have hL := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isAlgebraic_range_of_formallyUnramified (A := A) (K := L)
  set DX := (Algebra.ofId A X).range
  set DL := (Algebra.ofId A L).range
  have hmem : ∀ d : DX, algebraMap X L (d : X) ∈ DL := by
    rintro ⟨d, a, rfl⟩
    exact ⟨a, by simp [IsScalarTower.algebraMap_apply A X L]⟩
  let f : DX →+* DL :=
    RingHom.codRestrict ((algebraMap X L).comp (algebraMap DX X)) DL.toSubsemiring
      (fun d => hmem d)
  have hf : Function.Surjective f := by
    rintro ⟨y, a, rfl⟩
    refine ⟨⟨algebraMap A X a, a, rfl⟩, Subtype.ext ?_⟩
    change algebraMap X L (algebraMap A X a) = Algebra.ofId A L a
    rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply A X L]
  constructor
  intro x
  exact IsAlgebraic.of_ringHom_of_comp_eq f (algebraMap X L) (hL.isAlgebraic _) hf
    (IsFractionRing.injective X L) (by ext; rfl)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.UnramifiedRange
