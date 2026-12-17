import Desingularization.Statements
import Desingularization.Theorems.SingularLocus
import Desingularization.Theorems.QuasiExcellentBases

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

theorem strictNormalCrossingsModelRingOfIntegers_of (h : LogResolutionRingOfIntegers.{u}) :
    StrictNormalCrossingsModelRingOfIntegers.{u} := by
  intro K _ _ X f _ _ _ T hT hreg
  let S : Set (PrimeSpectrum (NumberField.RingOfIntegers K)) := {y | y.asIdeal ∈ T}
  have hSf : S.Finite := (Finset.finite_toSet T).preimage fun a _ b _ hab => PrimeSpectrum.ext hab
  have hSc : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact hSf.isClosed_biUnion fun y hy =>
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).2 ((hT _ hy).1.isMaximal (hT _ hy).2)
  let B : TopologicalSpace.Closeds X := ⟨f.base ⁻¹' S, hSc.preimage f.base.hom.continuous⟩
  have hsing : singularLocus X ⊆ B := fun x hx => by
    by_contra hxT
    exact hx (hreg x hxT)
  have hint : interior (B : Set X) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    let η : PrimeSpectrum (NumberField.RingOfIntegers K) := ⟨⊥, Ideal.isPrime_bot⟩
    have hη : η ⤳ f x := (PrimeSpectrum.le_iff_specializes η (f x)).1 bot_le
    obtain ⟨x', hx', hfx'⟩ := Flat.generalizingMap f hη
    have hB : x' ∈ (B : Set X) := interior_subset (hx'.mem_open isOpen_interior hx)
    have hBT : (f x').asIdeal ∈ T := hB
    rw [hfx'] at hBT
    exact (hT _ hBT).2 rfl
  obtain ⟨J, W, π, hJ, hbl, hprop, hregW, hsnc, -, -⟩ := h K X f B hsing hint
  let U : X.Opens := ⟨(B : Set X)ᶜ, B.2.isOpen_compl⟩
  exact ⟨B, U, J, W, π, rfl, rfl, hJ, hbl, hprop, hregW,
    isIso_morphismRestrict_of_isBlowup hbl U (fun x hx hxJ => hx (hJ hxJ)), hsnc⟩

theorem strictNormalCrossingsModelRingOfIntegers_of_strictLogResolution (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hZ : IsQuasiExcellentRing (ULift.{u} ℤ))
    (hZF : ∀ x : Spec (CommRingCat.of (ULift.{u} ℤ)), HasFFiniteResidueFieldAt _ x) :
    StrictNormalCrossingsModelRingOfIntegers.{u} :=
  strictNormalCrossingsModelRingOfIntegers_of
    (logResolutionRingOfIntegers_of_int (logResolutionInt_of hS hQ hG hF hZ hZF))

end Desingularization
