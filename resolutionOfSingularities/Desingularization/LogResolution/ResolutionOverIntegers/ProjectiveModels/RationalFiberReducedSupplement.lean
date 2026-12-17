import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RationalFiberReduced
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputsSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RationalFiberReducedSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalBaseChange.isLocalization_intCastRat :
    let := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}.hom.toAlgebra
    IsLocalization (nonZeroDivisors _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u} := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}.hom.toAlgebra
  have halg : ∀ n : _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}, (algebraMap _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u} n) = ULift.up ((n.down : ℤ) : ℚ) :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    rw [mem_nonZeroDivisors_iff_ne_zero] at hn
    have hn' : (n.down : ℚ) ≠ 0 := by
      intro h
      apply hn
      ext
      simpa using h
    refine ⟨⟨ULift.up (n.down : ℚ), ULift.up ((n.down : ℚ)⁻¹), ?_, ?_⟩, ?_⟩
    · ext; simp [hn']
    · ext; simp [hn']
    · rfl
  · rintro ⟨q⟩
    have hd : ((q.den : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) ∈ nonZeroDivisors _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h
      have := congrArg ULift.down h
      simp at this
    refine ⟨⟨ULift.up q.num, ⟨_, hd⟩⟩, ?_⟩
    ext
    simp only [halg]
    simp
  · intro a b h
    refine ⟨1, ?_⟩
    simp only [halg] at h
    have := congrArg ULift.down h
    simp only [Int.cast_inj] at this
    simp [ULift.ext_iff, this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalBaseChange.isReduced_tensorProduct_of_isLocalization {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (M : Submonoid A) [IsLocalization M C] (hB : _root_.IsReduced B) :
    _root_.IsReduced (TensorProduct A B C) :=
  isReduced_localizationPreserves (Algebra.algebraMapSubmonoid B M) (TensorProduct A B C) hB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalBaseChange.isReduced_pullback_spec_intCastRat {R : CommRingCat.{u}} (f : Spec R ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u})
    (hRed : IsReduced (Spec R)) : IsReduced (pullback f (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  let algR : Algebra _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} R := φ.hom.toAlgebra
  let algQ : Algebra _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}.hom.toAlgebra
  have hloc : IsLocalization (nonZeroDivisors _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalBaseChange.isLocalization_intCastRat.{u}
  have hR : _root_.IsReduced R := (affine_isReduced_iff R).mp inferInstance
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalBaseChange.isReduced_tensorProduct_of_isLocalization (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (B := R) (C := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u})
    (nonZeroDivisors _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) hR
  exact isReduced_of_isOpenImmersion (pullbackSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} R _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u}).hom

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.rationalFiberReducedFiniteType : _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalFiberReducedFiniteType.{u} := by
  intro X s hX hft hqc
  refine ⟨?_, (inferInstance : LocallyOfFiniteType (pullback.snd s (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}))),
    (inferInstance : QuasiCompact (pullback.snd s (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})))⟩
  have H : ∀ i : X.affineCover.I₀,
      IsReduced (pullback (X.affineCover.f i ≫ s) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})) := by
    intro i
    have hi : IsOpenImmersion (X.affineCover.f i) := X.affineCover.map_prop i
    have hXi : IsReduced (X.affineCover.X i) :=
      @isReduced_of_isOpenImmersion _ _ (X.affineCover.f i) hi hX
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalBaseChange.isReduced_pullback_spec_intCastRat (X.affineCover.f i ≫ s) hXi
  exact @IsReduced.of_openCover _
    (Scheme.Pullback.openCoverOfLeft X.affineCover s (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})) H

end

end Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RationalFiberReducedSupplement
