import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Desingularization.Blowup
namespace Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

abbrev uliftRat : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℚ)

noncomputable abbrev intCastRat : uliftInt.{u} ⟶ uliftRat.{u} := CommRingCat.ofHom (RingHom.ulift (Int.castRingHom ℚ))

instance instFlatSpecMapIntCastRat : Flat (Spec.map intCastRat.{u}) := by
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.Flat.ulift_iff]
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact (RingHom.flat_algebraMap_iff (R := ℤ) (S := ℚ)).mpr this

instance instEpiIntCastRat : Epi intCastRat.{u} := by
  refine ⟨fun {T} a b _ => ?_⟩
  have hq : a.hom.comp (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).symm.toRingHom =
      b.hom.comp (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).symm.toRingHom := RingHom.ext_rat _ _
  ext ⟨x⟩
  exact congrArg (fun φ : ℚ →+* T => φ x) hq

instance instMonoSpecMapIntCastRat : Mono (Spec.map intCastRat.{u}) :=
  (inferInstance : Mono (Scheme.Spec.map intCastRat.op))

instance instQuasiCompactSpecMapIntCastRat : QuasiCompact (Spec.map intCastRat.{u}) := inferInstance

noncomputable abbrev genericFiber {X : Scheme.{u}} (s : X ⟶ Spec uliftInt.{u}) : Scheme.{u} :=
  pullback s (Spec.map intCastRat.{u})

noncomputable abbrev genericFiberToScheme {X : Scheme.{u}} (s : X ⟶ Spec uliftInt.{u}) : genericFiber s ⟶ X :=
  pullback.fst s (Spec.map intCastRat.{u})

end Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange
