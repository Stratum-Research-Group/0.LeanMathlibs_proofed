import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SliceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.NakayamaArguments
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.le_of_sup_span_eq_of_nonZeroDivisor {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I1 I2 : Ideal R) (f : R) (hf : f ∈ IsLocalRing.maximalIdeal R)
    (hnzd : ∀ r, f * r ∈ I1 ⊔ I2 → r ∈ I1 ⊔ I2)
    (h : I1 ⊔ Ideal.span {f} = I2 ⊔ Ideal.span {f}) : I2 ≤ I1 := by
  have hJ : Ideal.span {f} ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_le, Set.singleton_subset_iff]
    exact hf
  have key : I1 ⊔ I2 ≤ I1 ⊔ Ideal.span {f} • (I1 ⊔ I2) := by
    refine sup_le le_sup_left (fun x hx => ?_)
    have hx' : x ∈ I1 ⊔ Ideal.span {f} := by
      rw [h]; exact Ideal.mem_sup_left hx
    obtain ⟨i, hi, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hr : r ∈ I1 ⊔ I2 := by
      apply hnzd
      have e : f * r = (i + r * f) - i := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right hx) (Ideal.mem_sup_left hi)
    refine Submodule.mem_sup.2
      ⟨i, hi, f • r, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self f) hr, ?_⟩
    rw [smul_eq_mul]; ring
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) hJ key
  exact le_trans le_sup_right hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.eq_of_sup_span_eq_of_nonZeroDivisor {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I1 I2 : Ideal R) (f : R) (hf : f ∈ IsLocalRing.maximalIdeal R)
    (hnzd : ∀ r, f * r ∈ I1 ⊔ I2 → r ∈ I1 ⊔ I2)
    (h : I1 ⊔ Ideal.span {f} = I2 ⊔ Ideal.span {f}) : I1 = I2 :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.le_of_sup_span_eq_of_nonZeroDivisor I2 I1 f hf (by rwa [sup_comm]) h.symm)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.le_of_sup_span_eq_of_nonZeroDivisor I1 I2 f hf hnzd h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.idealEqualityLiftsFromSlices_of_stalkIdeals (hSE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.FiberComapDeterminedByStalkIdeals.{u}) (hSS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealsAgreeModuloSliceEquation.{u}) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ExistsFiniteSetOfNonZeroDivisors.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.IdealEqualityLiftsFromSlices.{u} := by
  intro V Y Xv Xy P Py a ma hP hpa J1 J2
  obtain ⟨W, hWf, hW⟩ := hA V Y Xv Xy P Py a ma hP hpa J1 J2
  have hPy : IsProper Py := MorphismProperty.of_isPullback (P := @IsProper) hpa hP
  have : IsLocallyNoetherian Xy := by
    have := Y.lft
    have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
    have : IsLocallyNoetherian (Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (Py ≫ Y.s)
  refine ⟨W, hWf, fun f Y' ι y' hfW hsurj hker hE => ?_⟩
  apply hSE Xy Y.X Py inferInstance J1 J2 (ι y')
  intro x hx
  obtain ⟨hm, hs⟩ := hSS Xy Y.X Y' Py ι y' f J1 J2 hsurj hker hE x hx
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.eq_of_sup_span_eq_of_nonZeroDivisor _ _ _ hm (hW f hfW x) hs

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.NakayamaArguments
