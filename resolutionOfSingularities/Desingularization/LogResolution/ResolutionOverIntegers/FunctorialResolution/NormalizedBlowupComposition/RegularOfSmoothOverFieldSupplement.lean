import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverField
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverFieldSupplement
open IsLocalRing TensorProduct

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isNoetherianRing_of_faithfullyFlat (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsNoetherianRing B] : IsNoetherianRing A := by
  have : WellFoundedGT (Ideal B) := isNoetherian_iff'.mp inferInstance
  have : WellFoundedGT (Ideal A) := by
    refine StrictMono.wellFoundedGT (f := fun I : Ideal A => I.map (algebraMap A B)) ?_
    intro I J h
    refine lt_of_le_of_ne (Ideal.map_mono h.le) fun e => h.ne ?_
    replace e : I.map (algebraMap A B) = J.map (algebraMap A B) := e
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) I, e,
      Ideal.comap_map_eq_self_of_faithfullyFlat]
  exact isNoetherian_iff'.mpr this

section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_prime_fiber_comap_eq (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p] :
    ∃ q : PrimeSpectrum (p.Fiber S),
      q.asIdeal.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.ResidueField ⊗[R] S) = Q := by
  let e := PrimeSpectrum.preimageEquivFiber R S ⟨p, inferInstance⟩
  have hx : (⟨Q, inferInstance⟩ : PrimeSpectrum S) ∈
      PrimeSpectrum.comap (algebraMap R S) ⁻¹' {⟨p, inferInstance⟩} := by
    ext1
    exact (Ideal.over_def Q p).symm
  refine ⟨e ⟨_, hx⟩, ?_⟩
  have := congrArg (fun x => x.1.asIdeal) (e.left_inv ⟨_, hx⟩)
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_ringEquiv_localization_fiber_quotient (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)] [Localization.AtPrime.IsLiesOverAlgebra p Q]
    (q : Ideal (p.Fiber S)) [q.IsPrime]
    (hq : q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.ResidueField ⊗[R] S) = Q) :
    Nonempty (Localization.AtPrime q ≃+* Localization.AtPrime Q ⧸
      (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q))) := by
  subst hq
  refine ⟨(Ideal.Fiber.localizationAlgEquivQuotient p q).toRingEquiv.trans (Ideal.quotEquivOfEq ?_)⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

end

section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isNoetherianRing_atPrime_of_smooth_of_base (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)] [Localization.AtPrime.IsLiesOverAlgebra p Q]
    [IsNoetherianRing (Localization.AtPrime p)] : IsNoetherianRing (Localization.AtPrime Q) := by
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime Q) := .of_comp R _ _
  exact Algebra.EssFiniteType.isNoetherianRing (Localization.AtPrime p) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isNoetherianRing_atPrime_base_of_smooth (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)] [Localization.AtPrime.IsLiesOverAlgebra p Q]
    [IsNoetherianRing (Localization.AtPrime Q)] : IsNoetherianRing (Localization.AtPrime p) := by
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]
    infer_instance
  have : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime Q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isNoetherianRing_of_faithfullyFlat _ (Localization.AtPrime Q)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_iff_of_smooth (hRF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularIffOfFlatRegularClosedFiber.{u}) (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
    [Localization.AtPrime.IsLiesOverAlgebra p Q] [IsNoetherianRing (Localization.AtPrime p)]
    [IsNoetherianRing (Localization.AtPrime Q)] :
    IsRegularLocalRing (Localization.AtPrime p) ↔ IsRegularLocalRing (Localization.AtPrime Q) := by
  obtain ⟨q, hq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_prime_fiber_comap_eq p Q
  obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_ringEquiv_localization_fiber_quotient p Q q.asIdeal hq
  have hreg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.regularOfSmoothOverField hRF p.ResidueField (p.Fiber S) q.asIdeal
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_iff_of_flat_of_regular_closedFiber hRF p Q (IsRegularLocalRing.of_ringEquiv e)

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverFieldSupplement
