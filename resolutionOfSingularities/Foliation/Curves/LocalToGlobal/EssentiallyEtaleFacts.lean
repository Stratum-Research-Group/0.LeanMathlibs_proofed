import Foliation.Curves.LocalToGlobal.HenselInertiaFacts
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleLocalFacts
import Foliation.Algebra.EssentiallyEtaleBasic

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem essentiallyEtale_formallyEtale (h : Algebra.EssentiallyEtale A B) : Algebra.FormallyEtale A B := by
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := h
  have : Algebra.FormallyEtale E (Localization.AtPrime q) :=
    Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallyEtale A (Localization.AtPrime q) := Algebra.FormallyEtale.comp A E _
  exact Algebra.FormallyEtale.of_equiv e

theorem essentiallyEtale_formallyUnramified (h : Algebra.EssentiallyEtale A B) : Algebra.FormallyUnramified A B := by
  have := essentiallyEtale_formallyEtale h
  infer_instance

theorem essentiallyEtale_essFiniteType (h : Algebra.EssentiallyEtale A B) : Algebra.EssFiniteType A B := by
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := h
  have : Algebra.EssFiniteType E (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime q) q.primeCompl
  have : Algebra.EssFiniteType A (Localization.AtPrime q) := Algebra.EssFiniteType.comp A E _
  exact (Algebra.EssFiniteType.iff_of_algEquiv e).1 this

theorem flatUnramifiedOfEssEtaleLocal : FlatUnramifiedOfEssEtaleLocal.{u} := by
  intro S R _ _ _ _ _ _ h
  have := essentiallyEtale_formallyUnramified h
  have := essentiallyEtale_essFiniteType h
  refine ⟨Algebra.flat_of_essentiallyEtale h, Algebra.FormallyUnramified.map_maximalIdeal, ?_⟩
  infer_instance

theorem essEtaleOverReducedIsReduced : EssEtaleOverReducedIsReduced.{u} := by
  intro A B _ _ _ h p hp
  have := essentiallyEtale_formallyUnramified h
  have := essentiallyEtale_essFiniteType h
  have hflat : Module.Flat A B := Algebra.flat_of_essentiallyEtale h
  rw [Ideal.isRadical_iff_quotient_reduced]
  set C := B ⧸ p.map (algebraMap A B)

  have hCflat : Module.Flat (A ⧸ p) C :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B p).toLinearEquiv
  let K := FractionRing (A ⧸ p)
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight (R := A ⧸ p) (A := K) (B := C)) := by
    have e : ⇑(Algebra.TensorProduct.includeRight (R := A ⧸ p) (A := K) (B := C)) =
        (LinearMap.rTensor C (Algebra.linearMap (A ⧸ p) K)) ∘
          (TensorProduct.lid (A ⧸ p) C).symm := by
      ext c
      simp [Algebra.TensorProduct.includeRight_apply]
    rw [e]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (A ⧸ p) K)).comp (TensorProduct.lid (A ⧸ p) C).symm.injective
  have : IsReduced (K ⊗[A ⧸ p] C) := Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective _ hinj

end Foliation.Curves.LocalToGlobal
