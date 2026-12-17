import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.DerivationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

namespace DerivationExtension

theorem isRegularLocalRing_localCompletion (A : Type u) [CommRing A] [IsRegularLocalRing A] : IsRegularLocalRing (CohenStructureAndGRings.LocalCompletion A) := by
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion A) := (CohenStructureAndGRings.completionIsNoetherianComplete A).1
  have hF : IsRegularLocalRing (CohenStructureAndGRings.LocalCompletion A ⧸ (maximalIdeal A).map (algebraMap A (CohenStructureAndGRings.LocalCompletion A))) := by
    rw [← AdicCompletion.maximalIdeal_eq_map]
    exact (inferInstance : IsRegularLocalRing (ResidueField (CohenStructureAndGRings.LocalCompletion A)))
  exact (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularIffOfFlatRegularClosedFiber A (CohenStructureAndGRings.LocalCompletion A) hF).1 inferInstance

end DerivationExtension

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.DerivationExtension in
theorem formalFiberRegularOfCharZeroPolynomialDVR_of_jacobian (hF : RegularFiberOfRegularLocalizationQuotients.{u}) (hJ : JacobianCriterionAtCharZeroPrime.{u}) : FormalFiberRegularOfCharZeroPolynomialDVR.{u} := by
  intro p _ O _ _ _ _ _ n P _ J _ hJ0
  have : IsRegularLocalRing (Localization.AtPrime P) := IsRegularRing.isRegularLocalRing_localization P
  have : IsRegularLocalRing (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) := isRegularLocalRing_localCompletion _
  apply hF
  intro Q' _ hQ'
  have : IsRegularLocalRing (Localization.AtPrime Q') := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationAtPrimeIsRegular _ Q'
  set J₀ : Ideal (MvPolynomial (Fin n) O) := J.comap (algebraMap _ (Localization.AtPrime P)) with hJ₀
  have hJ0' : CharZero J₀.ResidueField :=
    RingHom.charZero (Ideal.ResidueField.map J₀ J (algebraMap _ (Localization.AtPrime P)) rfl)
  obtain ⟨h, y, i, hy, hspan, hdet⟩ := hJ p O n J₀ hJ0'
  let ι : MvPolynomial (Fin n) O →+* CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P) :=
    (algebraMap (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).comp (algebraMap _ _)
  have hι : Q'.comap ι = J₀ := by
    rw [hJ₀, ← hQ', Ideal.comap_comap]
  have hDA : ∀ k : Fin h, ∃ d : IntDerivation (Localization.AtPrime P), ∀ r,
      d.1 (algebraMap _ (Localization.AtPrime P) r) =
        algebraMap _ (Localization.AtPrime P) (MvPolynomial.pderiv (i k) r) := fun k => by
    obtain ⟨d, hd⟩ := exists_intDerivation_localization_extends P.primeCompl (Localization.AtPrime P) (derOfDerivation (MvPolynomial.pderiv (i k)))
    exact ⟨d, fun r => hd r⟩
  choose dA hdA using hDA
  choose dC hdC using fun k => exists_intDerivation_localCompletion_extends (dA k)
  have hdι : ∀ k r, (dC k).1 (ι r) = ι (MvPolynomial.pderiv (i k) r) := by
    intro k r
    simp only [ι, RingHom.comp_apply]
    rw [hdC, hdA]
  have hFQ : ∀ j, ι (y j) ∈ Q' := fun j => by
    have : y j ∈ Q'.comap ι := by rw [hι]; exact hy j
    exact this
  have hjac : jacobianDet dC (fun j => ι (y j)) = ι (Matrix.of fun k j => MvPolynomial.pderiv (i k) (y j)).det := by
    unfold jacobianDet
    rw [← Matrix.det_transpose (Matrix.of fun k j => MvPolynomial.pderiv (i k) (y j)), RingHom.map_det]
    congr 1
    ext a b
    simp [hdι]
  have hj : jacobianDet dC (fun j => ι (y j)) ∉ Q' := by
    rw [hjac]
    intro hm
    apply hdet
    have : (Matrix.of fun k j => MvPolynomial.pderiv (i k) (y j)).det ∈ Q'.comap ι := hm
    rwa [hι] at this
  let f : Fin h → maximalIdeal (Localization.AtPrime Q') := fun j =>
    ⟨algebraMap _ _ (ι (y j)), (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q' _).2 (hFQ j)⟩
  have hl := JacobianCriterion.linearIndependent_toCotangent_of_jacobianDet_not_mem Q' (fun j => ι (y j)) dC hFQ hj f (fun j => rfl)
  have hreg := JacobianCriterion.isRegularLocalRing_quotient_span_of_linearIndependent f hl
  let ρ : MvPolynomial (Fin n) O →+* Localization.AtPrime Q' := (algebraMap _ (Localization.AtPrime Q')).comp ι
  have hI : J.map ((algebraMap (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (Localization.AtPrime Q')).comp
      (algebraMap (Localization.AtPrime P) _)) = Ideal.span (Set.range fun j => (f j : Localization.AtPrime Q')) := by
    have hJm : J = J₀.map (algebraMap _ (Localization.AtPrime P)) :=
      (IsLocalization.map_under P.primeCompl _ J).symm
    rw [hJm, Ideal.map_map]
    change J₀.map ρ = _
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      have hg' : algebraMap _ (Localization.AtPrime J₀) g ∈
          (Ideal.span (Set.range y)).map (algebraMap _ (Localization.AtPrime J₀)) := by
        rw [hspan]; exact Ideal.mem_map_of_mem _ hg
      obtain ⟨t, ht, htg⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff J₀.primeCompl _ _ _).1 hg'
      have htQ : ι t ∈ Q'.primeCompl := show ι t ∉ Q' from fun hm => ht (show t ∈ J₀ by
        rw [← hι]; exact hm)
      have hu : IsUnit (ρ t) :=
        IsLocalization.map_units (Localization.AtPrime Q') (⟨ι t, htQ⟩ : Q'.primeCompl)
      have h2 : ρ (t * g) ∈ Ideal.span (Set.range fun j => (f j : Localization.AtPrime Q')) := by
        have := Ideal.mem_map_of_mem ρ htg
        rw [Ideal.map_span, ← Set.range_comp] at this
        exact this
      rw [map_mul] at h2
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h2
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_map_of_mem ρ (hy j)
  rw [hI]
  exact hreg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
