import Desingularization.FunctorialResolution.PluckerQuotient.OrbitSeparatingFamily.RepresentationEvaluation
import Desingularization.FunctorialResolution.GroupoidQuotient.FlatOrbitMap
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidQuotient

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.PluckerQuotient

theorem quotient_exists_of_exists_orbit_separating_family : Desingularization.FunctorialResolution.OrbitSeparation.ExistsOrbitSeparatingFamily.{u} → Desingularization.FunctorialResolution.GroupoidQuotient.GroupQuotientExists.{u} := by
  intro h k R _ _ _ _ _ _ _ r e e' I f₀ hf₀ hsrc htgt hsub htor hact
  obtain ⟨a, n, dl, N, ρW, Kmat, ha, hfa, hdiag, hleft, hspan, hequiv, htw⟩ :=
    h k R r e e' I f₀ hf₀ hsrc htgt hsub htor hact
  let d : OrbitSeparatingFamily k R r e' I f₀ :=
    ⟨a, n, dl, N, ρW, Kmat, ha, hfa, hdiag, hleft, hspan, hequiv, htw⟩
  obtain ⟨f, hf, hdf, hflat⟩ := flat_orbit_map_over_dense_open k R r d.pluckerDim d.pluckerDetExponent
    d.pluckerPolynomial d.pluckerRepresentation d.pluckerUnitElement d.pluckerUnitElement_ne_zero
    d.isRepresentation_pluckerRepresentation (fun D _ _ σ g g₀ _ => d.coordinateEval_mul_inv σ g g₀)
  have hq : (quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent).Flat :=
    hflat (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) (coordinateMap_X f _ _)
  have hf₀f : f₀ ∣ f := (d.dvd_baseUnitElement.trans (dvd_mul_right _ _)).trans hdf
  refine ⟨f, d.pluckerDim, d.pluckerDetExponent, 0, d.pluckerRepresentation,
    baseIdeal f d.pluckerPolynomial d.pluckerDetExponent,
    saturatedIdeal f d.pluckerPolynomial d.pluckerDetExponent, d.pluckerPolynomial,
    coordinateMap f d.pluckerPolynomial d.pluckerDetExponent, ?_⟩
  refine ⟨hf, hf₀f, d.isRepresentation_pluckerRepresentation, coordinateMap_X f _ _,
    fun h' hh => d.smooth_imageChart hsrc hf hdf hq h' hh,
    fun D _ _ b g₀ u v hb => d.mem_image_representationEval_mulVec hdf hq b g₀ u v hb,
    fun D _ _ σ g l hσ => coordinatePoint_mem_image f _ _ hq σ g l hσ,
    ⟨fun x hx => (RingHom.mem_ker).1 hx, fun h' hh => d.smooth_chartMap hsrc hdf hq h' hh⟩,
    fun P h1 h2 => surjectivity_on_primes f _ _ P h1 h2, ?_⟩
  exact ⟨fun D _ _ σ σ' g g' l l' hσ hσ' hl =>
      d.exists_arrow_of_coordinateEval_proportional hdf σ σ' g g' l l' hσ hσ' hl,
    fun D _ _ σ σ' g g' x hσ hσ' hx hs ht hm =>
      d.coordinateEval_proportional_of_arrow hdf σ σ' g g' x hσ hσ' hx hs ht hm,
    fun D _ _ σ g g₀ _ => d.coordinateEval_mul_inv σ g g₀,
    fun D _ _ σ g g' u hσ hg => d.coordinateEval_weightTorus hdf σ g g' u hσ hg⟩

end Desingularization.FunctorialResolution.GroupoidQuotient
