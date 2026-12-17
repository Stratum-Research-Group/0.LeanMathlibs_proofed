import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
theorem PreservationProperties.hasCoeffsIn_of_mem_adjoin {k : Type u} [Field k] (hK : PreservationProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type}
    {B : Subalgebra k K} {S : Set K} (hk : ∀ c : k, algebraMap k K c ∈ S) (τ : PowerSeriesHom k K σ)
    (h : ∀ f ∈ S, HasCoeffsIn B (τ f)) : ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn B (τ f) :=
  hK.kadjoin τ (fun c => h _ (hk c)) h

theorem isIntegral_algebraMap {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (c : k) :
    IsIntegral A (algebraMap k K c) := _root_.isIntegral_algebraMap (x := (⟨_, A.algebraMap_mem c⟩ : A))
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
