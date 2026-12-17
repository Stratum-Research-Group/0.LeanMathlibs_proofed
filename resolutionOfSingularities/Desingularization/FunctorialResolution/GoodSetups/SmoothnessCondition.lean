import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
namespace Desingularization.FunctorialResolution.GoodSetups.SmoothnessCondition
universe u

section

def _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterIdealSmoothBaseChange : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k B] [IsReduced B] (f : A →ₐ[k] B),
    (f : A →+* B).Smooth → ∀ {r : ℕ} (𝔞 IS I : Ideal A) (ID : Fin r → Ideal A) (m : ℕ),
    (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I ID m).map f = _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal (𝔞.map f) (IS.map f) (I.map f) (fun D => (ID D).map f) m

end

end Desingularization.FunctorialResolution.GoodSetups.SmoothnessCondition
