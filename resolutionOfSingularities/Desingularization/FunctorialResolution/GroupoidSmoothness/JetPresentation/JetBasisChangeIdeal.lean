import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

namespace JetPresentation

variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] (J : JetPresentation R)

def basisChangeGenerators : Set (FrameGroupoidRing k R J.rank) :=
  {z | (∃ s l, J.degree s ≠ J.degree l ∧ z = genericMatrix k R J.rank s l) ∨
    (∃ s, z = ∑ l, genericMatrix k R J.rank s l * sourceMap k R J.rank (J.unitCoeff l) - targetMap k R J.rank (J.unitCoeff s)) ∨
    (∃ i j, J.DegreesInRange i j ∧ ∃ s, z = ∑ l, genericMatrix k R J.rank s l * sourceMap k R J.rank (J.mulCoeff i j l) -
        ∑ a, ∑ b, genericMatrix k R J.rank a i * genericMatrix k R J.rank b j * targetMap k R J.rank (J.mulCoeff a b s)) ∨
    (∃ i s, z = ∑ l, genericMatrix k R J.rank s l * sourceMap k R J.rank (J.levelMap i l) -
        ∑ a, genericMatrix k R J.rank a i * targetMap k R J.rank (J.levelMap a s))}

noncomputable def basisChangeIdeal : Ideal (FrameGroupoidRing k R J.rank) := Ideal.span (J.basisChangeGenerators k)

end JetPresentation

namespace Rees

def PointsOfJetBasisChangeIdealIff : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (J : JetPresentation R) (D : Type u) [CommRing D]
    (x : FrameGroupoidRing k R J.rank →+* D),
    IsPointOf (J.basisChangeIdeal k) x ↔ ∃ ε : J.BasisChange D, ε.source = pointSource x ∧ ε.target = pointTarget x ∧ ε.matrix = pointMatrix x

def JetBasisChangeIdealDefinesGroupoid : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (J : JetPresentation R),
    IsSubgroupoidAway k R J.rank 1 (J.basisChangeIdeal k) ∧ ContainsWeightedTorus k R J.rank (fun i => (J.degree i).1 + (J.degree i).2) (J.basisChangeIdeal k)

end Rees

end Desingularization.FunctorialResolution.GroupoidSmoothness
