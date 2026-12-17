import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.KrullAndNormalityConditions
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.SmoothPreservesNormalPrimes : Prop :=
  ∀ (V V' : Scheme.{u}) [IsNoetherian V] [IsNoetherian V'] (g : V' ⟶ V), Smooth g → ∀ (x' : V')
    (p : Ideal (V.presheaf.stalk (g.base x'))), p.IsPrime → IsIntegrallyClosed (V.presheaf.stalk (g.base x') ⧸ p) →
      (p.map (g.stalkMap x').hom).IsPrime

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DvdOfDvdAtHeightOnePrimes : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] (b x : B), b ≠ 0 →
    (∀ Q : Ideal B, Q.IsPrime → Q.height = 1 → ∃ t ∉ Q, b ∣ t * x) → b ∣ x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.KrullAndNormalityConditions
