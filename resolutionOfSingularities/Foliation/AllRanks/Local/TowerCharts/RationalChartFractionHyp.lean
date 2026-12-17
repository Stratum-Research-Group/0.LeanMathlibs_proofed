import Foliation.AllRanks.Local.TowerCharts.CoordinateAutomorphismCondition
import Foliation.Curves.LocalToGlobal.HenselChartStatements

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

open Classical in

noncomputable def rationalChartCoordSet (C : RationalChart D) : Finset E :=
  Finset.univ.image (fun j => C.transcendenceBasis j) ∪ Finset.univ.image (fun v => ((C.vars v : C.R) : E))

def EqFractionsIntegralOverCoords (C : RationalChart D) : Prop :=
  (C.S : Set E) = {z | ∃ a ∈ Curves.LocalToGlobal.integralOverCoordLocalization C.S C.chartGaloisExtension (rationalChartCoordSet C), ∃ b ∈ Curves.LocalToGlobal.integralOverCoordLocalization C.S C.chartGaloisExtension (rationalChartCoordSet C), b ≠ 0 ∧
    ¬ Statement.CompleteModels.IsNonunitIn (C.S : Set E) b ∧ z = a / b}

end

def EqFractionsIntegralOverCoordsOfConcl2 : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), D.IsValidWithoutGoodOrDensity n ρ → C.IsOfRationalType →
    IntegralPartEtaleRegular D C → EqFractionsIntegralOverCoords C

end Foliation.AllRanks.Local.TowerCharts
