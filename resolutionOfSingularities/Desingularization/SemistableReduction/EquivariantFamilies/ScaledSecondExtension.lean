import Desingularization.SemistableReduction.EquivariantFamilies.SecondNormalizerRatio
open IntermediateField MvPolynomial

universe u

namespace Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion

open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.PushedEmbedding

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

noncomputable def scaledSecondExtension (Y : PushedValuation X) (w : Fin X.e → Ω) : chartSubring X.C₁ →+* Ω :=
  X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * (w i / Y.u))

end Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion
