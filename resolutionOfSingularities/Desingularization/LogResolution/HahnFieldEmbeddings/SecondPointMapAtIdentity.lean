import Desingularization.LogResolution.HahnFieldEmbeddings.SecondScaleRatio
open IntermediateField MvPolynomial
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def secondPointMapAtIdentity (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : centerSubring X.C₁ →+* Ω :=
  X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * (w i / Y.u))

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
