import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers

def normalizationChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π] (U : S.affineOpens) :
    Spec (CommRingCat.of (letI := (π.app U).hom.toAlgebra;
        integralClosure Γ(S, U) Γ(W, π ⁻¹ᵁ (U : S.Opens)))) ⟶ π.normalization :=
  π.normalizationOpenCover.f U

instance instIsOpenImmersionNormChart {S W : Scheme.{u}} (π : W ⟶ S) [QuasiCompact π]
    [QuasiSeparated π] (U : S.affineOpens) :
    IsOpenImmersion (normalizationChart π U) := π.normalizationOpenCover.map_prop U

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers
