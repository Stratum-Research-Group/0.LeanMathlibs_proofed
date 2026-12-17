import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.IntegralChartsAndProductExtensions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def coeffMapEval {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K)
    {N : ℕ} (β : Fin N → K) (Rb : Subalgebra kb Kb) : MvPolynomial (Fin N) Rb →+* K :=
  (MvPolynomial.eval β).comp (MvPolynomial.map ((ib : Kb →+* K).comp Rb.val.toRingHom))

def ExistsRingHomExtensionToProductChart (O : Type u) [CommRing O] : Prop :=
  ∀ (kb Kb K : Type u) [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K) {N : ℕ}
    (β : Fin N → K) (Rb : Subalgebra kb Kb) (h : K) (Ph : MvPolynomial (Fin N) Rb) (τO : Rb →+* O) (b₀ : Fin N → O),
    AlgebraicIndependent ib.fieldRange β → coeffMapEval ib β Rb Ph = h → h ≠ 0 →
    IsUnit (MvPolynomial.eval₂ τO b₀ Ph) →
    (∀ F, coeffMapEval ib β Rb F ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h) ∧
    (∀ a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h, ∃ F m, a * h ^ m = coeffMapEval ib β Rb F) ∧
    ∃ φ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h →+* O, ∀ F (hF : coeffMapEval ib β Rb F ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h),
      φ ⟨coeffMapEval ib β Rb F, hF⟩ = MvPolynomial.eval₂ τO b₀ F

def MemLocalizationAtKerOfProductChart (O : Type u) [CommRing O] [IsDomain O] : Prop :=
  ∀ (kb Kb K : Type u) [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K) {N : ℕ}
    (β : Fin N → K) (Rb : Subalgebra kb Kb) (h : K) (Ph : MvPolynomial (Fin N) Rb) (τO : Rb →+* O) (b₀ : Fin N → O)
    (φ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h →+* O),
    AlgebraicIndependent ib.fieldRange β → coeffMapEval ib β Rb Ph = h → h ≠ 0 →
    IsUnit (MvPolynomial.eval₂ τO b₀ Ph) →
    (∀ x : Kb, ∃ c ∈ Rb, ∃ d ∈ Rb, d ≠ 0 ∧ x = c / d) →
    (∀ a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h, ∃ F m, a * h ^ m = coeffMapEval ib β Rb F) →
    (∀ F (hF : coeffMapEval ib β Rb F ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h),
      φ ⟨coeffMapEval ib β Rb F, hF⟩ = MvPolynomial.eval₂ τO b₀ F) →
    ∀ x : Kb, ib x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h) (RingHom.ker φ) →
      x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Rb (RingHom.ker τO)

def ExistsRingHomOfIntegralTiltPoint (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (kb Kb : Type u) [Field kb] [Field Kb] [Algebra kb Kb] (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb) (Rb : Subalgebra kb Kb),
    (∀ x : Rb, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp τP x c) →
    ∃ τO : Rb →+* O, ∀ x : Rb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp τP x (τO x)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
