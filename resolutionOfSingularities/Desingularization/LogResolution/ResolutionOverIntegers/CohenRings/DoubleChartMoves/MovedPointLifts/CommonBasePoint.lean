import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.ComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.BasePoint end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.BasePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

universe u

namespace BasePoint
end BasePoint

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.BasePoint in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsCommonBasePoint (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsCommonBasePoint k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red mt t F₀ l X' V _hloc R₁ R₂ R D₁ D₂ h1 h2 hR
  have hRl : IsLocalSubalgebra R := (NormalAffineChart.mem_spec_iff.1 h1).1
  have hS : IsLocalSubalgebra (comapBase (K := K) R) := isLocalSubalgebra_comapBase hRl
  have cle : ∀ {R₀ : Subalgebra k K'} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R₀), R ∈ spec D.c.A →
      D.cB.A ≤ comapBase (K := K) R := by
    intro R₀ D h x hx
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨x, hx⟩)
    obtain ⟨a', h1, -⟩ := D.hΦ _ s hs
    show algebraMap K K' x ∈ R
    exact h1 ▸ NormalAffineChart.le_of_mem_spec h a'.2
  obtain ⟨RB₁, ⟨hRB₁, hd₁⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hS (cle D₁ h1)
  obtain ⟨RB₂, ⟨hRB₂, hd₂⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hS (cle D₂ h2)
  obtain ⟨O, hO, hdO⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isValuationSubalgebra_dominates hS
  have heq : RB₁ = RB₂ := F₀.var.2 RB₁ (D₁.cB.sub hRB₁) RB₂ (D₂.cB.sub hRB₂) O hO
    (dominates_trans hdO hd₁) (dominates_trans hdO hd₂)
  subst heq
  refine ⟨RB₁, hRB₁, hRB₂, ?_, fun x hx => hd₁.1 hx, fun x hx hu => ?_⟩
  · intro h1π
    rw [D₁.cB.pi RB₁ hRB₁, mem_spanIn_singleton_iff] at h1π
    obtain ⟨c, hc, hc1⟩ := h1π
    apply hR
    rw [D₁.c.pi R h1, mem_spanIn_singleton_iff]
    have hA : D₁.c.A ≤ R := NormalAffineChart.le_of_mem_spec h1
    obtain ⟨a', h1', h2'⟩ := D₁.hΦ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent D₁.cB).symm
    have h3 := (D₁.c.fch.modπ 1).2 a' ⟨D₁.B.L.wπ, by rw [h2', D₁.B.L.hπ, pow_one]; rfl⟩
    rw [pow_one] at h3
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h3
    refine ⟨algebraMap K K' c * (r : K'), mul_mem (hd₁.1 hc) (hA r.2), ?_⟩
    have e1 := congrArg (algebraMap K K') hc1
    rw [map_one, map_mul, ← h1', ← hr, Subalgebra.coe_mul] at e1
    rw [e1]; ring
  · by_contra hn
    exact (hd₁.2 ⟨hx, hn⟩).2 (isUnitIn_comapBase_iff.2 hu)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
