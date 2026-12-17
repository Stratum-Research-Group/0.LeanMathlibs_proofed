import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartBoundaryGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.toFun_pow_of_mem {k K : Type u} [CommRing k] [Field K] [Algebra k K] (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) :
    ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow_of_mem w hx n, pow_succ]

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.idealNorm_boundaryIdeal_eq_toFun_chartBoundaryGenerator (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (c : ZariskiChart p F₀.π F₀.X) {A : Subalgebra k K'}
    (hcA : mapToExtensionField (K' := K') c.A ≤ A) (hAX : spec A ⊆ X'.F.X) {w : LocalSeminorm k K'} (hw : w ∈ X'.F.tube (spec A)) :
    idealNorm X'.F.X X'.F.π w = w.v (chartBoundaryGenerator (K' := K') c) := by
  have hIP := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k
  have hOL := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB
  obtain ⟨h1, h2, R', hR'A, hcw⟩ := hw
  have hwX : w ∈ X'.F.tube X'.F.X := ⟨h1, h2, R', hAX hR'A, hcw⟩
  obtain ⟨-, w0, hres, -, -⟩ := (X'.tube w).1 hwX
  have hAR' : A ≤ R' := (hB.spec_iff.1 hR'A).2.1
  have hcR' : ∀ a ∈ c.A, algebraMap K K' a ∈ R' := fun a ha => hAR' (hcA (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
  have hwA : c.A ≤ w0.R := fun a ha => by rw [hres.1]; exact hcw.1 (hcR' a ha)
  have hwA1 : ∀ a ∈ c.A, w0.v a ≤ 1 := fun a ha => by rw [hres.2]; exact (hcw.2 _ (hcR' a ha)).1
  obtain ⟨R₀, hR₀A, hc₀⟩ := hPt.cen_ex hwA hwA1
  have hm0R : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ R₀ := (hB.spec_iff.1 hR₀A).2.1 (Subtype.prop _)
  obtain ⟨⟨g, hg, he⟩, -⟩ := hPt.norm (W := F₀.X) (J := F₀.π) F₀.var (c.sub hR₀A) hc₀ (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 hm0R) (c.pi R₀ hR₀A)
  rw [Set.mem_singleton_iff] at hg
  subst hg
  rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL X' hwX hres, he, hres.2]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
