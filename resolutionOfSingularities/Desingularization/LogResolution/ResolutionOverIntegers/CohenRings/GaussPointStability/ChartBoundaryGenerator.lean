import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TrivialLocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentValues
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

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.chartBoundaryGenerator_eq_prod_coordinate_pow (c : ZariskiChart p F₀.π F₀.X) : chartBoundaryGenerator (K' := K') c = ∏ i, algebraMap K K' (coordinate c i) ^ c.C.α i := by
  simp [chartBoundaryGenerator, chartElement, coordinate, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.chartBoundaryGenerator_mem_of_le (c : ZariskiChart p F₀.π F₀.X) {A : Subalgebra k K'} (hcA : mapToExtensionField (K' := K') c.A ≤ A) :
    chartBoundaryGenerator (K' := K') c ∈ A := hcA (Subalgebra.mem_map.2 ⟨_, (Subtype.prop _), rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.chartBoundaryGenerator_ne_zero (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) : chartBoundaryGenerator (K' := K') c ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap K K').injective).2 (prod_coordinate_pow_exponent_ne_zero hB c)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.chartBoundaryGenerator_mem_boundaryIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (c : ZariskiChart p F₀.π F₀.X)
    {A : Subalgebra k K'} (hcA : mapToExtensionField (K' := K') c.A ≤ A) (hAX : spec A ⊆ X'.F.X) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec A) : chartBoundaryGenerator (K' := K') c ∈ X'.F.π R' := by
  have hR'X := hAX hR'
  have hAR' : A ≤ R' := (hB.spec_iff.1 hR').2.1
  have hcR' : ∀ a ∈ c.A, algebraMap K K' a ∈ R' := fun a ha =>
    hAR' (hcA (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
  obtain ⟨⟨w, hwt, -, hcw⟩, -⟩ := hM.surj (hM.self X'.F).1 hR'X
  obtain ⟨-, w0, hres, -, -⟩ := (X'.tube w).1 hwt
  have hwA : c.A ≤ w0.R := fun a ha => by rw [hres.1]; exact hcw.1 (hcR' a ha)
  have hwA1 : ∀ a ∈ c.A, w0.v a ≤ 1 := fun a ha => by rw [hres.2]; exact (hcw.2 _ (hcR' a ha)).1
  obtain ⟨R₁, hR₁A, hc₁⟩ := hPt.cen_ex hwA hwA1
  have hloc := hB.spec_iff.1 hR₁A
  have hunitA : ∀ b ∈ c.A, IsUnitIn R₁ b → IsUnitIn R' (algebraMap K K' b) := fun b hb hu => by
    by_contra hn
    have h1 : w.v (algebraMap K K' b) < 1 := (hcw.2 _ (hcR' b hb)).2.2 hn
    rw [← hres.2] at h1
    exact (hc₁.2 b (hloc.2.1 hb)).2.1 h1 hu
  have hle : ∀ x ∈ R₁, algebraMap K K' x ∈ R' := fun x hx => by
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2.2 x hx
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hcR' a ha) (hunitA b hb hbu).2.2
  have hdom : Dominates (comapBase (K := K) R') R₁ := by
    refine ⟨fun x hx => hle x hx, fun x ⟨hx, hnu⟩ => ⟨hle x hx, fun hu => ?_⟩⟩
    obtain ⟨-, hx0, hxi⟩ := hu
    have hU : IsUnitIn R' (algebraMap K K' x) :=
      ⟨hle x hx, (map_ne_zero_iff _ (algebraMap K K').injective).2 hx0, by rw [← map_inv₀]; exact hxi⟩
    have h1 : w0.v x < 1 := (hc₁.2 x hx).2.2 hnu
    rw [hres.2] at h1
    exact (hcw.2 _ (hle x hx)).2.1 h1 hU
  rw [X'.piEq R' hR'X]
  refine Submodule.subset_span ⟨((∏ i, c.xA i ^ c.C.α i : c.A) : K),
    ⟨R₁, c.sub hR₁A, hdom, ?_⟩, rfl⟩
  rw [c.pi R₁ hR₁A]
  exact Submodule.subset_span rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.isUnitIn_var_of_isUnitIn_chartBoundaryGenerator (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (c : ZariskiChart p F₀.π F₀.X)
    {A : Subalgebra k K'} (hcA : mapToExtensionField (K' := K') c.A ≤ A) (hAX : spec A ⊆ X'.F.X) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec A) (hu : IsUnitIn R' (chartBoundaryGenerator (K' := K') c)) (j : Fin l) : IsUnitIn R' (X'.v j) := by
  have hR'X := hAX hR'
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR').1
  have h1 : (1 : K') ∈ X'.F.π R' := by
    have hp := chartBoundaryGenerator_mem_boundaryIdeal hB hPt hM c hcA hAX hR'
    rw [X'.piEq R' hR'X] at hp ⊢
    have := Submodule.smul_mem _ (⟨(chartBoundaryGenerator (K' := K') c)⁻¹, hu.2.2⟩ : R') hp
    have e : (⟨(chartBoundaryGenerator (K' := K') c)⁻¹, hu.2.2⟩ : R') • chartBoundaryGenerator (K' := K') c = 1 := by
      rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hu.2.1
    rwa [e] at this
  have hwt : trivialLocalSeminorm hB R' hloc ∈ X'.F.tube X'.F.X := ⟨hR'X, h1, R', hR'X, trivialLocalSeminorm_isCentredAt hB R' hloc⟩
  obtain ⟨-, w0, -, hw0, hcond⟩ := (X'.tube _).1 hwt
  have hinpos := hM.pos (hM.self F₀).1 (UntiltPointLift.isOpenSubspace_self F₀) F₀.idl (UntiltPointLift.isCosupportedIn_pullback_boundaryIdeal F₀) hw0
  exact isUnitIn_of_trivialLocalSeminorm_pos hB R' hloc (X'.vpos _ _ hinpos hcond j)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
