import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LaurentMonomialLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions 
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.isValuationSubalgebra_comapBase {W' : Subalgebra k K'} (h : ∀ x : K', x ∈ W' ∨ x⁻¹ ∈ W') :
    IsValuationSubalgebra (comapBase (K := K) W') := by
  intro x
  rcases h (algebraMap K K' x) with h1 | h1
  · exact Or.inl h1
  · right
    show algebraMap K K' x⁻¹ ∈ W'
    rw [map_inv₀]
    exact h1

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.isUnitIn_mono {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R S : Subalgebra k K} (h : R ≤ S)
    {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.exists_radiusTorsorChart_point_over_mem_spec (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    {K K₂ : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)}
    {V : PointSpace Λ K} {T : K₂} {r₀ : ℕ} {mm : IdealSheaf Λ K₂}
    (hDom : StablePrincipalization.IsSncDomain F (fun _ => True) V) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hr : 0 < r₀)
    (hRad : StablePrincipalization.IsRadiusTorsorVariable F F₂ T r₀) {z : Subalgebra Λ K} (hz : z ∈ V)
    {R' : Subalgebra Λ K₂} (hR' : R' ∈ normalizedBlowup (StablePrincipalization.radiusTorsor F V r₀ T) mm) {W' : Subalgebra Λ K₂}
    (hW'v : ∀ x : K₂, x ∈ W' ∨ x⁻¹ ∈ W') (hW'R' : Dominates W' R')
    (hW'z : Dominates (W'.comap (IsScalarTower.toAlgHom Λ K K₂)) z) :
    ∃ (R₀ : Subalgebra Λ K₂) (A : Subalgebra Λ K) (m₁ m₂ : K), Dominates R' R₀ ∧
      IsRadiusTorsorChartData F.G V (frameBoundaryIdeal F) unitIdeal A m₁ m₂ ∧ R₀ ∈ spec (radiusTorsorChart A m₁ m₂ r₀ T) ∧ comapBase (K := K) R₀ = z ∧
      z ∈ spec A := by
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, -, hVinv, -⟩ := hDom
  obtain ⟨hTt, hTK, -⟩ := hRad
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR'
  obtain ⟨A, m₁, m₂, hD, hR₀s⟩ := hR₀
  have hH := TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  have hRA := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hH hTt hTK hD hR₀s
  have hWvar := (hm.var (hm.isModel_blowup (hm.self F).1 hJ)).1
  have hVvar : IsNormalVariety V := hv.openVar K V _ hWvar hVo hVne
  have hd1 : Dominates (comapBase (K := K) W') (comapBase (K := K) R₀) :=
    TorsorChart.dominates_comapBase ⟨hdom.1.trans hW'R'.1, fun _ hx => hW'R'.2 (hdom.2 hx)⟩
  have hloc : IsLocalSubalgebra (comapBase (K := K) W') := (hb.val (isValuationSubalgebra_comapBase hW'v)).1
  have heq := hv.dom_eq hVvar (hD.2.2.1 hRA) hz hloc hd1 hW'z
  exact ⟨R₀, A, m₁, m₂, hdom, hD, hR₀s, heq, heq ▸ hRA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.exists_isUnitIn_pow_mul_eq_boundaryMonomial {K K₂ : Type u} [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {V : PointSpace Λ K} {T : K₂} {r₀ : ℕ} {p : ℕ}
    {z A : Subalgebra Λ K} {R₀ R' : Subalgebra Λ K₂} {m₁ m₂ : K}
    (hdom : Dominates R' R₀) (hD : IsRadiusTorsorChartData F.G V (frameBoundaryIdeal F) unitIdeal A m₁ m₂) (hR₀ : R₀ ∈ spec (radiusTorsorChart A m₁ m₂ r₀ T))
    (heq : comapBase (K := K) R₀ = z) (hzA : z ∈ spec A) (cV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F) V) (hz : z ∈ spec cV.A) (hT : T ≠ 0)
    (hxa : LaurentMonomials.boundaryMonomial (K₂ := K₂) cV ≠ 0) :
    ∃ w₁, IsUnitIn R' w₁ ∧ T ^ r₀ * w₁ = LaurentMonomials.boundaryMonomial (K₂ := K₂) cV := by
  set xaK : K := ((∏ i, cV.xA i ^ cV.C.α i : cV.A) : K) with hxaK
  have hxal : LaurentMonomials.boundaryMonomial (K₂ := K₂) cV = algebraMap K K₂ xaK := rfl
  have hxaK0 : xaK ≠ 0 := fun h => hxa (by rw [hxal, h, map_zero])
  have hzR0 : ∀ y ∈ z, algebraMap K K₂ y ∈ R₀ := fun y hy => by rw [← heq] at hy; exact hy
  have hsp := hD.2.2.2.2.2.2.2 z hzA
  have hpi := cV.pi z hz
  have h1 : xaK ∈ spanIn z {m₁} := by rw [← hsp.1, hpi]; exact Submodule.subset_span rfl
  have h2 : m₁ ∈ spanIn z {xaK} := by rw [← hpi, hsp.1]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 h2
  have hc1 : (c : K) * m₁ = xaK := hc
  have hc2 : (c' : K) * xaK = m₁ := hc'
  have hcc : (c : K) * (c' : K) = 1 := by
    have : (c : K) * (c' : K) * xaK = 1 * xaK := by rw [one_mul, mul_assoc, hc2, hc1]
    exact mul_right_cancel₀ hxaK0 this
  have hc0 : (c : K) ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have hm₁0 : m₁ ≠ 0 := fun h => hxaK0 (by rw [← hc1, h, mul_zero])
  have h3 : (1 : K) ∈ spanIn z {m₂} := by rw [← hsp.2]; exact z.one_mem
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h3
  have hd1 : (d : K) * m₂ = 1 := hd
  have hm₂0 : m₂ ≠ 0 := right_ne_zero_of_mul_eq_one hd1
  have hm₂z : m₂ ∈ z := by
    have : m₂ ∈ spanIn z {m₂} := Submodule.subset_span rfl
    rw [← hsp.2] at this
    exact this
  set u : K₂ := algebraMap K K₂ (m₂ / m₁) * T ^ r₀ with hu
  have hN : ∀ y ∈ Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) A : Subalgebra Λ K₂) : Set K₂) ∪ {u, u⁻¹}),
      y ∈ radiusTorsorChart A m₁ m₂ r₀ T := fun y hy =>
    Algebra.subset_adjoin (show IsIntegral _ y from isIntegral_algebraMap (x := (⟨y, hy⟩ :
      Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) A : Subalgebra Λ K₂) : Set K₂) ∪ {u, u⁻¹}))))
  have hle := RadiusTorsor.le_of_mem_spec hR₀
  have huR : u ∈ R₀ := hle (hN u (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))))
  have huR' : u⁻¹ ∈ R₀ := hle (hN u⁻¹ (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl))))
  have hu0 : u ≠ 0 := mul_ne_zero ((map_ne_zero _).2 (div_ne_zero hm₂0 hm₁0)) (pow_ne_zero _ hT)
  have hUu : IsUnitIn R₀ u⁻¹ := ⟨huR', inv_ne_zero hu0, by rw [inv_inv]; exact huR⟩
  have hUc : IsUnitIn R₀ (algebraMap K K₂ c) := ⟨hzR0 c c.2, (map_ne_zero _).2 hc0, by
    rw [← map_inv₀, inv_eq_of_mul_eq_one_right hcc]; exact hzR0 c' c'.2⟩
  have hUm : IsUnitIn R₀ (algebraMap K K₂ m₂) := ⟨hzR0 m₂ hm₂z, (map_ne_zero _).2 hm₂0, by
    rw [← map_inv₀, inv_eq_of_mul_eq_one_left hd1]; exact hzR0 d d.2⟩
  refine ⟨u⁻¹ * algebraMap K K₂ c * algebraMap K K₂ m₂,
    isUnitIn_mono hdom.1 (isUnitIn_mul (isUnitIn_mul hUu hUc) hUm), ?_⟩
  rw [hxal, ← hc1, hu, map_mul, map_div₀]
  have : algebraMap K K₂ m₁ ≠ 0 := (map_ne_zero _).2 hm₁0
  have : algebraMap K K₂ m₂ ≠ 0 := (map_ne_zero _).2 hm₂0
  have : T ^ r₀ ≠ 0 := pow_ne_zero _ hT
  field_simp

end LogLattice
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
