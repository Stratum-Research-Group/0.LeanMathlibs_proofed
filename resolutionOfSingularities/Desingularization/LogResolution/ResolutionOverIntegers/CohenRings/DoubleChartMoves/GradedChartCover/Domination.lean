import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace BaseChart
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.mem_spanIn_singleton {R : Subalgebra k K} {x g : K} : x ∈ spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  change x ∈ Submodule.span R {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.spanIn_eq_singleton_of_subset {R : Subalgebra k K} {T : Set K} {y : K} (hy : y ∈ T) (hT : T ⊆ spanIn R {y}) :
    spanIn R T = spanIn R {y} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.2 hT
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span hy))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

variable [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.isLocalSubalgebra_of_mem {X : PointSpace k K} (hX : IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := VarietyProperties.exists_chart_mem_spec_subset hX hR
  exact (NormalAffineChart.mem_spec_iff.1 hRA).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.eq_of_dominates_of_dominates {X : PointSpace k K} (hX : IsNormalVariety X) {S R1 R2 : Subalgebra k K} (hS : IsLocalSubalgebra S) (h1 : R1 ∈ X)
    (h2 : R2 ∈ X) (d1 : Dominates S R1) (d2 : Dominates S R2) : R1 = R2 := by
  obtain ⟨O, hO, hdO⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates hS
  exact hX.2 R1 h1 R2 h2 O hO (dominates_trans hdO d1) (dominates_trans hdO d2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.pullback_eq_spanIn_of_dominates {X : PointSpace k K} (hX : IsNormalVariety X) (J : IdealSheaf k K) {R₀ R : Subalgebra k K} (hR₀ : R₀ ∈ X)
    (hR : IsLocalSubalgebra R) (hd : Dominates R R₀) : pullback X J R = spanIn R (J R₀) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, hR1, hd1, hf⟩
    rwa [eq_of_dominates_of_dominates hX hR hR1 hR₀ hd1 hd] at hf
  · intro hf
    exact ⟨R₀, hR₀, hd, hf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.pullback_eq_of_mem {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {R : Subalgebra k K}
    (hR : R ∈ X) : pullback X J R = J R := by
  rw [pullback_eq_spanIn_of_dominates hX J hR (isLocalSubalgebra_of_mem hX hR) ⟨le_rfl, subset_rfl⟩]
  obtain ⟨A, hA, hRA, hAX⟩ := VarietyProperties.exists_chart_mem_spec_subset hX hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAX
  rw [hS R hRA]
  unfold spanIn
  rw [Submodule.span_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.isOpenSubspace_self {X : PointSpace k K} (hX : IsNormalVariety X) : IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => VarietyProperties.exists_chart_mem_spec_subset hX hR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.isBlowupModel_self {j : ℕ} (F : EquivariantBoundaryVariety k K j) : F.IsBlowupModel F.X := by
  refine ⟨_, isAdmissibleIdeal_one, Set.Subset.antisymm (fun R hR => ?_) ?_⟩
  · have hn : ∀ x : K, IsIntegral R x → x ∈ R := by
      obtain ⟨A, a, -, ⟨q, hq, rfl⟩, -⟩ := F.inv R hR
      exact mem_localizationAt_of_isIntegral hq a.2.2
    have hB1 : Algebra.adjoin k ((R : Set K) ∪ (fun g => g / (1 : K)) '' (R : Set K)) ≤ R :=
      Algebra.adjoin_le (by
        rintro x (hx | ⟨y, hy, rfl⟩)
        · exact hx
        · simpa using hy)
    have hB2 : R ≤ Algebra.adjoin k ((R : Set K) ∪ (fun g => g / (1 : K)) '' (R : Set K)) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun g => g / (1 : K)) '' (R : Set K))) = R := by
      apply le_antisymm
      · intro x hx
        rw [le_antisymm hB1 hB2] at hx
        exact hn x (mem_normalization.1 hx)
      · intro x hx
        exact mem_normalization.2 (isIntegral_algebraMap
          (R := Algebra.adjoin k ((R : Set K) ∪ (fun g => g / (1 : K)) '' (R : Set K))) (x := ⟨x, hB2 hx⟩))
    refine ⟨R, hR, 1, one_mem R, one_ne_zero, _, rfl, ?_, le_rfl, subset_rfl⟩
    rw [hN]
    exact NormalAffineChart.self_mem_spec (isLocalSubalgebra_of_mem F.var hR)
  · rintro S ⟨R, hR, f, hf, f0, A, rfl, ⟨p, hp, rfl⟩, d⟩
    have un : ∀ x ∈ R, IsUnitIn (localizationAt _ p) x → IsUnitIn R x := fun x hx u => by
      by_contra h
      exact (d.2 ⟨hx, h⟩).2 u
    have uf : IsUnitIn R f := un f hf ⟨d.1 hf, f0, le_localizationAt _ p (mem_normalization.2 (isIntegral_algebraMap
      (R := Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R))
      (x := ⟨f⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, one_mem R, one_div f⟩)⟩)))⟩
    have a0 : Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R) ≤ R := Algebra.adjoin_le (by
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hx
      · show y / f ∈ R
        rw [div_eq_mul_inv]
        exact mul_mem hy uf.2.2)
    have hn : ∀ x : K, IsIntegral R x → x ∈ R := by
      obtain ⟨A, a, -, ⟨q, hq, rfl⟩, -⟩ := F.inv R hR
      exact mem_localizationAt_of_isIntegral hq a.2.2
    have a1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R)) ≤ R := fun x hx => hn x
      (IsIntegral.map_of_comp_eq (Subalgebra.inclusion a0).toRingHom (RingHom.id K) (by ext; rfl)
        (mem_normalization.1 hx))
    have : localizationAt _ p = R := le_antisymm (Algebra.adjoin_le (by
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact a1 hx
      · exact (un b (a1 b.2) (isUnitIn_localizationAt hb)).2.2)) d.1
    rw [this]
    exact hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.natCast_ne_zero_of_natCast_ne_zero {p : ℕ} (hp : (p : k) ≠ 0) : (p : K) ≠ 0 := fun h =>
  hp (FaithfulSMul.algebraMap_injective k K (by rw [map_natCast, map_zero]; exact h))

end
end BaseChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
