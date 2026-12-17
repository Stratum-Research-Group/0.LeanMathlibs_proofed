import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.AdjacencyComponents
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LexGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation (subalgebraPiece subalgebraGradedAlgebra)

universe u

namespace ComponentAdjacency

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.one_mem_spanIn_iff_exists_isUnit (hb : ChartAxioms k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {S : Set K} (hS : S ⊆ R) :
    (1 : K) ∈ spanIn R S ↔ ∃ s ∈ S, IsUnitIn R s := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hsub : S ⊆ nonUnitsIn R := fun s hs => ⟨hS hs, hne s hs⟩
    have h2 : (1 : K) ∈ spanIn R (nonUnitsIn R) := Submodule.span_mono hsub h
    rw [hb.nonU_add hR] at h2
    exact h2.2 ⟨R.one_mem, one_ne_zero, by simp⟩
  · rintro ⟨s, hs, hsR, hs0, hsi⟩
    have hmem : (⟨s⁻¹, hsi⟩ : R) • s ∈ Submodule.span R S :=
      Submodule.smul_mem _ _ (Submodule.subset_span hs)
    have e : (⟨s⁻¹, hsi⟩ : R) • s = 1 := by
      rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hs0
    rw [e] at hmem
    exact hmem

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.spanIdeal (A : Subalgebra k K) (S : Set K) : Ideal A := Ideal.span {a : A | (a : K) ∈ S}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.localizationAt_mem_zeroLocus_iff_ideal_le (hb : ChartAxioms k) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {S : Set K} (hSA : S ⊆ A) {π : IdealSheaf k K}
    (hπ : ∀ R ∈ spec A, π R = spanIn R S) {V : PointSpace k K} (hAV : spec A ⊆ V) {p : Ideal A} (hp : p.IsPrime) :
    (localizationAt A p ∈ V ∧ (1 : K) ∉ π (localizationAt A p)) ↔ spanIdeal A S ≤ p := by
  have hR : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  have hloc : IsLocalSubalgebra (localizationAt A p) := (hb.pt ⟨A, hA, hR⟩).1
  have hle : A ≤ localizationAt A p := BoundaryComponentGluing.le_localizationAt A p
  rw [hπ _ hR, one_mem_spanIn_iff_exists_isUnit hb hloc (hSA.trans hle), spanIdeal, Ideal.span_le]
  constructor
  · rintro ⟨-, h⟩ a ha
    by_contra hap
    exact h ⟨a, ha, (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hp a).2 hap⟩
  · intro h
    refine ⟨hAV hR, ?_⟩
    rintro ⟨s, hs, hu⟩
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hp ⟨s, hSA hs⟩).1 hu (h hs)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.isHomogeneous_ideal_span_of_homogeneous {j : ℕ} (G : TorusGrading k K j) {A : Subalgebra k K} (hAi : G.IsHomogeneous A) {S : Set K}
    (hSh : ∀ f ∈ S, IsHomogeneous G f) :
    letI := subalgebraGradedAlgebra G A hAi
    (spanIdeal A S).IsHomogeneous (subalgebraPiece G A) := by
  let := subalgebraGradedAlgebra G A hAi
  refine Ideal.homogeneous_span _ _ fun a ha => ?_
  obtain ⟨l, hl⟩ := hSh _ ha
  exact ⟨l, hl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.exists_homogeneous_mem_not_mem_of_isHomogeneous {j : ℕ} (G : TorusGrading k K j) {A : Subalgebra k K} (hAi : G.IsHomogeneous A) {q p : Ideal A}
    (hq : letI := subalgebraGradedAlgebra G A hAi; q.IsHomogeneous (subalgebraPiece G A)) (hqp : ¬ q ≤ p) :
    ∃ g : A, g ∈ q ∧ g ∉ p ∧ IsHomogeneous G (g : K) := by
  classical
  let := subalgebraGradedAlgebra G A hAi
  obtain ⟨x, hxq, hxp⟩ := Set.not_subset.1 hqp
  by_contra hne
  push Not at hne
  apply hxp
  rw [← DirectSum.sum_support_decompose (subalgebraPiece G A) x]
  refine Ideal.sum_mem _ fun l _ => ?_
  by_contra hl
  exact hne _ ((hq.mem_iff).1 hxq l) hl ⟨l, (DirectSum.decompose (subalgebraPiece G A) x l).2⟩

end ComponentAdjacency

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
