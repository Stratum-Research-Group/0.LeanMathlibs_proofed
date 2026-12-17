import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.EvalToField
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorOfNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators (IsIntegrallyClosedIn)
universe u
namespace EvalToField
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k}
variable {F₀ : InvertibleBoundaryVariety k K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'} {R : Subalgebra k K'}
theorem pullback_boundaryIdeal_subset {j : ℕ} (F : EquivariantBoundaryVariety k K' j) (z : Subalgebra k K') : pullback F.X F.π z ⊆ z := by
  apply Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.spanIn_subset
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.boundaryIdeal_subset F hR₀ hf)

theorem exists_common_monomial_denominator (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {ι : Type*} [Fintype ι] [DecidableEq ι] {z : Subalgebra k K'}
    {π : IdealSheaf k K'} (hπ : π z ⊆ z) (f : ι → K')
    (hden : ∀ j, ∃ a s : MvPolynomial (Fin l) D.cB.A, evalToField D s ∈ boundaryMonoid π z ∧ f j = evalToField D a / evalToField D s) :
    ∃ s0 : MvPolynomial (Fin l) D.cB.A, evalToField D s0 ∈ boundaryMonoid π z ∧ ∀ j, ∃ a, f j * evalToField D s0 = evalToField D a := by
  choose a s hs he using hden
  refine ⟨∏ j, s j, ?_, fun j => ⟨a j * ∏ j' ∈ Finset.univ.erase j, s j', ?_⟩⟩
  · rw [map_prod]
    apply Finset.prod_induction _ (fun x => x ∈ boundaryMonoid π z)
    · exact fun x y hx hy => Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mul_mem_boundaryMonoid hx hy
    · exact Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_boundaryMonoid_of_isUnitIn hπ ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩
    · exact fun j _ => hs j
  · have h0 : evalToField D (s j) ≠ 0 := (hs j).2.1
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j), he j, map_mul, map_mul]
    field_simp

theorem exists_fin_generators_subalgebra (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) : ∃ (r : ℕ) (gen : Fin r → D.c.A),
    (D.c.A : Subalgebra k K') = Algebra.adjoin k (Set.range fun i => ((gen i : D.c.A) : K')) := by
  obtain ⟨s, hs⟩ := D.c.chart.1
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hmem : ∀ i, ((e i : s) : K') ∈ D.c.A := fun i => by
    rw [← hs]; exact Algebra.subset_adjoin (e i).2
  refine ⟨s.card, fun i => ⟨_, hmem i⟩, ?_⟩
  have hr : (Set.range fun i => ((e i : s) : K')) = (s : Set K') := by
    ext y
    exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  exact hs.symm.trans (congrArg _ hr.symm)
end EvalToField
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
