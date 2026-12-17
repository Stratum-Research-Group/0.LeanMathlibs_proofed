import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.UniqueMonomialExponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedLogLiftAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.DomainShrinking
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts

universe u

theorem exists_homogeneous_isUnit_adjoinInv {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) {A R : Subalgebra k K}
    (hA : G.IsHomogeneous A) (hR : R ∈ spec A) {ι : Type} [Fintype ι] (W : ι → K) (dW : ι → Fin j → ℤ)
    (hW : ∀ i, IsUnitIn R (W i)) (hdW : ∀ i, W i ∈ G.pc (dW i)) :
    ∃ (f : A) (d : Fin j → ℤ), (f : K) ∈ G.pc d ∧ IsUnitIn R (f : K) ∧
      ∀ i, ∃ w : adjoinInv A (f : K), IsUnit w ∧ (w : K) = W i := by
  classical
  letI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.subalgebraGradedRing G A hA
  obtain ⟨q, hq, rfl⟩ := hR
  choose e s hs b hb hsq hsb using fun i =>
    exists_homogeneous_mul_eq_of_mem_localizationAt G (RingHom.id A) (fun l => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.subalgebraPiece G A l).toAddSubgroup) (fun _ _ h => h)
      Function.surjective_id hq (hdW i) (hW i).1
  simp only [RingHom.id_apply] at hsq hsb
  have hsi : ∀ i, IsUnitIn (localizationAt A q) (s i : K) := fun i => isUnitIn_localizationAt_of_not_mem (hsq i)
  have hbi : ∀ i, IsUnitIn (localizationAt A q) (b i : K) := fun i => by rw [← hsb i]; exact isUnitIn_mul (hsi i) (hW i)
  have hh : (∏ i, s i * b i) ∈ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.subalgebraPiece G A (∑ i, (e i + (e i + dW i)))).toAddSubgroup :=
    SetLike.prod_mem_graded (A := fun l => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.subalgebraPiece G A l).toAddSubgroup) _ _
      (fun i _ => SetLike.mul_mem_graded (A := fun l => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.subalgebraPiece G A l).toAddSubgroup) (hs i) (hb i))
  have hu : IsUnitIn (localizationAt A q) ((∏ i, s i * b i : A) : K) := by
    rw [SubmonoidClass.coe_finsetProd]
    exact isUnitIn_prod _ _ (fun i _ => by rw [MulMemClass.coe_mul]; exact isUnitIn_mul (hsi i) (hbi i))
  refine ⟨∏ i, s i * b i, _, hh, hu, fun i => ?_⟩
  obtain ⟨r, hr⟩ : s i * b i ∣ ∏ i, s i * b i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hrK : ((∏ i, s i * b i : A) : K) = s i * b i * r := by rw [hr]; rfl
  have h1 : W i ∈ adjoinInv A ((∏ i, s i * b i : A) : K) := (mem_adjoinInv_iff (∏ i, s i * b i).2 hu.2.1).2 ⟨1, by
    rw [pow_one, hrK, show (s i : K) * b i * r * W i = (s i * W i) * b i * r by ring, hsb]
    exact (b i * b i * r).2⟩
  have h2 : (W i)⁻¹ ∈ adjoinInv A ((∏ i, s i * b i : A) : K) := (mem_adjoinInv_iff (∏ i, s i * b i).2 hu.2.1).2 ⟨1, by
    rw [pow_one, hrK, ← hsb, show (s i : K) * (s i * W i) * r * (W i)⁻¹ = s i * s i * r * (W i * (W i)⁻¹) by ring,
      mul_inv_cancel₀ (hW i).2.1, mul_one]
    exact (s i * s i * r).2⟩
  exact ⟨⟨W i, h1⟩, IsUnit.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ (hW i).2.1)), rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift
