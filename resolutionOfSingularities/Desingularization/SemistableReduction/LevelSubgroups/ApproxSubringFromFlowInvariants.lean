import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.NullArcsConstantResidue
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel

theorem approxSubringWithCurve_of_flowInvariantsStable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBS : FlowInvariantsStable k p) (hR : TriangularSubstActsOnEchelonBasis.{u}) (hU : UnwindingFormalOneParameter.{u} p) (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hT : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) :
    ApproxSubringWithCurveOfFormalGaFlow k p := by
  intro K P _ _ _ _ _ _ v η j U hv ⟨B⟩
  have := charP_residueField (p := p) U.K'
  obtain ⟨N, hN⟩ := hU (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M (reducedDerivationMatrix B) (isUnitriangular_reducedDerivationMatrix B) (reducedDerivationMatrix_coeff_zero B) (reducedDerivationMatrix_coeff_mul_coeff B)
  obtain ⟨ιm, hιm, c₀, hc0, hc1, hnear⟩ := exists_embedding_coeffField_kernelSubring B hUU hT N
  have hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1 := fun o => by
    refine ⟨ιm o, hιm o, ?_⟩
    rw [← norm_neg, neg_sub]
    exact lt_of_le_of_lt (hnear o) (lt_of_le_of_lt
      (mul_le_of_le_one_right hc0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 o.2)) hc1)
  have hq0 : p ^ N ≠ 0 := (pow_pos (Fact.out : p.Prime).pos N).ne'
  have hint : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ kernelSubring B N ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (U.x a) = 0 := by
    intro a
    refine ⟨Polynomial.X ^ p ^ N - Polynomial.C (U.x a ^ p ^ N), Polynomial.monic_X_pow_sub_C _ hq0,
      fun i => ?_, by simp⟩
    have hx : U.x a ^ p ^ N ∈ kernelSubring B N := pow_mem_kernelSubring B N (frameElement U a)
    have hx1 : ‖U.x a ^ p ^ N‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_frame_le_one a)
    have ha : (if i = p ^ N then (1 : P) else 0) ∈ kernelSubring B N ∧
        ‖(if i = p ^ N then (1 : P) else 0)‖ ≤ 1 := by
      split_ifs
      · exact ⟨one_mem _, by rw [norm_one]⟩
      · exact ⟨zero_mem _, by rw [norm_zero]; exact zero_le_one⟩
    have hb : (if i = 0 then U.x a ^ p ^ N else 0) ∈ kernelSubring B N ∧
        ‖(if i = 0 then U.x a ^ p ^ N else 0)‖ ≤ 1 := by
      split_ifs
      · exact ⟨hx, hx1⟩
      · exact ⟨zero_mem _, by rw [norm_zero]; exact zero_le_one⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    exact ⟨sub_mem ha.1 hb.1, (norm_sub_le_max_norm_norm _ _).trans (max_le ha.2 hb.2)⟩
  have hact : U.ActsSatisfying fun _ H => U.MapsUnitBallIntoBoundedSpan (kernelSubring B N) H := by
    intro h hh
    obtain ⟨H, σ, hact, hfix⟩ := B.act h hh
    exact ⟨H, σ, hact, hBS K P v η j U hv B N (kernelSubring B N) h H σ (coe_kernelSubring B N) hh hact hfix⟩
  let G0 : ApproxSubring U := ApproxSubring.mk (kernelSubring B N) (kernelSubring_le_affinoidRing B N) (isClosed_kernelSubring B N) (embedding_mem_kernelSubring B N) ιm hιm
    ⟨c₀, hc1, hnear⟩ hint (reducedKernelSubalgebra B N hι) (mem_reducedKernelSubalgebra_iff_exists_lift B N hι)
  exact ⟨ApproxSubringWithCurve.mk G0 (nullArcsHaveConstantResidue_of_near B N ιm hιm hc0 hc1 hnear)
    ⟨0, fun F _ => not_isWound_boundedRelations B hR N (hN N le_rfl) hι F⟩ hact⟩

end Desingularization.SemistableReduction.AnalyticFrames
