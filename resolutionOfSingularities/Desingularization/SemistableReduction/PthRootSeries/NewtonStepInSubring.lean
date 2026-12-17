import Desingularization.SemistableReduction.PthRootSeries.NewtonIterationZero
open MvPowerSeries Filter Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem evalAt_mem_subring (S : Subring P) (hS : IsClosed (S : Set P)) {F : MvPowerSeries (Fin j) P}
    (hF : Desingularization.NonarchimedeanAnalysis.IsRestricted F) (hFS : ∀ I, coeff I F ∈ S) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (haS : ∀ m, a m ∈ S) : Desingularization.NonarchimedeanAnalysis.evalTsum a F ∈ S := by
  have hs := (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.summable_coeff_mul_monomialEval hF a ha).hasSum
  refine hS.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine S.sum_mem fun I _ => S.mul_mem (hFS I) ?_
  unfold Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.monomialEval Finsupp.prod
  exact S.prod_mem fun m _ => S.pow_mem (haS m) _

theorem det_mem_subring {n : Type*} [Fintype n] [DecidableEq n] (S : Subring P) (A : Matrix n n P)
    (h : ∀ i k, A i k ∈ S) : A.det ∈ S := by
  let A' : Matrix n n S := Matrix.of fun i k => ⟨A i k, h i k⟩
  have : A = A'.map S.subtype := by ext i k; rfl
  have h2 := RingHom.map_det S.subtype A'
  rw [RingHom.mapMatrix_apply] at h2
  rw [this, ← h2]
  exact (A'.det).2

theorem inv_mem_of_norm_sub_lt (S : Subring P) (hS : IsClosed (S : Set P)) {c₀ d : P} (hc : c₀⁻¹ ∈ S)
    (hd : d ∈ S) (hdc : ‖d - c₀‖ < ‖c₀‖) : d⁻¹ ∈ S := by
  have hc0 : c₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hdc; exact (norm_nonneg _).not_gt hdc
  set w := 1 - c₀⁻¹ * d with hw
  have hwS : w ∈ S := S.sub_mem S.one_mem (S.mul_mem hc hd)
  have hw1 : ‖w‖ < 1 := by
    have : w = c₀⁻¹ * (c₀ - d) := by rw [hw]; field_simp
    rw [this, norm_mul, norm_inv, norm_sub_rev, inv_mul_lt_one₀ (norm_pos_iff.2 hc0)]
    exact hdc
  have hsum := hasSum_geometric_of_norm_lt_one hw1
  have hmem : (1 - w)⁻¹ ∈ S := hS.mem_of_tendsto hsum
    (Filter.Eventually.of_forall fun s => S.sum_mem fun n _ => S.pow_mem hwS n)
  have e : d⁻¹ = (1 - w)⁻¹ * c₀⁻¹ := by
    rw [hw, sub_sub_cancel, mul_inv, inv_inv]; field_simp
  rw [e]; exact S.mul_mem hmem hc

theorem newtonStep_mem_of_isClosed_subring (S : Subring P) (hS : IsClosed (S : Set P))
    {F : Fin j → MvPowerSeries (Fin j) P} (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i))
    (hFS : ∀ i I, coeff I (F i) ∈ S) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (haS : ∀ m, a m ∈ S) (hdet : (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a).det⁻¹ ∈ S) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F a m ∈ S := by
  have hJ : ∀ i k, Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a i k ∈ S := fun i k =>
    evalAt_mem_subring S hS (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.isRestricted_formalPartialDeriv (hF i) k)
      (fun I => by rw [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.coeff_formalPartialDeriv]; exact S.mul_mem (natCast_mem S _) (hFS i _)) a ha haS
  have hV : ∀ i, Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F a i ∈ S := fun i => evalAt_mem_subring S hS (hF i) (hFS i) a ha haS
  have hI : ∀ i k, (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a)⁻¹ i k ∈ S := by
    intro i k
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine S.mul_mem hdet ?_
    rw [Matrix.adjugate_apply]
    apply det_mem_subring
    intro x y
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · exact hJ _ _
  simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep, Pi.sub_apply]
  refine S.sub_mem (haS m) ?_
  simp only [Matrix.mulVec, dotProduct]
  exact S.sum_mem fun k _ => S.mul_mem (hI m k) (hV k)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

lemma norm_evalAt_sub_constantCoeff_lt {g : MvPowerSeries (Fin j) Q} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm g) (z : Fin j → Q)
    (hz : ∀ m, ‖z m‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g - constantCoeff g‖ < ‖constantCoeff g‖ := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨_, hg.2⟩
  have hc : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg.1
  set g' := g - C (constantCoeff g) with hg'
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖constantCoeff g‖ 1 g' := by
    intro J
    by_cases hJ : J = 0
    · subst hJ; simp only [hg', map_sub, coeff_zero_eq_constantCoeff, constantCoeff_C, sub_self,
        norm_zero]
      exact mul_nonneg hc.le (pow_nonneg hρ0 _)
    · have : J.degree ≠ 0 := fun h0 => hJ ((Finsupp.degree_eq_zero_iff _).1 h0)
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one, hg', map_sub, coeff_C, if_neg hJ,
        sub_zero]
      exact hg.2 J
  have htail : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g'‖ < ‖constantCoeff g‖ :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ hc.le hfil).trans_lt
      (by rw [pow_one]; exact mul_lt_of_lt_one_right hc hρ1)
  rwa [hg', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C] at htail

lemma evalAt_smul (c : Q) (g : MvPowerSeries (Fin j) Q) (a : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (c • g) = c * Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, coeff_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma pd_C (m : Fin j) (c : Q) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (C c : MvPowerSeries (Fin j) Q) = 0 := by
  ext I; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C, if_neg, mul_zero, map_zero]
  intro h; have := congrArg (fun J => J m) h; simp at this

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint
