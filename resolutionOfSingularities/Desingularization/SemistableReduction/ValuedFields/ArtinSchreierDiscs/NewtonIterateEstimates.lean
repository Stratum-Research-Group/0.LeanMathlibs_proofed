import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.NewtonSequence
open MvPowerSeries Filter Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem mem_evalAt_sub (S : Subring P) (hS : IsClosed (S : Set P)) {F : MvPowerSeries (Fin j) P}
    (hF : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted F) (hFS : ∀ I, coeff I F ∈ S) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (haS : ∀ m, a m ∈ S) : evalAt a F ∈ S := by
  have hs := (EtaleNewton.summable_eval hF a ha).hasSum
  refine hS.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine S.sum_mem fun I _ => S.mul_mem (hFS I) ?_
  unfold EtaleNewton.monomial Finsupp.prod
  exact S.prod_mem fun m _ => S.pow_mem (haS m) _

theorem mem_det_sub {n : Type*} [Fintype n] [DecidableEq n] (S : Subring P) (A : Matrix n n P)
    (h : ∀ i k, A i k ∈ S) : A.det ∈ S := by
  let A' : Matrix n n S := Matrix.of fun i k => ⟨A i k, h i k⟩
  have hA : A = A'.map S.subtype := by ext i k; rfl
  have h2 := RingHom.map_det S.subtype A'
  rw [RingHom.mapMatrix_apply] at h2
  rw [hA, ← h2]
  exact (A'.det).2

theorem inv_mem_of_norm_sub_lt (S : Subring P) (hS : IsClosed (S : Set P)) {c₀ d : P} (hc : c₀⁻¹ ∈ S)
    (hd : d ∈ S) (hdc : ‖d - c₀‖ < ‖c₀‖) : d⁻¹ ∈ S := by
  have hc0 : c₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hdc; exact (norm_nonneg _).not_gt hdc
  set w := 1 - c₀⁻¹ * d with hw
  have hwS : w ∈ S := S.sub_mem S.one_mem (S.mul_mem hc hd)
  have hw1 : ‖w‖ < 1 := by
    have e1 : w = c₀⁻¹ * (c₀ - d) := by rw [hw]; field_simp
    rw [e1, norm_mul, norm_inv, norm_sub_rev, inv_mul_lt_one₀ (norm_pos_iff.2 hc0)]
    exact hdc
  have hsum := hasSum_geometric_of_norm_lt_one hw1
  have hmem : (1 - w)⁻¹ ∈ S := hS.mem_of_tendsto hsum
    (Filter.Eventually.of_forall fun s => S.sum_mem fun n _ => S.pow_mem hwS n)
  have e : d⁻¹ = (1 - w)⁻¹ * c₀⁻¹ := by
    rw [hw, sub_sub_cancel, mul_inv, inv_inv]; field_simp
  rw [e]; exact S.mul_mem hmem hc

theorem mem_newtonIterate_sub (S : Subring P) (hS : IsClosed (S : Set P))
    {F : Fin j → MvPowerSeries (Fin j) P} (hF : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (F i))
    (hFS : ∀ i I, coeff I (F i) ∈ S) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (haS : ∀ m, a m ∈ S) (hdet : (EtaleNewton.jacobianMatrix F a).det⁻¹ ∈ S) (m : Fin j) :
    EtaleNewton.newtonStep F a m ∈ S := by
  have hJ : ∀ i k, EtaleNewton.jacobianMatrix F a i k ∈ S := fun i k =>
    mem_evalAt_sub S hS (EtaleNewton.isRestricted_pderiv (hF i) k)
      (fun I => by rw [EtaleNewton.coeff_pderiv]; exact S.mul_mem (natCast_mem S _) (hFS i _)) a ha haS
  have hV : ∀ i, EtaleNewton.coordinateValuation F a i ∈ S := fun i => mem_evalAt_sub S hS (hF i) (hFS i) a ha haS
  have hI : ∀ i k, (EtaleNewton.jacobianMatrix F a)⁻¹ i k ∈ S := by
    intro i k
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine S.mul_mem hdet ?_
    rw [Matrix.adjugate_apply]
    apply mem_det_sub
    intro x y
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · exact hJ _ _
  simp only [EtaleNewton.newtonStep, Pi.sub_apply]
  refine S.sub_mem (haS m) ?_
  simp only [Matrix.mulVec, dotProduct]
  exact S.sum_mem fun k _ => S.mul_mem (hI m k) (hV k)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

lemma norm_evalAt_sub_const_lt {g : MvPowerSeries (Fin j) Q} (hg : GlobalFrames.IsLocallyConstant g) (z : Fin j → Q)
    (hz : ∀ m, ‖z m‖ < 1) : ‖evalAt z g - constantCoeff g‖ < ‖constantCoeff g‖ := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hz
  have hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g := ⟨_, hg.2⟩
  have hc : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg.1
  set g' := g - C (constantCoeff g) with hg'
  have hfil : filtration ρ ‖constantCoeff g‖ 1 g' := by
    intro J
    by_cases hJ : J = 0
    · subst hJ; simp only [hg', map_sub, coeff_zero_eq_constantCoeff, constantCoeff_C, sub_self,
        norm_zero]
      exact mul_nonneg hc.le (pow_nonneg hρ0 _)
    · have hd : J.degree ≠ 0 := fun h0 => hJ ((Finsupp.degree_eq_zero_iff _).1 h0)
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one, hg', map_sub, coeff_C, if_neg hJ,
        sub_zero]
      exact hg.2 J
  have htail : ‖evalAt z g'‖ < ‖constantCoeff g‖ :=
    (norm_evalAt_of_mem_filtration hρ0 hρ1.le hρ hc.le hfil).trans_lt
      (by rw [pow_one]; exact mul_lt_of_lt_one_right hc hρ1)
  rwa [hg', eval_sub hz hb (hasBoundedCoeffs_C _), eval_C] at htail

lemma evalAt_smul (c : Q) (g : MvPowerSeries (Fin j) Q) (a : Fin j → Q) :
    evalAt a (c • g) = c * evalAt a g := by
  simp only [eval_eq_tsum, coeff_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma partialDeriv_C (m : Fin j) (c : Q) : pairing m (C c : MvPowerSeries (Fin j) Q) = 0 := by
  ext I; rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, coeff_C, if_neg, mul_zero, map_zero]
  intro h; have h2 := congrArg (fun J => J m) h; simp at h2

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation
