import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MultivariateNewton
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

open MvPowerSeries

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] {j : ℕ}

theorem eval_mem [CompleteSpace P] (S : Subfield P) (hS : IsClosed (S : Set P))
    {F : MvPowerSeries (Fin j) P} (hF : IsRestricted F) (hFS : ∀ I, coeff I F ∈ S) (a : Fin j → P)
    (ha : ∀ m, ‖a m‖ ≤ 1) (haS : ∀ m, a m ∈ S) : evalAt a F ∈ S := by
  have hs := (summable_eval hF a ha).hasSum
  refine hS.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine S.sum_mem fun I _ => S.mul_mem (hFS I) ?_
  unfold monomial Finsupp.prod
  exact S.prod_mem fun m _ => S.pow_mem (haS m) _

theorem det_mem (S : Subfield P) (A : Matrix (Fin j) (Fin j) P) (h : ∀ i k, A i k ∈ S) :
    A.det ∈ S := by
  let A' : Matrix (Fin j) (Fin j) S := Matrix.of fun i k => ⟨A i k, h i k⟩
  have hA : A = A'.map S.subtype := by ext i k; rfl
  have h2 := RingHom.map_det S.subtype A'
  rw [RingHom.mapMatrix_apply] at h2
  rw [hA, ← h2]
  exact (A'.det).2

theorem newtonIterate_mem [CompleteSpace P] (S : Subfield P) (hS : IsClosed (S : Set P))
    {F : Fin j → MvPowerSeries (Fin j) P} (hF : ∀ i, IsRestricted (F i))
    (hFS : ∀ i I, coeff I (F i) ∈ S) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (haS : ∀ m, a m ∈ S) (m : Fin j) : newtonStep F a m ∈ S := by
  have hJ : ∀ i k, jacobianMatrix F a i k ∈ S := fun i k =>
    eval_mem S hS (isRestricted_pderiv (hF i) k)
      (fun I => by rw [coeff_pderiv]; exact S.mul_mem (natCast_mem S _) (hFS i _)) a ha haS
  have hV : ∀ i, coordinateValuation F a i ∈ S := fun i => eval_mem S hS (hF i) (hFS i) a ha haS
  have hI : ∀ i k, (jacobianMatrix F a)⁻¹ i k ∈ S := by
    intro i k
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine S.mul_mem (S.inv_mem (det_mem S _ hJ)) ?_
    rw [Matrix.adjugate_apply]
    apply det_mem
    intro x y
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · exact hJ _ _
  simp only [newtonStep, Pi.sub_apply]
  refine S.sub_mem (haS m) ?_
  simp only [Matrix.mulVec, dotProduct]
  exact S.sum_mem fun k _ => S.mul_mem (hI m k) (hV k)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton
