import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissiblePoints
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {k L : Type u} [Field k]
  [Field L] [Algebra k L] [Algebra k P]

lemma isRestricted_det (M : Matrix (Fin m) (Fin m) (GlobalFrames.series m P)) (h : ∀ i j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (M i j)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted M.det := by
  show M.det ∈ restrict (Fin m) P
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun s _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subalgebra.prod_mem _ fun i _ => h _ _) _

lemma isRestricted_finsupp_sum (c : L →₀ P) (g : L → GlobalFrames.series m P) (hg : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (g h)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c.sum fun h t => t • g h) := by
  show _ ∈ restrict (Fin m) P
  exact Subalgebra.sum_mem _ fun h _ => Subalgebra.smul_mem _ (hg h) _

theorem isUnit_jacobian (ex : L →ₐ[k] GlobalFrames.series m P) (y : Fin m → L) (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h))
    (hg : ∀ h, IsAdmissiblePoint ex y h) (hX : ∀ l, (X l : GlobalFrames.series m P) ∈ Submodule.span P (Set.range ex)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (GlobalFrames.jacobian fun a => ex (y a)) ∧
      ∃ φ, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted φ ∧ GlobalFrames.jacobian (fun a => ex (y a)) * φ = 1 := by
  classical
  choose e he using hg
  choose c hc using fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (hX l)
  let M : Matrix (Fin m) (Fin m) (GlobalFrames.series m P) :=
    Matrix.of fun l a => (c l).sum fun h t => t • ex (e h a)
  let J : Matrix (Fin m) (Fin m) (GlobalFrames.series m P) := Matrix.of fun a j => pairing j (ex (y a))
  have hJ : GlobalFrames.jacobian (fun a => ex (y a)) = J.det := rfl
  have key : ∀ l j, (M * J) l j = ∑ h ∈ (c l).support, c l h • MvPowerSeries.pderiv (R := P) j (ex h) := by
    intro l j
    rw [Matrix.mul_apply]
    simp only [M, J, Matrix.of_apply, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, partialDeriv_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [he h j, Finset.smul_sum]
  have hMJ : M * J = 1 := by
    ext l j
    rw [key, Matrix.one_apply]
    have := congrArg (MvPowerSeries.pderiv (R := P) j) (hc l)
    rw [Finsupp.sum, map_sum] at this
    try simp only [Derivation.map_smul, map_smul] at this
    rw [this, MvPowerSeries.pderiv_X, Pi.single_apply]
  have hdet : M.det * J.det = 1 := by rw [← Matrix.det_mul, hMJ, Matrix.det_one]
  refine ⟨?_, M.det, ?_, by rw [hJ, mul_comm, hdet]⟩
  · rw [hJ]
    exact isRestricted_det J fun a j => isRestricted_partialDeriv j (hr _)
  · exact isRestricted_det M fun l a => isRestricted_finsupp_sum _ _ fun h => hr _

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints
