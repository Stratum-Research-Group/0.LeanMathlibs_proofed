import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCombination
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {k L : Type u} [Field k]
  [Field L] [Algebra k L] [Algebra k P]

lemma isRestricted_det (M : Matrix (Fin m) (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) (h : ∀ i j, Desingularization.NonarchimedeanAnalysis.IsRestricted (M i j)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted M.det := by
  show M.det ∈ tateAlgebra (Fin m) P
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun s _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subalgebra.prod_mem _ fun i _ => h _ _) _

lemma isRestricted_finsupp_sum_smul (c : L →₀ P) (g : L → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hg : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (g h)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (c.sum fun h t => t • g h) := by
  show _ ∈ tateAlgebra (Fin m) P
  exact Subalgebra.sum_mem _ fun h _ => Subalgebra.smul_mem _ (hg h) _

theorem isRestricted_jacobian_and_exists_inverse (ex : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (y : Fin m → L) (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
    (hg : ∀ h, PderivCombinationOf ex y h) (hX : ∀ l, (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ∈ Submodule.span P (Set.range ex)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => ex (y a)) ∧
      ∃ φ, Desingularization.NonarchimedeanAnalysis.IsRestricted φ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => ex (y a)) * φ = 1 := by
  classical
  choose e he using hg
  choose c hc using fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (hX l)
  let M : Matrix (Fin m) (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :=
    Matrix.of fun l a => (c l).sum fun h t => t • ex (e h a)
  let J : Matrix (Fin m) (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) := Matrix.of fun a j => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv j (ex (y a))
  have hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => ex (y a)) = J.det := rfl
  have key : ∀ l j, (M * J) l j = ∑ h ∈ (c l).support, c l h • MvPowerSeries.pderiv (R := P) j (ex h) := by
    intro l j
    rw [Matrix.mul_apply]
    simp only [M, J, Matrix.of_apply, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, formalPartialDeriv_eq_pderiv]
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
  · rw [hJ]; exact isRestricted_det J fun a j => isRestricted_formalPartialDeriv j (hr _)
  · exact isRestricted_det M fun l a => isRestricted_finsupp_sum_smul _ _ fun h => hr _

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition
