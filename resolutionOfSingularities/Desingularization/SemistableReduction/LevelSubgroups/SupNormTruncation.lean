import Desingularization.SemistableReduction.LevelSubgroups.ExpansionFrames
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_supNorm_sub_truncation_le {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, Desingularization.NonarchimedeanAnalysis.supNorm (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : MvPowerSeries (Fin m) P) ≤ ε := by
  classical
  set T := (hf ε hε).toFinset
  refine ⟨T.sup fun I => I.degree, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => ?_⟩
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_truncBox]
  split_ifs with hI
  · rw [sub_self, norm_zero]; exact hε.le
  · rw [sub_zero]
    by_contra h
    exact hI (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_boxExponent_of_degree_le (Finset.le_sup (f := fun I : Fin m →₀ ℕ => I.degree)
      ((Set.Finite.mem_toFinset _).2 (not_le.1 h).le)))

end

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

omit [IsUltrametricDist P] in
lemma coe_eq_aeval_X (T : MvPolynomial (Fin m) P) :
    (T : MvPowerSeries (Fin m) P) = MvPolynomial.aeval (fun l => (X l : MvPowerSeries (Fin m) P)) T := by
  induction T using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]; rfl
  | add p q hp hq => rw [MvPolynomial.coe_add, hp, hq, map_add]
  | mul_X p l hp => rw [MvPolynomial.coe_mul, hp, map_mul, MvPolynomial.coe_X, MvPolynomial.aeval_X]

lemma exists_fin_sum_eq_finsupp_sum_scalar {A : Type*} [AddCommMonoid A] (c : M →₀ P) (F : M → P → A) :
    ∃ (r : ℕ) (e : Fin r ≃ c.support), c.sum F = ∑ s, F (e s) (c (e s)) := by
  classical
  refine ⟨c.support.card, c.support.equivFin.symm, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (c.support.equivFin.symm.sum_comp (fun x : c.support => F x (c x))).symm

variable [CompleteSpace P]

theorem exists_point_of_norm_le_supNorm (Q : M →+* P)
    (hB : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → M), ‖∑ s, c s * Q (h s)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • S.ex (h s))) :
    ∃ z : Fin m → P, (∀ l, ‖z l‖ ≤ 1) ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h) := by
  classical
  set φ := MonoidAlgebra.lift P P M (Q : M →* P)
  set ψ := MonoidAlgebra.lift P (MvPowerSeries (Fin m) P) M (S.ex : M →* MvPowerSeries (Fin m) P)
  have hBc : ∀ c : MonoidAlgebra P M, ‖φ c‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (ψ c) := fun c => by
    rw [MonoidAlgebra.lift_apply, MonoidAlgebra.lift_apply]
    obtain ⟨r, e, h1⟩ := exists_fin_sum_eq_finsupp_sum_scalar c.coeff (fun h a => a • Q h)
    have h2 : c.coeff.sum (fun h a => a • S.ex h) = ∑ s, c.coeff (e s) • S.ex (e s) := by
      rw [Finsupp.sum, ← Finset.sum_coe_sort c.coeff.support]
      exact (e.sum_comp (fun x : c.coeff.support => c.coeff x • S.ex x)).symm
    change ‖c.coeff.sum (fun a b => b • Q a)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (c.coeff.sum fun a b => b • S.ex a)
    rw [h1, h2]
    exact hB r (fun s => c.coeff (e s)) (fun s => e s)
  have hrep : ∀ l, ∃ (r : ℕ) (p : Fin r → P) (h : Fin r → M),
      (X l : MvPowerSeries (Fin m) P) = ∑ s, p s • S.ex (h s) := fun l => S.exists_eq_sum_smul_expansion_of_mem_span _ (S.coord l)
  choose r p hh hX using hrep
  set ξ : Fin m → MonoidAlgebra P M := fun l => ∑ s, MonoidAlgebra.single (hh l s) (p l s)
  set z : Fin m → P := fun l => ∑ s, p l s * Q (hh l s)
  have hψξ : ∀ l, ψ (ξ l) = X l := fun l => by
    simp only [ξ, ψ, map_sum, MonoidAlgebra.lift_single]; rw [hX l]; rfl
  have hφξ : ∀ l, φ (ξ l) = z l := fun l => by
    simp only [ξ, φ, z, map_sum, MonoidAlgebra.lift_single, smul_eq_mul]; rfl
  have hz1 : ∀ l, ‖z l‖ ≤ 1 := fun l => by
    have := hB _ (p l) (hh l); rw [← hX l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X] at this; exact this
  have hφT : ∀ T : MvPolynomial (Fin m) P, φ (MvPolynomial.aeval ξ T) = MvPolynomial.aeval z T := fun T => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, show (fun i => φ (ξ i)) = z from funext hφξ]
  have hψT : ∀ T : MvPolynomial (Fin m) P, ψ (MvPolynomial.aeval ξ T) = (T : MvPowerSeries (Fin m) P) :=
    fun T => by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, coe_eq_aeval_X,
        show (fun i => ψ (ξ i)) = fun l => X l from funext hψξ]
  refine ⟨z, hz1, fun h => ?_⟩
  set f := S.ex h with hf
  have hbound : ∀ N, ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : MvPowerSeries (Fin m) P) := fun N => by
    have h1 := hBc (MonoidAlgebra.single h 1 - MvPolynomial.aeval ξ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f))
    rw [map_sub, map_sub, hφT, hψT, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul,
      one_smul] at h1
    change ‖Q h - MvPolynomial.aeval z (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : MvPowerSeries (Fin m) P)) at h1
    have h2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - MvPolynomial.aeval z (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : MvPowerSeries (Fin m) P) := by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe, ← eval_sub (S.restr h) (isRestricted_coe_mvPolynomial _) hz1]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz1 _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub_truncBox (isBounded_of_isRestricted (S.restr h)) N)
    have e : Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z f = (Q h - MvPolynomial.aeval z (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f)) +
        -(Desingularization.NonarchimedeanAnalysis.evalTsum z f - MvPolynomial.aeval z (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_neg]; exact h2
  by_contra hne
  have hpos : 0 < ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_supNorm_sub_truncation_le (S.restr h) (half_pos hpos)
  linarith [hbound N]

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
