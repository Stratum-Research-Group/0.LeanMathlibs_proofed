import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem le_normalize (A : Subalgebra k L) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  rw [Desingularization.LogRegularModels.normalization.eq_1]
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := L) (x := ⟨x, hx⟩))

theorem parameter_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  exact F.transcendental (h ▸ isAlgebraic_zero)

theorem prod_map_mul_pow_eq (i : K →ₐ[k] L) (z : L) {d : ℕ} (a : Fin d → ℕ) (g : Fin d → K) :
    ∏ l, (i (g l) * z ^ a l) = i (∏ l, g l) * z ^ (∑ l, a l) := by
  rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]

theorem prod_update_mem_homogeneousSections (i : K →ₐ[k] L) (z : L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ)
    (a : Fin d → ℕ) (ha : ∀ l, a l ≤ n) (g : Fin d → K) (hg : ∀ l, g l ∈ sections V (E (a l))) (l1 l2 : Fin d) :
    ∏ l, (i (Function.update g l2 (g l1) l) * z ^ Function.update a l2 (a l1) l) ∈ homogeneousSections i z V E n d := by
  have hg' : ∀ l, g l ∈ V ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, g l ∈ E (a l) R :=
    fun l => hg l
  have ha' : ∀ l, Function.update a l2 (a l1) l ≤ n := by
    intro l
    simp only [Function.update_apply]
    split_ifs <;> exact ha _
  have hsum : ∑ l, Function.update a l2 (a l1) l ≤ n * d := by
    calc ∑ l, Function.update a l2 (a l1) l ≤ ∑ _l : Fin d, n := Finset.sum_le_sum (fun l _ => ha' l)
      _ = n * d := by simp [mul_comm]
  simp only [homogeneousSections, Set.mem_ofPred_eq]
  refine ⟨∑ l, Function.update a l2 (a l1) l, hsum, ∏ l, Function.update g l2 (g l1) l, ?_,
    prod_map_mul_pow_eq i z _ _⟩
  refine ⟨Subalgebra.prod_mem _ (fun l _ => ?_), fun R hR => ?_⟩
  · simp only [Function.update_apply]
    split_ifs
    exacts [(hg' l1).1, (hg' l).1]
  · simp only [coefficientPower, Desingularization.LogRegularModels.spanIn.eq_1]
    refine Submodule.subset_span ⟨Function.update a l2 (a l1), ha', rfl, Function.update g l2 (g l1), fun l => ?_, rfl⟩
    simp only [Function.update_apply]
    split_ifs
    exacts [(hg' l1).2 R hR, (hg' l).2 R hR]

theorem ratio_mem_chartAlgebra (i : K →ₐ[k] L) (z : L) (hz : z ≠ 0) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ)
    (a : Fin d → ℕ) (ha : ∀ l, a l ≤ n) (g : Fin d → K) (hg : ∀ l, g l ∈ sections V (E (a l)))
    (hg0 : ∀ l, g l ≠ 0) (l1 l2 : Fin d) :
    (i (g l1) * z ^ a l1) / (i (g l2) * z ^ a l2) ∈ chartAlgebra i z V E n d (∏ l, (i (g l) * z ^ a l)) := by
  have ht0 : ∀ l, i (g l) * z ^ a l ≠ 0 := fun l => mul_ne_zero ((map_ne_zero i).mpr (hg0 l)) (pow_ne_zero _ hz)
  have hPe : (∏ l, (i (Function.update g l2 (g l1) l) * z ^ Function.update a l2 (a l1) l)) =
      (i (g l1) * z ^ a l1) * ∏ l ∈ Finset.univ.erase l2, (i (g l) * z ^ a l) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun l => i (Function.update g l2 (g l1) l) * z ^ Function.update a l2 (a l1) l) (Finset.mem_univ l2)]
    congr 1
    · simp only [Function.update_self]
    · refine Finset.prod_congr rfl (fun l hl => ?_)
      have hl2 : l ≠ l2 := Finset.ne_of_mem_erase hl
      simp only [Function.update_of_ne hl2]
  have hQ : ∏ l ∈ Finset.univ.erase l2, (i (g l) * z ^ a l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l _ => ht0 l)
  have heq : (i (g l1) * z ^ a l1) / (i (g l2) * z ^ a l2) =
      (∏ l, (i (Function.update g l2 (g l1) l) * z ^ Function.update a l2 (a l1) l)) / ∏ l, (i (g l) * z ^ a l) := by
    rw [hPe, ← Finset.mul_prod_erase Finset.univ (fun l => i (g l) * z ^ a l) (Finset.mem_univ l2),
      mul_div_mul_right _ _ hQ]
  rw [heq]
  unfold chartAlgebra
  exact le_normalize _ (Algebra.subset_adjoin
    (Or.inr ⟨_, prod_update_mem_homogeneousSections i z V E n d a ha g hg l1 l2, rfl⟩))

end

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem chartsHaveHomogeneousUnit : ChartsHaveHomogeneousUnit k F Y I a₀ b₀ J0 Jinf D := by
  intro _ j _ d e hd he A hA
  obtain ⟨V, _, _, h, ⟨a, ha, hsum, g, hg, hg0, rfl⟩, rfl⟩ := hA
  have hz : F.gradingElement ≠ 0 := parameter_ne_zero F
  have ht0 : ∀ l, F.embedding (g l) * F.gradingElement ^ a l ≠ 0 :=
    fun l => mul_ne_zero ((map_ne_zero F.embedding).mpr (hg0 l)) (pow_ne_zero _ hz)
  have hex : ∃ l1 l2, a l1 ≠ a l2 := by
    by_contra hcon
    push Not at hcon
    have l0 : Fin d := ⟨0, hd⟩
    have hs : ∑ l, a l = d * a l0 := by
      rw [Finset.sum_congr rfl (fun l _ => hcon l l0), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hq : (d : ℚ) * a l0 = (j + 1 / 2) * d := by
      rw [← he, ← hsum, hs]
      push_cast
      ring
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (d : ℚ) * (2 * a l0) = d * (2 * j + 1) := by linarith
    have h3 : ((2 * a l0 : ℕ) : ℚ) = ((2 * j + 1 : ℕ) : ℚ) := by
      push_cast
      exact mul_left_cancel₀ hd' h2
    have h4 : 2 * a l0 = 2 * j + 1 := by exact_mod_cast h3
    omega
  obtain ⟨l1, l2, hne⟩ := hex
  refine ⟨(F.embedding (g l1) * F.gradingElement ^ a l1) / (F.embedding (g l2) * F.gradingElement ^ a l2),
    ratio_mem_chartAlgebra F.embedding F.gradingElement hz V _ _ d a ha g hg hg0 l1 l2,
    div_ne_zero (ht0 l1) (ht0 l2), ?_, (a l1 : ℤ) - a l2, by omega, ?_⟩
  · rw [inv_div]
    exact ratio_mem_chartAlgebra F.embedding F.gradingElement hz V _ _ d a ha g hg hg0 l2 l1
  · rw [GradedExtension.homogeneousPart.eq_1, F.mem_grading_iff, HasMuWeight.eq_1]
    refine ⟨g l1 / g l2, ?_⟩
    rw [map_div₀, zpow_sub₀ hz, zpow_natCast, zpow_natCast, mul_div_mul_comm]

end

end Desingularization.WeakFactorization.BirationalCobordism
