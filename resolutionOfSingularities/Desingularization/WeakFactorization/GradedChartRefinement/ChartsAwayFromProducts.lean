import Desingularization.WeakFactorization.GradedChartRefinement.DegreeZeroCovers
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.GradedChartRefinement
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)

private theorem homogeneousPart_mul_mem {n m : ℤ} {x y : L} (hx : x ∈ F.homogeneousPart n)
    (hy : y ∈ F.homogeneousPart m) : x * y ∈ F.homogeneousPart (n + m) :=
  F.grading.mul (fun _ => n) (fun _ => m) x y hx hy

private theorem homogeneousPart_pow_mem {s : L} (hs : s ∈ F.homogeneousPart 0) (m : ℕ) :
    s ^ m ∈ F.homogeneousPart 0 := by
  induction m with
  | zero => rw [pow_zero]; exact F.grading.one
  | succ m ih => rw [pow_succ]; simpa using homogeneousPart_mul_mem F ih hs

theorem away_degree_zero_product_isChart (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A : Subalgebra k L} (hAc : Desingularization.LogRegularModels.IsAffineChart A)
    (hA : F.grading.IsInvariant A) (hqc : Desingularization.LogRegularModels.IsAffineChart (F.degreeZero A)) {s : L} (hs0 : s ≠ 0) {a b : L} (ha : a ∈ A)
    (had : a ∈ F.homogeneousPart 1) (hb : b ∈ A) (hbd : b ∈ F.homogeneousPart (-1)) (hs : s = a * b) :
    ∃ s0 : K, F.embedding s0 = s ∧ F.degreeZero (Desingularization.SemistableReduction.BirationalAlgebra.away A s) = Desingularization.SemistableReduction.BirationalAlgebra.away (F.degreeZero A) s0 ∧
      Desingularization.LogRegularModels.IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.away A s) ∧ F.grading.IsInvariant (Desingularization.SemistableReduction.BirationalAlgebra.away A s) ∧ Desingularization.LogRegularModels.IsAffineChart (F.degreeZero (Desingularization.SemistableReduction.BirationalAlgebra.away A s)) ∧
      _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A s) = {R | R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R s} ∧
      _root_.Desingularization.LogRegularModels.spec (F.degreeZero (Desingularization.SemistableReduction.BirationalAlgebra.away A s)) = {R0 | R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R0 s0} ∧
      s ∈ A ∧ s ∈ F.homogeneousPart 0 ∧
      (∃ t ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A s, t ≠ 0 ∧ t⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A s ∧ t ∈ F.homogeneousPart 1) := by
  have hsA : s ∈ A := hs ▸ A.mul_mem ha hb
  have hsd : s ∈ F.homogeneousPart 0 := by
    have h := homogeneousPart_mul_mem F had hbd
    have e : (1 : ℤ) + -1 = 0 := by norm_num
    rw [e] at h
    rw [hs]; exact h
  obtain ⟨s0, hs0e⟩ := (F.mem_grading_iff 0 s).1 hsd
  have hes : F.embedding s0 = s := by simpa using hs0e.symm
  have hs00 : s0 ≠ 0 := by
    rintro rfl
    apply hs0
    rw [← hes, map_zero]
  have hs0A : s0 ∈ F.degreeZero A := by
    show F.embedding s0 ∈ A
    rw [hes]; exact hsA
  have hAway := hB.away_chart hAc hsA hs0
  have hAway0 := hB.away_chart hqc hs0A hs00
  have heq : F.degreeZero (Desingularization.SemistableReduction.BirationalAlgebra.away A s) =
      Desingularization.SemistableReduction.BirationalAlgebra.away (F.degreeZero A) s0 := by
    ext x
    show F.embedding x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A s ↔ _
    rw [hB.mem_away hsA hs0, hB.mem_away hs0A hs00]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      show F.embedding (s0 ^ n * x) ∈ A
      rw [map_mul, map_pow, hes]; exact hn
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h : F.embedding (s0 ^ n * x) ∈ A := hn
      rwa [map_mul, map_pow, hes] at h
  have hinv : F.grading.IsInvariant (Desingularization.SemistableReduction.BirationalAlgebra.away A s) := by
    have h := hG.adjoin (S := {s⁻¹}) hA (by
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact ⟨_, F.grading.inv (fun _ => 0) s hsd⟩)
    exact h
  have hle : ∀ x ∈ A, x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A s :=
    fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hs0
    rw [hs, zero_mul]
  have hainv : a⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A s := by
    rw [hB.mem_away hsA hs0]
    refine ⟨1, ?_⟩
    have e : s ^ 1 * a⁻¹ = b := by
      rw [pow_one, hs, mul_comm a b, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
    rw [e]; exact hb
  rw [heq]
  exact ⟨s0, hes, rfl, hAway.1, hinv, hAway0.1, hAway.2, hAway0.2, hsA, hsd, a, hle a ha, ha0, hainv, had⟩

theorem span_away_homogeneous_eq (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {A R : Subalgebra k L} {s : L} (hsA : s ∈ A) (hs0 : s ≠ 0)
    (hsd : s ∈ F.homogeneousPart 0) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R s) (n : ℤ) :
    _root_.Desingularization.LogRegularModels.spanIn R {f | f ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A s ∧ f ∈ F.homogeneousPart n} = _root_.Desingularization.LogRegularModels.spanIn R {f | f ∈ A ∧ f ∈ F.homogeneousPart n} := by
  have hsR : s⁻¹ ∈ R := hu.2.2
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨hf, hfd⟩
    rw [SetLike.mem_coe]
    obtain ⟨m, hm⟩ := (hB.mem_away hsA hs0).1 hf
    have hgd : s ^ m * f ∈ F.homogeneousPart n := by
      simpa using homogeneousPart_mul_mem F (homogeneousPart_pow_mem F hsd m) hfd
    have hg : s ^ m * f ∈ Submodule.span R {f | f ∈ A ∧ f ∈ F.homogeneousPart n} :=
      Submodule.subset_span ⟨hm, hgd⟩
    have hpow : s⁻¹ ^ m ∈ R := R.pow_mem hsR m
    have e : f = (⟨s⁻¹ ^ m, hpow⟩ : R) • (s ^ m * f) := by
      show f = s⁻¹ ^ m * (s ^ m * f)
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hg
  · apply Submodule.span_mono
    rintro f ⟨hf, hfd⟩
    exact ⟨Algebra.subset_adjoin (Set.mem_union_left _ hf), hfd⟩

end Desingularization.WeakFactorization.GradedChartRefinement
