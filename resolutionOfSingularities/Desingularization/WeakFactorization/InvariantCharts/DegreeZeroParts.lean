import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Polynomial

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)

theorem parameter_ne_zero : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

theorem mem_deg_iff (n : ℤ) (x : L) : x ∈ F.homogeneousPart n ↔ ∃ g, x = F.embedding g * F.gradingElement ^ n := by
  rw [GradedExtension.homogeneousPart]
  exact F.mem_grading_iff n x

theorem monomial_mem_deg (g : K) (n : ℤ) : F.embedding g * F.gradingElement ^ n ∈ F.homogeneousPart n := by
  exact (mem_deg_iff F n _).2 ⟨g, rfl⟩

theorem mem_deg_zero_iff (x : L) : x ∈ F.homogeneousPart 0 ↔ ∃ g, x = F.embedding g := by
  rw [mem_deg_iff]
  simp

theorem map_mem_deg_zero (g : K) : F.embedding g ∈ F.homogeneousPart 0 := by
  exact (mem_deg_zero_iff F _).2 ⟨g, rfl⟩

def nonzeroDegrees : Submodule k L := ⨆ (j : Fin 1 → ℤ) (_ : j ≠ 0), F.grading.pc j

private theorem mem_nonzeroDegrees_of_mem_pc {j : Fin 1 → ℤ} (hj : j ≠ 0) {x : L} (hx : x ∈ F.grading.pc j) :
    x ∈ nonzeroDegrees F :=
  Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hx)

theorem mem_nonzeroDegrees {l : ℤ} (hl : l ≠ 0) {x : L} (hx : x ∈ F.homogeneousPart l) : x ∈ nonzeroDegrees F := by
  have hne : (fun _ : Fin 1 => l) ≠ 0 := fun h => hl (congrFun h 0)
  exact mem_nonzeroDegrees_of_mem_pc F hne hx

theorem eq_zero_of_mem_nonzeroDegrees {x : L} (h0 : x ∈ F.homogeneousPart 0) (hx : x ∈ nonzeroDegrees F) : x = 0 := by
  exact Submodule.disjoint_def.1 (F.grading.indep 0) x h0 hx

theorem eq_zero_of_mem_deg_of_mem_deg {l l' : ℤ} (h : l ≠ l') {x : L} (hx : x ∈ F.homogeneousPart l) (hx' : x ∈ F.homogeneousPart l') : x = 0 := by
  have hne : (fun _ : Fin 1 => l') ≠ (fun _ : Fin 1 => l) := fun e => h (congrFun e 0).symm
  have hx'' : x ∈ ⨆ (j : Fin 1 → ℤ) (_ : j ≠ (fun _ : Fin 1 => l)), F.grading.pc j :=
    Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne hx')
  exact Submodule.disjoint_def.1 (F.grading.indep (fun _ : Fin 1 => l)) x hx hx''

theorem exponent_eq_zero_of_mem_deg_zero {c : K} {s : ℤ} (hc : c ≠ 0) (h : F.embedding c * F.gradingElement ^ s ∈ F.homogeneousPart 0) : s = 0 := by
  by_contra hs
  have h0 := eq_zero_of_mem_deg_of_mem_deg F hs (monomial_mem_deg F c s) h
  have hc' : F.embedding c ≠ 0 := by simpa using hc
  exact mul_ne_zero hc' (zpow_ne_zero s (parameter_ne_zero F)) h0

theorem mul_mem_nonzeroDegrees {q x : L} (hq : q ∈ nonzeroDegrees F) (hx : x ∈ F.homogeneousPart 0) : q * x ∈ nonzeroDegrees F := by
  have hle : nonzeroDegrees F ≤ (nonzeroDegrees F).comap (LinearMap.mulRight k x) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro y hy
    rw [Submodule.mem_comap, LinearMap.mulRight_apply]
    have hyx : y * x ∈ F.grading.pc (j + 0) := F.grading.mul j 0 y x hy hx
    rw [add_zero] at hyx
    exact mem_nonzeroDegrees_of_mem_pc F hj hyx
  exact hle hq

theorem component_eq_deg (l : Fin 1 → ℤ) : F.grading.pc l = F.homogeneousPart (l 0) := by
  rw [GradedExtension.homogeneousPart]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]

theorem mem_span_deg_zero_part (M : Set L) (hM : ∀ m ∈ M, ∃ l : ℤ, m ∈ F.homogeneousPart l) {x : L} (h0 : x ∈ F.homogeneousPart 0)
    (hx : x ∈ Submodule.span k M) : x ∈ Submodule.span k (M ∩ F.homogeneousPart 0) := by
  have hle : Submodule.span k M ≤ Submodule.span k (M ∩ F.homogeneousPart 0) ⊔
      Submodule.span k (M \ F.homogeneousPart 0) := by
    rw [← Submodule.span_union]
    apply Submodule.span_mono
    intro m hm
    by_cases h : m ∈ F.homogeneousPart 0
    · exact Or.inl ⟨hm, h⟩
    · exact Or.inr ⟨hm, h⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hx)
  have ha0 : a ∈ F.homogeneousPart 0 := (Submodule.span_le (s := M ∩ F.homogeneousPart 0)).2 (by intro m hm; exact hm.2) ha
  have hb1 : b ∈ nonzeroDegrees F := by
    refine (Submodule.span_le.2 fun m hm => ?_) hb
    obtain ⟨l, hl⟩ := hM m hm.1
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact hm.2 hl
    exact mem_nonzeroDegrees F hl0 hl
  have hb0 : b ∈ F.homogeneousPart 0 := by
    have hsub := Submodule.sub_mem _ h0 ha0
    simpa using hsub
  rw [eq_zero_of_mem_nonzeroDegrees F hb0 hb1, add_zero]
  exact ha

theorem exists_degree_zero_part (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A : Subalgebra k L} (hA : F.grading.IsInvariant A) {a : L} (ha : a ∈ A) :
    ∃ c : K, F.embedding c ∈ A ∧ a - F.embedding c ∈ nonzeroDegrees F := by
  obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA ha
  by_cases h0 : (0 : Fin 1 → ℤ) ∈ s
  · obtain ⟨g, hg⟩ := (mem_deg_zero_iff F (c 0)).1 (hc 0).1
    refine ⟨g, hg ▸ (hc 0).2, ?_⟩
    rw [← hg, ← Finset.add_sum_erase s c h0, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun l hl => ?_
    exact mem_nonzeroDegrees_of_mem_pc F (Finset.ne_of_mem_erase hl) (hc l).1
  · refine ⟨0, by simpa using A.zero_mem, ?_⟩
    rw [map_zero, sub_zero]
    refine Submodule.sum_mem _ fun l hl => ?_
    exact mem_nonzeroDegrees_of_mem_pc F (fun e => h0 (e ▸ hl)) (hc l).1

theorem isIntegral_comap_of_isIntegral (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A : Subalgebra k L} (hA : F.grading.IsInvariant A) {y : K}
    (hy : IsIntegral A (F.embedding y)) : IsIntegral (A.comap F.embedding) y := by
  obtain ⟨p, hp, hroot⟩ := hy
  set n := p.natDegree with hn
  have key : F.embedding y ^ n + ∑ i ∈ Finset.range n, (p.coeff i : L) * F.embedding y ^ i = 0 := by
    rw [hp.as_sum] at hroot
    simpa [Polynomial.eval₂_finsetSum] using hroot
  choose c hcA hcN using fun i => exists_degree_zero_part F hG hA (p.coeff i).2
  have hpow : ∀ i : ℕ, F.embedding y ^ i ∈ F.homogeneousPart 0 := fun i => by
    rw [← map_pow]
    exact map_mem_deg_zero F _
  have hN : ∑ i ∈ Finset.range n, ((p.coeff i : L) - F.embedding (c i)) * F.embedding y ^ i ∈ nonzeroDegrees F :=
    Submodule.sum_mem _ fun i _ => mul_mem_nonzeroDegrees F (hcN i) (hpow i)
  set z : K := y ^ n + ∑ i ∈ Finset.range n, c i * y ^ i with hz
  have hsplit : F.embedding z = -∑ i ∈ Finset.range n, ((p.coeff i : L) - F.embedding (c i)) * F.embedding y ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← key, hz]
    simp only [map_add, map_sum, map_mul, map_pow, sub_mul, Finset.sum_sub_distrib]
    ring
  have hz0 : z = 0 := by
    have h1 : F.embedding z ∈ nonzeroDegrees F := by
      rw [hsplit]
      exact Submodule.neg_mem _ hN
    have h2 := eq_zero_of_mem_nonzeroDegrees F (map_mem_deg_zero F z) h1
    simpa using h2
  refine ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (⟨c i, hcA i⟩ : A.comap F.embedding) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  rw [← hz0, hz]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => c i * y ^ i) n

end Desingularization.WeakFactorization.InvariantCharts
