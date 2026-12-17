import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.WeakFactorization.CobordismExistence.TorusStableChainsAndFrames
import Desingularization.SemistableReduction.SeriesFamilies.LargestHomogeneousLocalization
import Desingularization.SemistableReduction.SeriesFamilies.AdjoinVarsPolynomial
import Desingularization.SemistableReduction.SeriesFamilies.CubeCenterDomination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def adjoinParameter (i : K →ₐ[k] L) (A : Subalgebra k K) (ν : L) : Subalgebra k L :=
  Algebra.adjoin k ((A.map i : Set L) ∪ {ν})

theorem map_le_adjoinParameter (i : K →ₐ[k] L) (A : Subalgebra k K) (ν : L) : A.map i ≤ adjoinParameter i A ν := by
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem map_mem_adjoinParameter (i : K →ₐ[k] L) {A : Subalgebra k K} (ν : L) {a : K} (ha : a ∈ A) : i a ∈ adjoinParameter i A ν := by
  exact map_le_adjoinParameter i A ν (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)

theorem parameter_mem_adjoinParameter (i : K →ₐ[k] L) (A : Subalgebra k K) (ν : L) : ν ∈ adjoinParameter i A ν := by
  exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton ν))

theorem adjoinParameter_mono (i : K →ₐ[k] L) {A B : Subalgebra k K} (h : A ≤ B) (ν : L) : adjoinParameter i A ν ≤ adjoinParameter i B ν := by
  refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_)
  exact SetLike.coe_subset_coe.mpr (Subalgebra.map_mono h)

theorem exists_polynomial_of_mem_adjoinParameter (i : K →ₐ[k] L) (A : Subalgebra k K) (ν : L) {x : L} (hx : x ∈ adjoinParameter i A ν) :
    ∃ q : Polynomial A, x = q.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν := by
  unfold adjoinParameter at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hx
      exact ⟨Polynomial.C ⟨a, ha⟩, by simp⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨Polynomial.X, by simp⟩
  | algebraMap r =>
    exact ⟨Polynomial.C (algebraMap k A r), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, by simp⟩

theorem polynomial_eval₂_eq_sum (i : K →ₐ[k] L) (A : Subalgebra k K) (ν : L) (q : Polynomial A) :
    q.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν =
      ∑ n ∈ Finset.range (q.natDegree + 1), i (q.coeff n : K) * ν ^ n := by
  rw [Polynomial.eval₂_eq_sum_range]
  rfl

private theorem eq_zero_of_eval₂_eq_zero_aux (i : K →ₐ[k] L) {ν : L} (ht : Transcendental i.fieldRange ν)
    (p : Polynomial K) (hp : p.eval₂ (i : K →+* L) ν = 0) : p = 0 := by
  let g : K →+* i.fieldRange :=
    (i : K →+* L).codRestrict i.fieldRange (fun x => AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  have hg : Function.Injective g := g.injective
  by_contra hp0
  apply ht
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff hg).mpr hp0, ?_⟩
  have hcomp : (algebraMap i.fieldRange L).comp g = (i : K →+* L) := by
    ext x
    rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  exact hp

theorem coeff_eq_sum_of_monomial_eq (i : K →ₐ[k] L) {ν : L} (ht : Transcendental i.fieldRange ν) {β : Type*} (s : Finset β)
    (d : β → ℕ) (e : β → K) (w : ℤ) (c : K) (h : i c * ν ^ w = ∑ b ∈ s, i (e b) * ν ^ (d b)) :
    c = ∑ b ∈ s with (d b : ℤ) = w, e b := by
  have hν : ν ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  set M : ℕ := w.natAbs with hM
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = w + M := ⟨(w + M).toNat, Int.toNat_of_nonneg (by omega)⟩
  let P : Polynomial K := Polynomial.C c * Polynomial.X ^ m -
    ∑ b ∈ s, Polynomial.C (e b) * Polynomial.X ^ (d b + M)
  have hP : P.eval₂ (i : K →+* L) ν = 0 := by
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, RingHom.coe_coe]
    rw [sub_eq_zero]
    have h1 : ν ^ m = ν ^ w * ν ^ M := by
      rw [← zpow_natCast, hm, zpow_add₀ hν, zpow_natCast]
    rw [h1, ← mul_assoc, h, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [pow_add, mul_assoc]
  have hP0 := eq_zero_of_eval₂_eq_zero_aux i ht P hP
  have hc := congrArg (fun p => Polynomial.coeff p m) hP0
  simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero, if_true] at hc
  rw [sub_eq_zero] at hc
  rw [hc, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b _ => if_congr ?_ rfl rfl)
  omega

theorem coeff_mem_of_monomial_mem_adjoinParameter (i : K →ₐ[k] L) (A : Subalgebra k K) {ν : L} (ht : Transcendental i.fieldRange ν) {x : L}
    (hx : x ∈ adjoinParameter i A ν) {w : ℤ} {c : K} (hc : x = i c * ν ^ w) : c ∈ A ∧ (c ≠ 0 → 0 ≤ w) := by
  obtain ⟨q, hq⟩ := exists_polynomial_of_mem_adjoinParameter i A ν hx
  rw [polynomial_eval₂_eq_sum] at hq
  have key := coeff_eq_sum_of_monomial_eq i ht (Finset.range (q.natDegree + 1)) (fun n => n)
    (fun n => (q.coeff n : K)) w c (hc.symm.trans hq)
  refine ⟨?_, fun hc0 => ?_⟩
  · rw [key]
    exact Subalgebra.sum_mem _ (fun n _ => (q.coeff n).2)
  · by_contra hw
    apply hc0
    rw [key]
    refine Finset.sum_eq_zero (fun n hn => ?_)
    rw [Finset.mem_filter] at hn
    exact absurd hn.2 (by omega)

theorem coeff_mem_span_of_monomial_mem_span (i : K →ₐ[k] L) (A : Subalgebra k K) {ν : L} (ht : Transcendental i.fieldRange ν)
    {S : Set L} (σ : L → K) (n : L → ℕ) (hS : ∀ s ∈ S, σ s ∈ A ∧ s = i (σ s) * ν ^ (n s))
    {g : K} {a : ℕ} (hg : i g * ν ^ a ∈ _root_.Desingularization.LogRegularModels.spanIn (adjoinParameter i A ν) S) :
    g ∈ _root_.Desingularization.LogRegularModels.spanIn A (σ '' {s | s ∈ S ∧ n s ≤ a}) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hg ⊢
  rw [SetLike.mem_coe] at hg ⊢
  obtain ⟨N, f, t, hft⟩ := Submodule.mem_span_set'.mp hg
  choose q hq using fun j => exists_polynomial_of_mem_adjoinParameter i A ν (f j).2
  have key := coeff_eq_sum_of_monomial_eq i ht (β := Σ _ : Fin N, ℕ)
    (Finset.univ.sigma fun j => Finset.range ((q j).natDegree + 1))
    (fun p => p.2 + n (t p.1)) (fun p => ((q p.1).coeff p.2 : K) * σ (t p.1)) (a : ℤ) g ?_
  · rw [key]
    refine Submodule.sum_mem _ (fun p hp => ?_)
    rw [Finset.mem_filter] at hp
    have hmem : σ (t p.1) ∈ σ '' {s | s ∈ S ∧ n s ≤ a} :=
      ⟨t p.1, ⟨(t p.1).2, by have := hp.2; omega⟩, rfl⟩
    have := Submodule.smul_mem (Submodule.span A (σ '' {s | s ∈ S ∧ n s ≤ a}))
      ((q p.1).coeff p.2) (Submodule.subset_span hmem)
    rwa [Subalgebra.smul_def] at this
  · rw [zpow_natCast, ← hft, Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Subalgebra.smul_def, hq j, polynomial_eval₂_eq_sum, smul_eq_mul, Finset.sum_mul]
    obtain ⟨_, hts⟩ := hS _ (t j).2
    refine Finset.sum_congr rfl (fun m _ => ?_)
    conv_lhs => rw [hts]
    rw [map_mul, pow_add]
    ring

end Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
