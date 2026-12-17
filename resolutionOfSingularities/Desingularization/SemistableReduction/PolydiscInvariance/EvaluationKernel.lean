import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PolydiscInvariance.SeparablyGeneratedInvariants
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsSeparatingInvariantCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def monomial {e : ℕ} (v : Fin e → K) (n : Fin e →₀ ℕ) : K := ∏ a, v a ^ n a

noncomputable def evalKernel {e : ℕ} (v : Fin e → K) (l : List (LocalPresentation k K)) : Ideal (MvPolynomial (Fin e) K) :=
  RingHom.ker (MvPolynomial.aeval (fun a => (composeList l).τ (v a)) :
    MvPolynomial (Fin e) K →ₐ[K] MvPowerSeries (composeList l).σ K).toRingHom

theorem aeval_composeList_expand_eq_sum_monomial (hA : CoeffSpanProperties k) {e : ℕ} (v : Fin e → K) (l : List (LocalPresentation k K))
    (F : MvPolynomial (Fin e) K) :
    MvPolynomial.aeval (fun a => (composeList l).τ (v a)) F =
      ∑ n ∈ F.support, C (F.coeff n) * (composeList l).τ (monomial v n) := by
  obtain ⟨τ', hτ', -⟩ := hA.word_hom l
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [monomial, ← hτ', map_prod]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  simp only [← hτ', map_pow]

theorem mem_evalKernel_iff (hA : CoeffSpanProperties k) {e : ℕ} (v : Fin e → K) (l : List (LocalPresentation k K))
    (F : MvPolynomial (Fin e) K) :
    F ∈ evalKernel v l ↔ ∀ d, ∑ n ∈ F.support, F.coeff n * coeff d ((composeList l).τ (monomial v n)) = 0 := by
  rw [evalKernel, RingHom.mem_ker]
  change MvPolynomial.aeval (fun a => (composeList l).τ (v a)) F = 0 ↔ _
  rw [aeval_composeList_expand_eq_sum_monomial hA]
  constructor
  · intro h d
    have := congrArg (coeff d) h
    simpa [map_sum, coeff_C_mul] using this
  · intro h
    ext d
    simpa [map_sum, coeff_C_mul] using h d

theorem coeff_composeList_cons_expand_zero (p : LocalPresentation k K) (l : List (LocalPresentation k K)) (f : K) (d : (composeList l).σ →₀ ℕ) :
    coeff ((Finsupp.sumFinsuppEquivProdFinsupp).symm (0, d)) ((composeList (p :: l)).τ f) =
      coeff d ((composeList l).τ f) := by
  rw [← coeff_expand_coeff_composeList_cons, coeff_zero_eq_constantCoeff_apply, p.id0]

theorem evalKernel_cons_le (hA : CoeffSpanProperties k) {e : ℕ} (v : Fin e → K) (p : LocalPresentation k K) (l : List (LocalPresentation k K)) :
    evalKernel v (p :: l) ≤ evalKernel v l := by
  intro F hF
  rw [mem_evalKernel_iff hA] at hF ⊢
  intro d
  have := hF (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d))
  rw [← this]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  exact congrArg _ (coeff_composeList_cons_expand_zero p l (monomial v n) d).symm

theorem evalKernel_append_le (hA : CoeffSpanProperties k) {e : ℕ} (v : Fin e → K) (l' l : List (LocalPresentation k K)) :
    evalKernel v (l' ++ l) ≤ evalKernel v l := by
  induction l' with
  | nil => exact le_rfl
  | cons p l' ih => exact (evalKernel_cons_le hA v p (l' ++ l)).trans ih

theorem evalKernel_isPrime {e : ℕ} (v : Fin e → K) (l : List (LocalPresentation k K)) : (evalKernel v l).IsPrime := by
  have : IsDomain (MvPowerSeries (composeList l).σ K) := NoZeroDivisors.to_isDomain _
  exact RingHom.ker_isPrime _

theorem exists_composeList_algebraicIndependent (hA : CoeffSpanProperties k) (P : List (LocalPresentation k K)) {e : ℕ} (v : Fin e → K)
    (hv : AlgebraicIndependent (invariantField P) v) :
    ∃ l : List (LocalPresentation k K), (∀ p ∈ l, p ∈ P) ∧ AlgebraicIndependent K (fun a => (composeList l).τ (v a)) := by
  classical
  let h : List (LocalPresentation k K) → ℕ∞ := fun l => (evalKernel v l).height
  have hne : (wordsOver P).Nonempty := ⟨[], nil_mem_wordsOver P⟩
  set l0 := Function.argminOn h (wordsOver P) hne
  have hl0 : l0 ∈ wordsOver P := Function.argminOn_mem _ _ _
  have hmin : ∀ l ∈ wordsOver P, h l0 ≤ h l := fun l hl => Function.argminOn_le _ _ hl
  have heq : ∀ l' ∈ wordsOver P, evalKernel v (l' ++ l0) = evalKernel v l0 := by
    intro l' hl'
    have := evalKernel_isPrime v (l' ++ l0)
    apply Ideal.eq_of_le_of_height_le (evalKernel v (l' ++ l0)) (evalKernel_append_le hA v l' l0)
    apply hmin
    intro q hq
    rcases List.mem_append.1 hq with h1 | h1
    · exact hl' q h1
    · exact hl0 q h1
  refine ⟨l0, hl0, ?_⟩
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro F hF
  have hFJ : F ∈ evalKernel v l0 := hF
  by_contra hF0
  let x : F.support → K := fun n => monomial v n
  let W : Set (List (LocalPresentation k K)) := {l | ∃ l' ∈ wordsOver P, l = l' ++ l0}
  have hW : ∀ p ∈ P, ∀ l ∈ W, p :: l ∈ W := by
    rintro p hp _ ⟨l', hl', rfl⟩
    exact ⟨p :: l', cons_mem_wordsOver P p hp l' hl', rfl⟩
  have hl0W : l0 ∈ W := ⟨[], nil_mem_wordsOver P, rfl⟩
  have key := eq_zero_of_sum_mul_coeffVectors_eq_zero (ι := F.support) P W hW hl0W x (by
    intro c hc h0
    let G : MvPolynomial (Fin e) (invariantField P) :=
      ∑ n : F.support, MvPolynomial.monomial (n : Fin e →₀ ℕ) (⟨c n, hc n⟩ : invariantField P)
    have hG : MvPolynomial.aeval v G = 0 := by
      simp only [G, map_sum, MvPolynomial.aeval_monomial]
      rw [← h0]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [x, monomial, Finsupp.prod_fintype]
    have hG0 : G = 0 := hv (hG.trans (map_zero _).symm)
    funext n
    have := congrArg (MvPolynomial.coeff n) hG0
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Subtype.val_inj,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, MvPolynomial.coeff_zero_apply] at this
    exact congrArg Subtype.val this) (fun n => F.coeff n) (by
    rintro g ⟨l, ⟨l', hl', rfl⟩, d, rfl⟩
    have h1 : F ∈ evalKernel v (l' ++ l0) := by rw [heq l' hl']; exact hFJ
    rw [mem_evalKernel_iff hA] at h1
    rw [← h1 d]
    exact Finset.sum_coe_sort F.support
      (fun n => MvPolynomial.coeff n F * coeff d ((composeList (l' ++ l0)).τ (monomial v n))))
  obtain ⟨n, hn⟩ : F.support.Nonempty := MvPolynomial.support_nonempty.2 hF0
  exact (MvPolynomial.mem_support_iff.1 hn) (congrFun key ⟨n, hn⟩)

end Desingularization.SemistableReduction.CubeTranslations.ExistsSeparatingInvariantCoordinates
