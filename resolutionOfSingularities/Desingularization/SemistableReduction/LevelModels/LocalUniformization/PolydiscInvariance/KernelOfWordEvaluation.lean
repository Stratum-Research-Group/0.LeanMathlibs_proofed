import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeparablyGeneratedInvariants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def monomialValue {e : ℕ} (v : Fin e → K) (n : Fin e →₀ ℕ) : K := ∏ a, v a ^ n a

noncomputable def kerEvalWord {e : ℕ} (v : Fin e → K) (l : List (LocalPresentation vk K)) : Ideal (MvPolynomial (Fin e) K) :=
  RingHom.ker (MvPolynomial.aeval (fun a => (expansionOfList l).τ (v a)) :
    MvPolynomial (Fin e) K →ₐ[K] MvPowerSeries (expansionOfList l).σ K).toRingHom

theorem aeval_expansionOfList_eq_sum (hA : CoeffSpanProperties vk) {e : ℕ} (v : Fin e → K) (l : List (LocalPresentation vk K))
    (F : MvPolynomial (Fin e) K) :
    MvPolynomial.aeval (fun a => (expansionOfList l).τ (v a)) F =
      ∑ n ∈ F.support, C (F.coeff n) * (expansionOfList l).τ (monomialValue v n) := by
  obtain ⟨τ', hτ', -⟩ := hA.word_hom l
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [monomialValue, ← hτ', map_prod]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  simp only [← hτ', map_pow]

theorem mem_kerEvalWord_iff (hA : CoeffSpanProperties vk) {e : ℕ} (v : Fin e → K) (l : List (LocalPresentation vk K))
    (F : MvPolynomial (Fin e) K) :
    F ∈ kerEvalWord v l ↔ ∀ d, ∑ n ∈ F.support, F.coeff n * coeff d ((expansionOfList l).τ (monomialValue v n)) = 0 := by
  rw [kerEvalWord, RingHom.mem_ker]
  change MvPolynomial.aeval (fun a => (expansionOfList l).τ (v a)) F = 0 ↔ _
  rw [aeval_expansionOfList_eq_sum hA]
  constructor
  · intro h d
    have := congrArg (coeff d) h
    simpa [map_sum, coeff_C_mul] using this
  · intro h
    ext d
    simpa [map_sum, coeff_C_mul] using h d

theorem coeff_expansionOfList_cons_of_zero (p : LocalPresentation vk K) (l : List (LocalPresentation vk K)) (f : K) (d : (expansionOfList l).σ →₀ ℕ) :
    coeff ((Finsupp.sumFinsuppEquivProdFinsupp).symm (0, d)) ((expansionOfList (p :: l)).τ f) =
      coeff d ((expansionOfList l).τ f) := by
  rw [← coeff_expansion_coeff_eq_coeff_cons, coeff_zero_eq_constantCoeff_apply, p.id0]

theorem kerEvalWord_cons_le (hA : CoeffSpanProperties vk) {e : ℕ} (v : Fin e → K) (p : LocalPresentation vk K) (l : List (LocalPresentation vk K)) :
    kerEvalWord v (p :: l) ≤ kerEvalWord v l := by
  intro F hF
  rw [mem_kerEvalWord_iff hA] at hF ⊢
  intro d
  have := hF (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d))
  rw [← this]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  exact congrArg _ (coeff_expansionOfList_cons_of_zero p l (monomialValue v n) d).symm

theorem kerEvalWord_append_le (hA : CoeffSpanProperties vk) {e : ℕ} (v : Fin e → K) (l' l : List (LocalPresentation vk K)) :
    kerEvalWord v (l' ++ l) ≤ kerEvalWord v l := by
  induction l' with
  | nil => exact le_rfl
  | cons p l' ih => exact (kerEvalWord_cons_le hA v p (l' ++ l)).trans ih

theorem kerEvalWord_isPrime {e : ℕ} (v : Fin e → K) (l : List (LocalPresentation vk K)) : (kerEvalWord v l).IsPrime := by
  have : IsDomain (MvPowerSeries (expansionOfList l).σ K) := NoZeroDivisors.to_isDomain _
  exact RingHom.ker_isPrime _

theorem exists_list_algebraicIndependent_expansionOfList (hA : CoeffSpanProperties vk) (P : List (LocalPresentation vk K)) {e : ℕ} (v : Fin e → K)
    (hv : AlgebraicIndependent (invariantField P) v) :
    ∃ l : List (LocalPresentation vk K), (∀ p ∈ l, p ∈ P) ∧ AlgebraicIndependent K (fun a => (expansionOfList l).τ (v a)) := by
  classical
  let h : List (LocalPresentation vk K) → ℕ∞ := fun l => (kerEvalWord v l).height
  have hne : (wordsIn P).Nonempty := ⟨[], nil_mem_wordsIn P⟩
  set l0 := Function.argminOn h (wordsIn P) hne
  have hl0 : l0 ∈ wordsIn P := Function.argminOn_mem _ _ _
  have hmin : ∀ l ∈ wordsIn P, h l0 ≤ h l := fun l hl => Function.argminOn_le _ _ hl
  have heq : ∀ l' ∈ wordsIn P, kerEvalWord v (l' ++ l0) = kerEvalWord v l0 := by
    intro l' hl'
    have := kerEvalWord_isPrime v (l' ++ l0)
    apply Ideal.eq_of_le_of_height_le (kerEvalWord v (l' ++ l0)) (kerEvalWord_append_le hA v l' l0)
    apply hmin
    intro q hq
    rcases List.mem_append.1 hq with h1 | h1
    · exact hl' q h1
    · exact hl0 q h1
  refine ⟨l0, hl0, ?_⟩
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro F hF
  have hFJ : F ∈ kerEvalWord v l0 := hF
  by_contra hF0
  let x : F.support → K := fun n => monomialValue v n
  let W : Set (List (LocalPresentation vk K)) := {l | ∃ l' ∈ wordsIn P, l = l' ++ l0}
  have hW : ∀ p ∈ P, ∀ l ∈ W, p :: l ∈ W := by
    rintro p hp _ ⟨l', hl', rfl⟩
    exact ⟨p :: l', cons_mem_wordsIn P p hp l' hl', rfl⟩
  have hl0W : l0 ∈ W := ⟨[], nil_mem_wordsIn P, rfl⟩
  have key := eq_zero_of_sum_mul_coeffVectors_eq_zero (ι := F.support) P W hW hl0W x (by
    intro c hc h0
    let G : MvPolynomial (Fin e) (invariantField P) :=
      ∑ n : F.support, MvPolynomial.monomial (n : Fin e →₀ ℕ) (⟨c n, hc n⟩ : invariantField P)
    have hG : MvPolynomial.aeval v G = 0 := by
      simp only [G, map_sum, MvPolynomial.aeval_monomial]
      rw [← h0]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [x, monomialValue, Finsupp.prod_fintype]
    have hG0 : G = 0 := hv (hG.trans (map_zero _).symm)
    funext n
    have := congrArg (MvPolynomial.coeff n) hG0
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Subtype.val_inj,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, MvPolynomial.coeff_zero_apply] at this
    exact congrArg Subtype.val this) (fun n => F.coeff n) (by
    rintro g ⟨l, ⟨l', hl', rfl⟩, d, rfl⟩
    have h1 : F ∈ kerEvalWord v (l' ++ l0) := by rw [heq l' hl']; exact hFJ
    rw [mem_kerEvalWord_iff hA] at h1
    rw [← h1 d]
    exact Finset.sum_coe_sort F.support
      (fun n => MvPolynomial.coeff n F * coeff d ((expansionOfList (l' ++ l0)).τ (monomialValue v n))))
  obtain ⟨n, hn⟩ : F.support.Nonempty := MvPolynomial.support_nonempty.2 hF0
  exact (MvPolynomial.mem_support_iff.1 hn) (congrFun key ⟨n, hn⟩)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
