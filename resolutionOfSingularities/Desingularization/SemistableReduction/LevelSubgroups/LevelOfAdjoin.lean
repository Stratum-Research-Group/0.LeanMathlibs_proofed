import Desingularization.SemistableReduction.LevelSubgroups.TruncatedExponentialInjective
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

lemma exists_linearMap_single_of_independent_mod {V : Type*} [AddCommGroup V] [Module κ V] (V₀ : Submodule κ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V) (h : ∀ c : ι → κ, ∑ j, c j • v j ∈ V₀ → c = 0) :
    ∃ Pr : V →ₗ[κ] (ι → κ), (∀ j, Pr (v j) = Pi.single j 1) ∧ ∀ x ∈ V₀, Pr x = 0 := by
  classical
  have hli : LinearIndependent κ (V₀.mkQ ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := h c (by
      have h0 : V₀.mkQ (∑ j, c j • v j) = 0 := by simpa [map_sum, map_smul] using hc
      exact (Submodule.Quotient.mk_eq_zero V₀).mp h0)
    exact congrFun this
  let bs := Module.Basis.span hli
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (bs.equivFun.toLinearMap)
  refine ⟨g.comp V₀.mkQ, fun j => ?_, fun x hx => by simp [(Submodule.Quotient.mk_eq_zero V₀).mpr hx]⟩
  have e : V₀.mkQ (v j) = ((bs j : Submodule.span κ (Set.range (V₀.mkQ ∘ v))) : V ⧸ V₀) := by
    rw [Module.Basis.span_apply]; rfl
  rw [LinearMap.comp_apply, e]
  have := congrArg (fun F => F (bs j)) hg
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this]
  simp [Finsupp.single_eq_pi_single]

lemma isOfLevel_zero_pow_char_of_mem_adjoin [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ))
    (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hS : ∀ x ∈ S, IsOfLevel 0 x ∧ ∃ c : κ, (∀ a, x a a = c) ∧ x ^ p = c ^ p • 1)
    {y : Matrix (Fin M) (Fin M) κ} (hy : y ∈ Algebra.adjoin κ S) :
    IsOfLevel 0 y ∧ ∃ c : κ, (∀ a, y a a = c) ∧ y ^ p = c ^ p • 1 := by
  have hcomm : ∀ y ∈ Algebra.adjoin κ S, ∀ z ∈ Algebra.adjoin κ S, Commute y z := by
    intro y hy z hz
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz fun b hb => ?_
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun b' hb' => hSc b hb b' hb').symm
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    refine ⟨?_, r, fun a => by simp [Algebra.algebraMap_eq_smul_one], ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]; exact one_isOfLevel_zero.smul r
    · rw [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]
  | add x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨hx0.add hz0, c + d, fun a => by simp [hc a, hd a], ?_⟩
    rw [add_pow_char_of_commute p (hcomm x hx z hz), hcp, hdp, add_pow_char, add_smul]
  | mul x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨by simpa using hx0.mul hz0, c * d, fun a => by rw [mul_apply_self_of_isOfLevel_zero hx0 hz0, hc a, hd a], ?_⟩
    rw [(hcomm x hx z hz).mul_pow, hcp, hdp, smul_mul_smul, one_mul, mul_pow]

end Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
