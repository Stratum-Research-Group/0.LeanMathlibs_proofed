import Foliation.AllRanks.Global.Stages.TangentBasisLocalToGlobal
import Foliation.AllRanks.Global.Stages.PresentationsExist

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_TB_of_mem_foliationLogDerivationExtensions (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (A : Subalgebra k E) (θ : Derivation k E E) (h : θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F A (idealOnChart K X π A)) :
    θ ∈ foliationLogTangent K F X π A := by
  obtain ⟨hF, hC, hP⟩ := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F A _ θ).1 h
  refine ⟨hF, hC, fun f hf => ?_⟩
  exact (mem_spanIn_idealOnChart_iff K X π A _).1 (hP f hf.1 ((mem_spanIn_idealOnChart_iff K X π A f).2 hf))

theorem mem_foliationLogDerivationExtensions_of_mem_TB (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (A : Subalgebra k E) (θ : Derivation k E E) (h : θ ∈ foliationLogTangent K F X π A) :
    θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F A (idealOnChart K X π A) := by
  obtain ⟨hF, hC, hP⟩ := h
  refine (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F A _ θ).2 ⟨hF, hC, fun x _ hxP => ?_⟩
  exact (mem_spanIn_idealOnChart_iff K X π A _).2 (hP x ((mem_spanIn_idealOnChart_iff K X π A x).1 hxP))

theorem rank_eq_finrank_foliation [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (A : Subalgebra k E) (hfg : A.FG)
    (hnorm : ∀ x ∈ InvariantIdeals.fractionFieldIn A, IsIntegral A x → x ∈ A) (hKA : K ≤ InvariantIdeals.fractionFieldIn A)
    (hPA : idealOnChart K X π A ⊆ A) (hPG1 : InvariantIdeals.LogDerivationsFreeOfRank K F A (idealOnChart K X π A))
    {ρ : ℕ} (θ : Fin ρ → Derivation k E E) (hθ : ∀ a, θ a ∈ foliationLogTangent K F X π A)
    (hspan : ∀ θ' ∈ foliationLogTangent K F X π A, ∃ f : Fin ρ → A, ∀ x ∈ A, θ' x = ∑ a, (f a : E) * θ a x)
    (hind : ∀ c : Fin ρ → A, (∀ x ∈ A, ∑ a, (c a : E) * θ a x = 0) → c = 0) :
    ρ = Module.finrank K F := by
  classical
  obtain ⟨ξ, hξT, hξind, hcomb, -, -⟩ :=
    exists_foliationLogDerivationExtensions_basis K hK F A (idealOnChart K X π A) hfg hnorm hKA hPA hPG1
  have hα : ∀ a, ∃ c : Fin (Module.finrank K F) → A, θ a = ∑ j, (c j : E) • ξ j :=
    fun a => hcomb _ (mem_foliationLogDerivationExtensions_of_mem_TB K F X π A _ (hθ a))
  choose α hα using hα
  have hβ : ∀ j, ∃ c : Fin ρ → A, ∀ x ∈ A, ξ j x = ∑ a, (c a : E) * θ a x :=
    fun j => hspan _ (mem_TB_of_mem_foliationLogDerivationExtensions K F X π A _ (hξT j))
  choose β hβ using hβ
  have hξeq : ∀ j, ξ j = ∑ a, (β j a : E) • θ a := by
    intro j
    refine InvariantIdeals.derivation_ext_of_agree_on_chart K hK A hKA _ _ (fun x hx => ?_)
    rw [hβ j x hx, InvariantIdeals.derivation_finsetSum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
  have hBA : ∀ j l, (∑ a, β j a * α a l : A) = if j = l then 1 else 0 := by
    intro j
    have h1 : ξ j = ∑ l, ((∑ a, β j a * α a l : A) : E) • ξ l := by
      rw [hξeq j]
      conv_lhs => arg 2; ext a; rw [hα a]
      rw [derivation_sum_smul_sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      push_cast
      rfl
    have h2 : ξ j = ∑ l, (((if j = l then 1 else 0 : A)) : E) • ξ l := by
      rw [Finset.sum_eq_single j]
      · simp only [if_true, Subalgebra.coe_one, one_smul]
      · intro b _ hb
        simp only [if_neg (Ne.symm hb), Subalgebra.coe_zero, zero_smul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have h3 := derivation_coeffs_eq_of_linearIndependent hξind (h1.symm.trans h2)
    intro l
    exact Subtype.ext (congrFun h3 l)
  have hAB : ∀ a b, (∑ j, α a j * β j b : A) = if a = b then 1 else 0 := by
    intro a
    have key : ∀ x ∈ A, ∑ b, (((∑ j, α a j * β j b : A) - (if a = b then 1 else 0 : A) : A) : E) * θ b x = 0 := by
      intro x hx
      have e1 : θ a x = ∑ b, ((∑ j, α a j * β j b : A) : E) * θ b x := by
        rw [hα a, InvariantIdeals.derivation_finsetSum_apply]
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp only [hβ _ x hx, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : θ a x = ∑ b, (((if a = b then 1 else 0 : A)) : E) * θ b x := by
        rw [Finset.sum_eq_single a]
        · simp only [if_true, Subalgebra.coe_one, one_mul]
        · intro b _ hb
          simp only [if_neg (Ne.symm hb), Subalgebra.coe_zero, zero_mul]
        · exact fun h => (h (Finset.mem_univ _)).elim
      simp only [Subalgebra.coe_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← e1, ← e2, sub_self]
    have := hind _ key
    intro b
    have hb := congrFun this b
    exact sub_eq_zero.mp hb
  let α' : Matrix (Fin ρ) (Fin (Module.finrank K F)) A := Matrix.of α
  let β' : Matrix (Fin (Module.finrank K F)) (Fin ρ) A := Matrix.of β
  have h1 : α' * β' = 1 := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, α', β', Matrix.of_apply, Matrix.one_apply]
    exact hAB a b
  have h2 : β' * α' = 1 := by
    refine Matrix.ext fun j l => ?_
    simp only [Matrix.mul_apply, α', β', Matrix.of_apply, Matrix.one_apply]
    exact hBA j l
  let e : (Fin (Module.finrank K F) → A) ≃ₗ[A] (Fin ρ → A) :=
    LinearEquiv.ofLinear (Matrix.toLin' α') (Matrix.toLin' β')
      (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
  have := e.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at this
  exact this.symm

end Foliation.AllRanks.Global.Stages
