import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ExtensionIntegers
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

def basis {σ : Type*} (V : Submodule E (MvPolynomial σ E)) : Prop :=
  ∃ (d : ℕ) (G : Fin d → MvPolynomial σ E) (β : Fin d → σ →₀ ℕ),
    (∀ s, G s ∈ V) ∧ (∀ s α, ‖coeff α (G s)‖ ≤ 1) ∧
    (∀ s s', coeff (β s') (G s) = if s = s' then 1 else 0) ∧
    ∀ Q ∈ V, Q = ∑ s, coeff (β s) Q • G s

lemma reduced_basis_bot {σ : Type*} : basis (⊥ : Submodule E (MvPolynomial σ E)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0,
    fun Q hQ => by rw [Submodule.mem_bot] at hQ; simp [hQ]⟩

theorem exists_reduced_basis {σ : Type*} : ∀ (n : ℕ) (V : Submodule E (MvPolynomial σ E)),
    FiniteDimensional E V → Module.finrank E V ≤ n → basis V := by
  intro n
  induction n with
  | zero =>
    intro V _ h
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)
    subst hbot
    exact reduced_basis_bot
  | succ n ih =>
    intro V hV hn
    by_cases hb : V = ⊥
    · subst hb
      exact reduced_basis_bot
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hsupp : v.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
    obtain ⟨β, hβ, hmax⟩ := Finset.exists_max_image v.support (fun α => ‖coeff α v‖) hsupp
    have hc0 : coeff β v ≠ 0 := (MvPolynomial.mem_support_iff).1 hβ
    set c := coeff β v with hc
    let v₀ := c⁻¹ • v
    have hv₀V : v₀ ∈ V := V.smul_mem _ hvV
    have hv₀β : coeff β v₀ = 1 := by simp [v₀, AddMonoidAlgebra.coeff_smul_apply, ← hc, inv_mul_cancel₀ hc0]
    have hv₀le : ∀ α, ‖coeff α v₀‖ ≤ 1 := by
      intro α
      simp only [v₀, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul, norm_inv]
      by_cases hα : α ∈ v.support
      · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
        rw [inv_mul_le_iff₀ hpos, mul_one]
        exact hmax α hα
      · rw [MvPolynomial.notMem_support_iff.1 hα]
        simp
    let V' : Submodule E (MvPolynomial σ E) := V ⊓ LinearMap.ker (MvPolynomial.lcoeff E β)
    have hlt : V' < V := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have hmem : v₀ ∈ V' := h ▸ hv₀V
      have hk := (Submodule.mem_inf.1 hmem).2
      rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, hv₀β] at hk
      exact one_ne_zero hk
    have hV' : FiniteDimensional E V' := Submodule.finiteDimensional_of_le inf_le_left
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨d, G, β', hGV, hGle, hGp, hGsp⟩ := ih V' hV' (by omega)
    have hGβ : ∀ s, coeff β (G s) = 0 := fun s => by
      have hk := (Submodule.mem_inf.1 (hGV s)).2
      rwa [LinearMap.mem_ker, MvPolynomial.lcoeff_apply] at hk
    let v₁ := v₀ - ∑ s, coeff (β' s) v₀ • G s
    have hv₁V : v₁ ∈ V := V.sub_mem hv₀V (V.sum_mem fun s _ =>
      V.smul_mem _ (Submodule.mem_inf.1 (hGV s)).1)
    have hcoef : ∀ α, coeff α v₁ = coeff α v₀ - ∑ s, coeff (β' s) v₀ * coeff α (G s) := by
      intro α
      simp [v₁, coeff_sum, AddMonoidAlgebra.coeff_smul_apply]
    have hv₁β : coeff β v₁ = 1 := by
      rw [hcoef]
      simp [hGβ, hv₀β]
    have hv₁β' : ∀ t, coeff (β' t) v₁ = 0 := by
      intro t
      rw [hcoef]
      simp [hGp]
    have hv₁le : ∀ α, ‖coeff α v₁‖ ≤ 1 := by
      intro α
      rw [hcoef, sub_eq_add_neg]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hv₀le α) ?_)
      rw [norm_neg]
      refine norm_sum_le_one _ _ fun s _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ (hv₀le _) (norm_nonneg _) (hGle s α)
    refine ⟨d + 1, Fin.cons v₁ G, Fin.cons β β', ?_, ?_, ?_, ?_⟩
    · intro s
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hv₁V
      · simpa using (Submodule.mem_inf.1 (hGV s)).1
    · intro s α
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hv₁le α
      · simpa using hGle s α
    · intro s s'
      refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun s' => ?_) s'
      · simp [hv₁β]
      · simp [hv₁β', (Fin.succ_ne_zero s').symm]
      · simp [hGβ, Fin.succ_ne_zero s]
      · simp [hGp, Fin.succ_inj]
    · intro Q hQ
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      set q := coeff β Q
      have hQ' : Q - q • v₁ ∈ V' := by
        refine Submodule.mem_inf.2 ⟨V.sub_mem hQ (V.smul_mem _ hv₁V), ?_⟩
        rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_smul_apply, hv₁β]
        simp [q]
      have hsp := hGsp _ hQ'
      have e2 : ∀ s, coeff (β' s) (Q - q • v₁) = coeff (β' s) Q := fun s => by
        simp [AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_smul_apply, hv₁β']
      simp only [e2] at hsp
      rw [← hsp]
      abel
end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension
