import Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomials
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {s : ℕ}

def VariableOccurs (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (l : Fin s) : Prop := ∃ i ≤ d l, α l i ≠ 0

lemma sum_eq_sum_equivFin_of_support_subset {M : Type*} [AddCommMonoid M] (S : Finset (Fin s)) (g : Fin s → M)
    (hg : ∀ l, l ∉ S → g l = 0) : ∑ l, g l = ∑ l' : Fin S.card, g (S.equivFin.symm l') := by
  rw [Equiv.sum_comp S.equivFin.symm (fun x => g x), Finset.sum_coe_sort S g]
  exact (Finset.sum_subset (Finset.subset_univ S) (fun l _ h => hg l h)).symm

lemma hasAnisotropicNormalForm_of_anisotropic (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (hnz : ∃ l, VariableOccurs d α l)
    (hAn : ∀ x : Fin s → κ, (∀ l, ¬ VariableOccurs d α l → x l = 0) →
      ∑ l, α l (d l) * x l ^ p ^ d l = 0 → x = 0) :
    HasAnisotropicNormalForm p (additivePolyEval p d α (X : Fin s → MvPolynomial (Fin s) κ)) := by
  classical
  set S := Finset.univ.filter (VariableOccurs d α) with hS
  have hmem : ∀ l, l ∈ S ↔ VariableOccurs d α l := fun l => by simp [hS]
  set r := S.card
  have hr : r ≤ s := by
    have := Finset.card_le_univ S; simpa using this
  set e := s - r
  have hc : Fintype.card {x // x ∉ S} = e := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let eS : S ≃ Fin r := S.equivFin
  let eC : {x // x ∉ S} ≃ Fin e := Fintype.equivFinOfCardEq hc
  let π : Fin s ≃ Fin (r + e) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eS eC).trans finSumFinEquiv)
  set u : Fin r → Fin s := fun l => (S.equivFin.symm l : Fin s) with hu
  have hπ : ∀ l, π.symm (Fin.castAdd e l) = u l := by
    intro l; simp [π, eS, u]
  have huS : ∀ l, VariableOccurs d α (u l) := fun l => (hmem _).1 (S.equivFin.symm l).2
  refine ⟨r, e, fun i => X (π.symm i), fun j => X (π j), fun l => d (u l), fun l => α (u l),
    ?_, ?_, ?_, ?_, ?_, fun i => isAdditive_X _, ?_⟩
  · obtain ⟨l, hl⟩ := hnz
    exact Finset.card_pos.2 ⟨l, (hmem l).2 hl⟩
  · omega
  · intro x hx
    let y : Fin s → κ := fun l => if h : l ∈ S then x (S.equivFin ⟨l, h⟩) else 0
    have hy0 : ∀ l, ¬ VariableOccurs d α l → y l = 0 := fun l hl => by
      simp only [y]; rw [dif_neg (fun h => hl ((hmem l).1 h))]
    have hyu : ∀ l', y (u l') = x l' := fun l' => by
      simp only [y, u]; rw [dif_pos (S.equivFin.symm l').2]; simp
    have hsum : ∑ l, α l (d l) * y l ^ p ^ d l = 0 := by
      rw [sum_eq_sum_equivFin_of_support_subset S]
      · refine (Finset.sum_congr rfl fun l' _ => ?_).trans hx
        show _ = α (u l') (d (u l')) * x l' ^ p ^ d (u l')
        rw [← hyu l']
      · intro l hl
        rw [hy0 l (fun h => hl ((hmem l).2 h)), zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
    have := hAn y hy0 hsum
    funext l'; rw [← hyu l', this]; rfl
  · intro i; simp
  · intro i; simp
  · simp only [hπ]
    unfold additivePolyEval
    rw [sum_eq_sum_equivFin_of_support_subset S]
    intro l hl
    have hna : ¬ VariableOccurs d α l := fun h => hl ((hmem l).2 h)
    refine Finset.sum_eq_zero fun i hi => ?_
    have : α l i = 0 := by
      by_contra h; exact hna ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), h⟩
    rw [this, map_zero, zero_mul]

end Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm
