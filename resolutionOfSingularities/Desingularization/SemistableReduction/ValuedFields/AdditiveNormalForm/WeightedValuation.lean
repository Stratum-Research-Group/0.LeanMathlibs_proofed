import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.UltrametricNorm
open Finset Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm

def monomial {p : ℕ} {σ : Type} [Fintype σ] {R : Type u} [CommRing R] (w : σ → R) (I : σ → Fin p) : R :=
  ∏ s, w s ^ (I s : ℕ)

def IsAnisotropic (p : ℕ) {κ : Type u} [Field κ] {ι β : Type} [Fintype ι] (d : ι → ℕ)
    (α : ι → β → κ) : Prop :=
  ∀ x : ι → κ, (∀ b, ∑ l, α l b * x l ^ p ^ d l = 0) → x = 0

section
variable {p : ℕ} {κ : Type u} [Field κ] {j : ℕ} {u : Fin j → κ}

noncomputable def pullbackCoefficient (hu : IsPullback p u) (x : κ) : (Fin j → Fin p) → κ := (hu x).exists.choose

lemma constantCoeff_spec (hu : IsPullback p u) (x : κ) : x = ∑ K, monomial u K * pullbackCoefficient hu x K ^ p :=
  (hu x).exists.choose_spec

lemma eval_zero [NeZero p] (hu : IsPullback p u) (a : (Fin j → Fin p) → κ)
    (h : ∑ K, monomial u K * a K ^ p = 0) : a = 0 := by
  obtain ⟨c, -, hc⟩ := hu 0
  have h1 : a = c := hc a h.symm
  have h2 : (0 : (Fin j → Fin p) → κ) = c := hc 0 (by simp [zero_pow (NeZero.ne p)])
  rw [h1, ← h2]

abbrev weightedValuation (ι : Type) (d : ι → ℕ) (j p : ℕ) : Type :=
  ({l : ι // d l = 0} × (Fin j → Fin p)) ⊕ {l : ι // d l ≠ 0}

variable {ι β : Type} (d : ι → ℕ)

def normDegree : weightedValuation ι d j p → ℕ := Sum.elim (fun _ => 0) (fun l => d l.1 - 1)

noncomputable def normExponent (hu : IsPullback p u) (α : ι → β → κ) :
    weightedValuation ι d j p → (Fin j → Fin p) × β → κ :=
  fun q kb => Sum.elim (fun lI => pullbackCoefficient hu (α lI.1.1 kb.2 * monomial u lI.2) kb.1)
    (fun l => pullbackCoefficient hu (α l.1 kb.2) kb.1) q

lemma apply_gamma (hu : IsPullback p u) (α : ι → β → κ) (q : weightedValuation ι d j p) (b : β) :
    ∑ K, monomial u K * normExponent d hu α q (K, b) ^ p =
      Sum.elim (fun lI => α lI.1.1 b * monomial u lI.2) (fun l => α l.1 b) q := by
  cases q with
  | inl lI => simp only [normExponent, Sum.elim_inl]; exact (constantCoeff_spec hu _).symm
  | inr l => simp only [normExponent, Sum.elim_inr]; exact (constantCoeff_spec hu _).symm

lemma isAnisotropic_induction_step [Fact p.Prime] [CharP κ p] [Fintype ι] (hu : IsPullback p u) (α : ι → β → κ)
    (h : IsAnisotropic p d α) : IsAnisotropic p (normDegree (j := j) (p := p) d) (normExponent d hu α) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  intro x hx
  let X : ι → κ := fun l => if h : d l = 0 then ∑ I, monomial u I * x (Sum.inl (⟨l, h⟩, I)) ^ p
    else x (Sum.inr ⟨l, h⟩)
  have hX : ∀ b, ∑ l, α l b * X l ^ p ^ d l = 0 := by
    intro b
    have e2 : ∑ K, monomial u K * (∑ q, normExponent d hu α q (K, b) * x q ^ p ^ normDegree d q) ^ p = 0 := by
      simp [hx (_, b), zero_pow hp]
    rw [← e2]
    have e3 : ∑ K, monomial u K * (∑ q, normExponent d hu α q (K, b) * x q ^ p ^ normDegree d q) ^ p =
        ∑ q, (∑ K, monomial u K * normExponent d hu α q (K, b) ^ p) * (x q ^ p ^ normDegree d q) ^ p := by
      simp_rw [sum_pow_char, mul_pow, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => sum_congr rfl fun K _ => by ring
    rw [e3]
    simp_rw [apply_gamma]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type,
      ← Fintype.sum_subtype_add_sum_subtype (fun l => d l = 0) (fun l => α l b * X l ^ p ^ d l)]
    congr 1
    · refine sum_congr rfl fun l _ => ?_
      simp only [X, dif_pos l.2, l.2, pow_zero, pow_one, normDegree, Sum.elim_inl, mul_sum]
      refine sum_congr rfl fun I _ => by ring
    · refine sum_congr rfl fun l _ => ?_
      simp only [X, dif_neg l.2, normDegree, Sum.elim_inr]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr l.2)]
  have hX0 := h X hX
  funext q
  cases q with
  | inl lI =>
    obtain ⟨⟨l, hl⟩, I⟩ := lI
    have h1 : X l = 0 := congrFun hX0 l
    simp only [X, dif_pos hl] at h1
    exact congrFun (eval_zero hu (fun I => x (Sum.inl (⟨l, hl⟩, I))) h1) I
  | inr l =>
    obtain ⟨l, hl⟩ := l
    have h1 : X l = 0 := congrFun hX0 l
    simpa only [X, dif_neg hl, Pi.zero_apply] using h1
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm
