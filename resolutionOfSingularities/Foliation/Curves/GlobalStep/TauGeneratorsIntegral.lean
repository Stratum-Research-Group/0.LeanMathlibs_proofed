import Foliation.Curves.GlobalStep.DerivationPreservesIntegralClosureIdeal

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Finset

universe u

section
variable {k L : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field L] [Algebra k L]

def tauGenerators (t : L) (δ : Derivation k L L) {r : ℕ} (F : Fin r → L) : Set L :=
  {y | ∃ (j : ℕ) (i : Fin r), y = t ^ j * (⇑δ)^[j] (F i)}

theorem mul_derivation_pow_mul_eq (δ : Derivation k L L) (t z : L) (j : ℕ) :
    t * δ (t ^ j * z) = ((j : L) * δ t) * (t ^ j * z) + t ^ (j + 1) * δ z := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem derivation_iterate_mem {B : Subalgebra k L} {δ : Derivation k L L} (hδ : ∀ x ∈ B, δ x ∈ B) :
    ∀ (j : ℕ) {x : L}, x ∈ B → (⇑δ)^[j] x ∈ B
  | 0, _, hx => hx
  | j + 1, _, hx => by rw [Function.iterate_succ_apply]; exact derivation_iterate_mem hδ j (hδ _ hx)

theorem pow_mul_derivation_iterate_mem_icl {B : Subalgebra k L} (hB : IsAffineChart B) (δ : Derivation k L L) (hδ : ∀ x ∈ B, δ x ∈ B) {t : L}
    (ht : t ∈ B) (hdt : δ t ∈ B) {r : ℕ} (F : Fin r → L) (hF : ∀ i, F i ∈ B) (M : ℕ) {y₀ : L} (hy₀ : y₀ ∈ B)
    (h0 : y₀ ∈ Desingularization.LogRegularModels.integralClosureIdeal B ((Submodule.span B (tauGenerators t δ F) ^ M : Submodule B L) : Set L)) :
    ∀ j, t ^ j * (⇑δ)^[j] y₀ ∈ Desingularization.LogRegularModels.integralClosureIdeal B ((Submodule.span B (tauGenerators t δ F) ^ M : Submodule B L) : Set L) := by
  set J : Submodule B L := Submodule.span B (tauGenerators t δ F) with hJ
  let θ : Derivation k L L := t • δ
  have hθv : ∀ y, θ y = t * δ y := fun y => by simp [θ, smul_eq_mul]
  have hθB : ∀ x ∈ B, θ x ∈ B := fun x hx => by rw [hθv]; exact B.mul_mem ht (hδ x hx)
  have hTB : tauGenerators t δ F ⊆ B := by
    rintro y ⟨j, i, rfl⟩; exact B.mul_mem (B.pow_mem ht j) (GluingBlowupData.derivation_iterate_mem hδ j (hF i))
  have hJstab : ∀ y ∈ J, θ y ∈ J := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, i, rfl⟩ := hy
      rw [hθv, mul_derivation_pow_mul_eq]
      refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨j + 1, i, by rw [Function.iterate_succ_apply']⟩)
      have hc : (j : L) * δ t ∈ B := B.mul_mem (B.natCast_mem j) hdt
      have := Submodule.smul_mem J (⟨_, hc⟩ : B) (Submodule.subset_span ⟨j, i, rfl⟩ : t ^ j * (⇑δ)^[j] (F i) ∈ J)
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    | zero => rw [_root_.map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul b y hyJ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have := Submodule.smul_mem J b hy
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
      · have := Submodule.smul_mem J (⟨_, hθB _ b.2⟩ : B) hyJ
        rw [Subalgebra.smul_def, smul_eq_mul] at this
        rw [mul_comm y]; exact this
  have hpow := derivation_mem_pow_of_mem_pow θ hθB J hJstab
  have hJB : ((J ^ M : Submodule B L) : Set L) ⊆ B := by
    have h1 : J ≤ 1 := by
      rw [hJ, Submodule.span_le]
      intro y hy
      rw [SetLike.mem_coe, Submodule.mem_one]
      exact ⟨⟨y, hTB hy⟩, rfl⟩
    have h2 : ∀ n : ℕ, J ^ n ≤ 1 := by
      intro n
      induction n with
      | zero => rw [pow_zero]
      | succ n ih =>
        rw [pow_succ]
        refine Submodule.mul_le.2 (fun a ha b hb => ?_)
        have := Submodule.mul_mem_mul (ih ha) (h1 hb)
        rwa [one_mul] at this
    intro y hy
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 (h2 M hy)
    rw [← hb]; exact b.2
  have hθI : ∀ y ∈ Submodule.span B ((J ^ M : Submodule B L) : Set L),
      θ y ∈ Submodule.span B ((J ^ M : Submodule B L) : Set L) := by
    rw [Submodule.span_eq]; exact hpow M
  have hiclmod : ∀ (c : L), c ∈ B → ∀ y ∈ Desingularization.LogRegularModels.integralClosureIdeal B ((J ^ M : Submodule B L) : Set L),
      c * y ∈ Desingularization.LogRegularModels.integralClosureIdeal B ((J ^ M : Submodule B L) : Set L) := by
    intro c hc y hy
    rw [← ((ChartProperties.integralClosureAxioms k).span (R := B) (I := ((J ^ M : Submodule B L) : Set L))).1] at hy ⊢
    have := Submodule.smul_mem (Submodule.span B (Desingularization.LogRegularModels.integralClosureIdeal B ((J ^ M : Submodule B L) : Set L))) (⟨c, hc⟩ : B) hy
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have hiclsub : ∀ y ∈ Desingularization.LogRegularModels.integralClosureIdeal B ((J ^ M : Submodule B L) : Set L), ∀ z ∈ Desingularization.LogRegularModels.integralClosureIdeal B ((J ^ M : Submodule B L) : Set L),
      y - z ∈ Desingularization.LogRegularModels.integralClosureIdeal B ((J ^ M : Submodule B L) : Set L) := by
    intro y hy z hz
    rw [← ((ChartProperties.integralClosureAxioms k).span (R := B) (I := ((J ^ M : Submodule B L) : Set L))).1] at hy hz ⊢
    exact Submodule.sub_mem _ hy hz
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have e : t ^ (j + 1) * (⇑δ)^[j + 1] y₀ =
        θ (t ^ j * (⇑δ)^[j] y₀) - ((j : L) * δ t) * (t ^ j * (⇑δ)^[j] y₀) := by
      rw [hθv, mul_derivation_pow_mul_eq, Function.iterate_succ_apply']; ring
    rw [e]
    exact hiclsub _ (Foliation.Curves.GlobalStep.derivation_mem_integralClosureIdeal hB θ hθB hJB hθI ih) _ (hiclmod _ (B.mul_mem (B.natCast_mem j) hdt) _ ih)

end

end Foliation.Curves.GlobalStep.GluingBlowupData
