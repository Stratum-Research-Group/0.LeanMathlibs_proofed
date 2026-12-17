import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ConormalGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isResidueCoeffVector_unique {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {c : ℕ} {y : Fin c → K}
    (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGeneratingSystem ξ y) {f : K} {a a' : Fin c → K'}
    (ha : IsResidueCoeffVector ρ y f a) (ha' : IsResidueCoeffVector ρ y f a') : a = a' := by
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨g', hg', hga'⟩ := ha'
  have hsum : ∑ l, ((g l : K) - g' l) * y l = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← hg, ← hg', sub_self]
  have hmem := hy.2 (fun l => (g l : K) - g' l) (fun l => Subalgebra.sub_mem _ (g l).2 (g' l).2)
    (by rw [hsum]; exact Submodule.zero_mem _)
  funext l
  rw [hga, hga']
  have h0 : ρ (g l - g' l) = 0 := (hρ.2 _).2 (hmem l).2
  rw [map_sub] at h0
  exact sub_eq_zero.1 h0

theorem exists_isResidueCoeffVector_of_mem_nonunitsIn {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {c : ℕ} {y : Fin c → K}
    (hy : IsMinimalGeneratingSystem ξ y) {f : K} (hf : f ∈ nonunitsIn ξ) : ∃ a, IsResidueCoeffVector ρ y f a := by
  obtain ⟨g, hg⟩ := MinorProductIsStable.exists_eq_sum_mul_of_mem_nonunitsIn hy.1 hf
  exact ⟨fun l => ρ (g l), g, hg, fun _ => rfl⟩

theorem isResidueCoeffVector_zero {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {c : ℕ} (y : Fin c → K) :
    IsResidueCoeffVector ρ y 0 0 := ⟨0, by simp, fun _ => by simp⟩

theorem isResidueCoeffVector_add {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {c : ℕ} {y : Fin c → K} {f f' : K}
    {a a' : Fin c → K'} (ha : IsResidueCoeffVector ρ y f a) (ha' : IsResidueCoeffVector ρ y f' a') : IsResidueCoeffVector ρ y (f + f') (a + a') := by
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨g', hg', hga'⟩ := ha'
  refine ⟨g + g', ?_, fun l => ?_⟩
  · rw [hg, hg', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [add_mul]
  · simp [hga, hga']

theorem isResidueCoeffVector_mul {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {c : ℕ} {y : Fin c → K} {f : K}
    {a : Fin c → K'} (o : ξ) (ha : IsResidueCoeffVector ρ y f a) : IsResidueCoeffVector ρ y ((o : K) * f) (ρ o • a) := by
  obtain ⟨g, hg, hga⟩ := ha
  refine ⟨fun l => o * g l, ?_, fun l => ?_⟩
  · rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  · simp [hga]

theorem isResidueCoeffVector_sum {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {c : ℕ} {y : Fin c → K} {ι : Type*}
    (s : Finset ι) (o : ι → ξ) (t : ι → K) (A : ι → Fin c → K') (hA : ∀ j, IsResidueCoeffVector ρ y (t j) (A j)) :
    IsResidueCoeffVector ρ y (∑ j ∈ s, (o j : K) * t j) (∑ j ∈ s, ρ (o j) • A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isResidueCoeffVector_zero ρ y
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isResidueCoeffVector_add (isResidueCoeffVector_mul (o a) (hA a)) ih

end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem det_sum_smul_rows_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ} (C : Fin c → ι → K')
    (A : ι → Fin c → K') :
    (Matrix.of fun i => ∑ j, C i j • A j).det =
      ∑ σ : Fin c → ι, (∏ i, C i (σ i)) * (Matrix.of fun i => A (σ i)).det := by
  have h1 := (Matrix.detRowAlternating (R := K') (n := Fin c)).toMultilinearMap.map_sum
    (fun i j => C i j • A j)
  change Matrix.detRowAlternating (fun i => ∑ j, C i j • A j) = _
  rw [← AlternatingMap.coe_multilinearMap, h1]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

theorem conormalMinors_subset_span_det {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {c : ℕ} {y : Fin c → K}
    (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGeneratingSystem ξ y) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Subalgebra vk.integer K'} {I : Set K} (t : ι → K) (A : ι → Fin c → K') (hA : ∀ j, IsResidueCoeffVector ρ y (t j) (A j))
    (hI : ∀ f ∈ I, ∃ o : ι → ξ, (∀ j, ρ (o j) ∈ S) ∧ f = ∑ j, (o j : K) * t j) :
    conormalMinors ρ y I ⊆ span S (Set.range fun σ : Fin c → ι => (Matrix.of fun i => A (σ i)).det) := by
  rintro δ ⟨f, a, hfa, rfl⟩
  choose o ho hfo using fun i => hI (f i) (hfa i).1
  have ha : ∀ i, a i = ∑ j, ρ (o i j) • A j := fun i => by
    refine isResidueCoeffVector_unique hρ hy (hfa i).2 ?_
    rw [hfo i]
    exact isResidueCoeffVector_sum Finset.univ (o i) t A hA
  have : Matrix.of a = Matrix.of fun i => ∑ j, ρ (o i j) • A j := by
    ext i l; simp [ha i]
  rw [this, det_sum_smul_rows_eq_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have hp : (∏ i, ρ (o i (σ i))) ∈ S := Subalgebra.prod_mem _ fun i _ => ho i (σ i)
  have := Submodule.smul_mem (Submodule.span S (Set.range fun σ : Fin c → ι =>
    (Matrix.of fun i => A (σ i)).det)) (⟨_, hp⟩ : S) (Submodule.subset_span ⟨σ, rfl⟩)
  simpa [Subalgebra.smul_def] using this

theorem mul_mem_of_mem_span {S : Subalgebra vk.integer K'} {Δ : Set K'} {z : K'} (hz : ∀ δ ∈ Δ, z * δ ∈ S) :
    ∀ x ∈ span S Δ, z * x ∈ S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hz x hx
  | zero => simp
  | add x x' _ _ h h' => rw [mul_add]; exact S.add_mem h h'
  | smul s x _ h =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact S.mul_mem s.2 h

theorem mulInvSpan_subset_of_subset_span {S : Subalgebra vk.integer K'} {Δ₁ Δ₂ : Set K'} (h₁ : Δ₁ ⊆ span S Δ₂)
    (h₂ : Δ₂ ⊆ span S Δ₁) : mulInvSpan S Δ₁ ⊆ mulInvSpan S Δ₂ := by
  unfold mulInvSpan span
  rw [SetLike.coe_subset_coe]
  refine Submodule.span_le.2 ?_
  rintro x ⟨δ, hδ, z, hz, rfl⟩
  have hz2 : ∀ δ' ∈ Δ₂, z * δ' ∈ S := fun δ' h => mul_mem_of_mem_span hz δ' (h₂ h)
  have hδ2 := h₁ hδ
  clear hδ
  induction hδ2 using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, z, hz2, rfl⟩
  | zero => simp
  | add x x' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul s x _ h =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm, ← smul_eq_mul, ← Subalgebra.smul_def]
    exact Submodule.smul_mem _ s h

theorem mulInvSpan_congr {S : Subalgebra vk.integer K'} {Δ₁ Δ₂ : Set K'} (h₁ : Δ₁ ⊆ span S Δ₂)
    (h₂ : Δ₂ ⊆ span S Δ₁) : mulInvSpan S Δ₁ = mulInvSpan S Δ₂ :=
  le_antisymm (mulInvSpan_subset_of_subset_span h₁ h₂) (mulInvSpan_subset_of_subset_span h₂ h₁)

theorem span_subset_of_subset {S : Subalgebra vk.integer K'} {X : Set K'} (hX : X ⊆ S) : span S X ⊆ S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact S.zero_mem
  | add x x' _ _ h h' => exact S.add_mem h h'
  | smul s x _ h => rw [Subalgebra.smul_def]; exact S.mul_mem s.2 h

theorem mulInvSpan_subset (S : Subalgebra vk.integer K') (Δ : Set K') : mulInvSpan S Δ ⊆ S :=
  span_subset_of_subset fun _ ⟨δ, hδ, _, hz, e⟩ => e ▸ hz δ hδ

theorem isUnitIn_mul {S : Subalgebra vk.integer K'} {a b : K'} (ha : IsUnitIn S a) (hb : IsUnitIn S b) : IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem exists_common_denominator_isUnitIn_of_isLocalizationOf {N R' : Subalgebra vk.integer K'} (hloc : IsLocalizationOf N R') (t : Finset K') (z : K')
    (hz : ∀ δ ∈ t, z * δ ∈ R') : ∃ β ∈ N, IsUnitIn R' β ∧ ∀ δ ∈ t, β * (z * δ) ∈ N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, N.one_mem, ⟨R'.one_mem, one_ne_zero, by simp [R'.one_mem]⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨β, hβ, hβu, hβs⟩ := ih fun δ h => hz δ (Finset.mem_insert_of_mem h)
    obtain ⟨n, hn, b, hb, hbu, he⟩ := hloc.2 _ (hz a (Finset.mem_insert_self a s))
    refine ⟨β * b, N.mul_mem hβ hb, isUnitIn_mul hβu hbu, fun δ hδ => ?_⟩
    rcases Finset.mem_insert.1 hδ with rfl | hδ
    · rw [he, mul_assoc, mul_div_cancel₀ _ hbu.2.1]; exact N.mul_mem hβ hn
    · rw [mul_comm β b, mul_assoc]; exact N.mul_mem hb (hβs δ hδ)

theorem mulInvSpan_eq_span_of_isLocalizationOf {N R' : Subalgebra vk.integer K'} (hloc : IsLocalizationOf N R') {D : Set K'} (hD : D.Finite) :
    mulInvSpan R' D = span R' (mulInvSpan N D) := by
  rw [MinorProductIsStable.span_mulInvSpan_eq hloc.1]
  unfold mulInvSpan span
  congr 1
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro x ⟨δ, hδ, z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := hD.exists_finset_coe
    obtain ⟨β, -, hβu, hβ⟩ := exists_common_denominator_isUnitIn_of_isLocalizationOf hloc t z hz
    have hx : z * δ = β⁻¹ * ((β * z) * δ) := by
      field_simp [hβu.2.1]
    rw [hx, ← show ((⟨β⁻¹, hβu.2.2⟩ : R') • ((β * z) * δ)) = β⁻¹ * ((β * z) * δ) from rfl]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨δ, hδ, β * z, fun δ' h => ?_, rfl⟩)
    rw [mul_assoc]; exact hβ δ' h
  · rintro x ⟨δ, hδ, z, hz, rfl⟩
    exact ⟨δ, hδ, z, fun δ' h => hloc.1 (hz δ' h), rfl⟩

theorem exists_common_denominator_ne_zero {N : Subalgebra vk.integer K'} (hN : ∀ x : K', ∃ a ∈ N, ∃ b ∈ N, b ≠ 0 ∧ x = a / b)
    (t : Finset K') : ∃ β ∈ N, β ≠ 0 ∧ ∀ δ ∈ t, β * δ ∈ N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, N.one_mem, one_ne_zero, by simp⟩
  | insert a s _ ih =>
    obtain ⟨β, hβ, hβ0, hβs⟩ := ih
    obtain ⟨n, hn, b, hb, hb0, he⟩ := hN a
    refine ⟨β * b, N.mul_mem hβ hb, mul_ne_zero hβ0 hb0, fun δ hδ => ?_⟩
    rcases Finset.mem_insert.1 hδ with rfl | hδ
    · rw [he, mul_assoc, mul_div_cancel₀ _ hb0]; exact N.mul_mem hβ hn
    · rw [mul_comm β b, mul_assoc]; exact N.mul_mem hb (hβs δ hδ)

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable
