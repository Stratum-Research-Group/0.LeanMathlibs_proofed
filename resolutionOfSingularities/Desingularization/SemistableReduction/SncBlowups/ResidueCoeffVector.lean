import Desingularization.SemistableReduction.SncBlowups.ConormalGeneratorOfDeltaPrincipal
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isResidueCoeffVector_unique {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K}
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

theorem exists_isResidueCoeffVector {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} {y : Fin c → K}
    (hy : IsMinimalGeneratingSystem ξ y) {f : K} (hf : f ∈ Desingularization.LogRegularModels.nonUnits ξ) : ∃ a, IsResidueCoeffVector ρ y f a := by
  obtain ⟨g, hg⟩ := MulInvIdealMinorsHasCoeffs.exists_eq_sum_mul_of_mem_nonUnits hy.1 hf
  exact ⟨fun l => ρ (g l), g, hg, fun _ => rfl⟩

theorem isResidueCoeffVector_zero {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} (y : Fin c → K) :
    IsResidueCoeffVector ρ y 0 0 := ⟨0, by simp, fun _ => by simp⟩

theorem isResidueCoeffVector_add {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K} {f f' : K}
    {a a' : Fin c → K'} (ha : IsResidueCoeffVector ρ y f a) (ha' : IsResidueCoeffVector ρ y f' a') : IsResidueCoeffVector ρ y (f + f') (a + a') := by
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨g', hg', hga'⟩ := ha'
  refine ⟨g + g', ?_, fun l => ?_⟩
  · rw [hg, hg', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [add_mul]
  · simp [hga, hga']

theorem isResidueCoeffVector_mul {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K} {f : K}
    {a : Fin c → K'} (o : ξ) (ha : IsResidueCoeffVector ρ y f a) : IsResidueCoeffVector ρ y ((o : K) * f) (ρ o • a) := by
  obtain ⟨g, hg, hga⟩ := ha
  refine ⟨fun l => o * g l, ?_, fun l => ?_⟩
  · rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  · simp [hga]

theorem isResidueCoeffVector_sum {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K} {ι : Type*}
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
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem det_of_sum_smul_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ} (C : Fin c → ι → K')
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

theorem conormalMinors_subset_spanIn_det {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K}
    (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGeneratingSystem ξ y) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Subalgebra k K'} {I : Set K} (t : ι → K) (A : ι → Fin c → K') (hA : ∀ j, IsResidueCoeffVector ρ y (t j) (A j))
    (hI : ∀ f ∈ I, ∃ o : ι → ξ, (∀ j, ρ (o j) ∈ S) ∧ f = ∑ j, (o j : K) * t j) :
    conormalMinors ρ y I ⊆ Desingularization.LogRegularModels.spanIn S (Set.range fun σ : Fin c → ι => (Matrix.of fun i => A (σ i)).det) := by
  rintro δ ⟨f, a, hfa, rfl⟩
  choose o ho hfo using fun i => hI (f i) (hfa i).1
  have ha : ∀ i, a i = ∑ j, ρ (o i j) • A j := fun i => by
    refine isResidueCoeffVector_unique hρ hy (hfa i).2 ?_
    rw [hfo i]
    exact isResidueCoeffVector_sum Finset.univ (o i) t A hA
  have : Matrix.of a = Matrix.of fun i => ∑ j, ρ (o i j) • A j := by
    ext i l; simp [ha i]
  rw [this, det_of_sum_smul_rows]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have hp : (∏ i, ρ (o i (σ i))) ∈ S := Subalgebra.prod_mem _ fun i _ => ho i (σ i)
  have := Submodule.smul_mem (Submodule.span S (Set.range fun σ : Fin c → ι =>
    (Matrix.of fun i => A (σ i)).det)) (⟨_, hp⟩ : S) (Submodule.subset_span ⟨σ, rfl⟩)
  simpa [Subalgebra.smul_def] using this

theorem mul_mem_of_mem_spanIn {S : Subalgebra k K'} {Δ : Set K'} {z : K'} (hz : ∀ δ ∈ Δ, z * δ ∈ S) :
    ∀ x ∈ Desingularization.LogRegularModels.spanIn S Δ, z * x ∈ S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hz x hx
  | zero => simp
  | add x x' _ _ h h' => rw [mul_add]; exact S.add_mem h h'
  | smul s x _ h =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact S.mul_mem s.2 h

theorem mulInvIdeal_subset_of_subset_spanIn {S : Subalgebra k K'} {Δ₁ Δ₂ : Set K'} (h₁ : Δ₁ ⊆ Desingularization.LogRegularModels.spanIn S Δ₂)
    (h₂ : Δ₂ ⊆ Desingularization.LogRegularModels.spanIn S Δ₁) : mulInvIdeal S Δ₁ ⊆ mulInvIdeal S Δ₂ := by
  unfold mulInvIdeal Desingularization.LogRegularModels.spanIn
  rw [SetLike.coe_subset_coe]
  refine Submodule.span_le.2 ?_
  rintro x ⟨δ, hδ, z, hz, rfl⟩
  have hz2 : ∀ δ' ∈ Δ₂, z * δ' ∈ S := fun δ' h => mul_mem_of_mem_spanIn hz δ' (h₂ h)
  have hδ2 := h₁ hδ
  clear hδ
  induction hδ2 using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, z, hz2, rfl⟩
  | zero => simp
  | add x x' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul s x _ h =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm, ← smul_eq_mul, ← Subalgebra.smul_def]
    exact Submodule.smul_mem _ s h

theorem mulInvIdeal_congr {S : Subalgebra k K'} {Δ₁ Δ₂ : Set K'} (h₁ : Δ₁ ⊆ Desingularization.LogRegularModels.spanIn S Δ₂)
    (h₂ : Δ₂ ⊆ Desingularization.LogRegularModels.spanIn S Δ₁) : mulInvIdeal S Δ₁ = mulInvIdeal S Δ₂ :=
  le_antisymm (mulInvIdeal_subset_of_subset_spanIn h₁ h₂) (mulInvIdeal_subset_of_subset_spanIn h₂ h₁)

theorem spanIn_subset {S : Subalgebra k K'} {X : Set K'} (hX : X ⊆ S) : Desingularization.LogRegularModels.spanIn S X ⊆ S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact S.zero_mem
  | add x x' _ _ h h' => exact S.add_mem h h'
  | smul s x _ h => rw [Subalgebra.smul_def]; exact S.mul_mem s.2 h

theorem mulInvIdeal_subset (S : Subalgebra k K') (Δ : Set K') : mulInvIdeal S Δ ⊆ S :=
  spanIn_subset fun _ ⟨δ, hδ, _, hz, e⟩ => e ▸ hz δ hδ

theorem isUnitIn_mul {S : Subalgebra k K'} {a b : K'} (ha : Desingularization.LogRegularModels.IsUnitIn S a) (hb : Desingularization.LogRegularModels.IsUnitIn S b) : Desingularization.LogRegularModels.IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem exists_isUnitIn_mul_mem_of_isLocalizationOf {N R' : Subalgebra k K'} (hloc : IsLocalizationOf N R') (t : Finset K') (z : K')
    (hz : ∀ δ ∈ t, z * δ ∈ R') : ∃ β ∈ N, Desingularization.LogRegularModels.IsUnitIn R' β ∧ ∀ δ ∈ t, β * (z * δ) ∈ N := by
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

theorem mulInvIdeal_eq_spanIn_of_isLocalizationOf {N R' : Subalgebra k K'} (hloc : IsLocalizationOf N R') {D : Set K'} (hD : D.Finite) :
    mulInvIdeal R' D = Desingularization.LogRegularModels.spanIn R' (mulInvIdeal N D) := by
  rw [MulInvIdealMinorsHasCoeffs.spanIn_mulInvIdeal hloc.1]
  unfold mulInvIdeal Desingularization.LogRegularModels.spanIn
  congr 1
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro x ⟨δ, hδ, z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := hD.exists_finset_coe
    obtain ⟨β, -, hβu, hβ⟩ := exists_isUnitIn_mul_mem_of_isLocalizationOf hloc t z hz
    have hx : z * δ = β⁻¹ * ((β * z) * δ) := by
      field_simp [hβu.2.1]
    rw [hx, ← show ((⟨β⁻¹, hβu.2.2⟩ : R') • ((β * z) * δ)) = β⁻¹ * ((β * z) * δ) from rfl]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨δ, hδ, β * z, fun δ' h => ?_, rfl⟩)
    rw [mul_assoc]; exact hβ δ' h
  · rintro x ⟨δ, hδ, z, hz, rfl⟩
    exact ⟨δ, hδ, z, fun δ' h => hloc.1 (hz δ' h), rfl⟩

theorem exists_common_denominator {N : Subalgebra k K'} (hN : ∀ x : K', ∃ a ∈ N, ∃ b ∈ N, b ≠ 0 ∧ x = a / b)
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
end Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction
