import Desingularization.SemistableReduction.LogChartAlgebra.FacetFunctionals
import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealSheaf
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
universe u

theorem exists_common_threshold_of_finite {α : Type*} (P : α → ℕ → Prop) (T : Set α) (hT : T.Finite)
    (h : ∀ t ∈ T, ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → P t N) :
    ∃ n, 0 < n ∧ ∀ t ∈ T, ∀ N, 0 < N → n ∣ N → P t N := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun t ht => by simp at ht⟩
  | @insert a s _ _ ih =>
    obtain ⟨n, hn, hP⟩ := ih (fun t ht => h t (Set.mem_insert_of_mem _ ht))
    obtain ⟨m, hm, hQ⟩ := h a (Set.mem_insert _ _)
    refine ⟨n * m, Nat.mul_pos hn hm, fun t ht N hN hdvd => ?_⟩
    rcases ht with rfl | ht
    · exact hQ N hN ((Dvd.intro_left _ rfl).trans hdvd)
    · exact hP t ht N hN ((Dvd.intro _ rfl).trans hdvd)

theorem exists_mem_sub_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (h : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, a = a₁ - a₂ := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := h ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    exact ⟨x₁ + y₁, Q.add_mem hx₁ hy₁, x₂ + y₂, Q.add_mem hx₂ hy₂, by abel⟩
  | neg x _ hx =>
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    exact ⟨x₂, hx₂, x₁, hx₁, by abel⟩

theorem exists_mem_facet_zero_and_pos_of_ne {r : ℕ} {Q : Set (Fin r → ℤ)} {φ₀ φ₁ : (Fin r → ℤ) →+ ℤ} (h₀ : IsFacetFunctional Q φ₀)
    (h₁ : IsFacetFunctional Q φ₁) (hne : φ₀ ≠ φ₁) : ∃ a ∈ Q, φ₀ a = 0 ∧ 0 < φ₁ a := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ a ∈ Q, φ₀ a = 0 → φ₁ a = 0 := fun a ha h => le_antisymm (hcon a ha h) (h₁.1 a ha)
  have hker : ∀ b, φ₀ b = 0 → φ₁ b = 0 := by
    intro b hb
    obtain ⟨a₁, ha₁, a₂, ha₂, h1, h2, rfl⟩ := h₀.2.2 b hb
    rw [map_sub, hz a₁ ha₁ h1, hz a₂ ha₂ h2, sub_zero]
  obtain ⟨a', ha', h1'⟩ := h₀.2.1
  have hlin : ∀ x, φ₁ x = φ₀ x * φ₁ a' := by
    intro x
    have := hker (x - φ₀ x • a') (by rw [map_sub, map_zsmul, h1', smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] at this
    exact this
  obtain ⟨a'', -, h1''⟩ := h₁.2.1
  have hl : φ₁ a' = 1 := by
    have h := hlin a''
    rw [h1''] at h
    exact Int.eq_one_of_mul_eq_one_left (h₁.1 a' ha') h.symm
  exact hne (AddMonoidHom.ext fun x => by rw [hlin x, hl, mul_one])

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_rad_of_pow_mem {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ R) {n : ℕ} (h : f ^ n ∈ Desingularization.LogRegularModels.radical R T) :
    f ∈ Desingularization.LogRegularModels.radical R T := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

theorem rad_spanIn_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.radical R T) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) ⊆ Desingularization.LogRegularModels.radical R T := by
  rintro f ⟨hf, n, hn⟩
  have hss : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
    unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]
  rw [hss] at hn
  exact mem_rad_of_pow_mem hf (spanIn_subset_rad h hn)

theorem mem_rad_of_mem {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ R) (hT : f ∈ T) : f ∈ Desingularization.LogRegularModels.radical R T :=
  ⟨hf, 1, by rw [pow_one]; exact Submodule.subset_span hT⟩

theorem rad_spanIn_eq_of_le {R₀ R₁ : Subalgebra k K} (hle : R₀ ≤ R₁) {P : Set K} {g : K} (hP : P ⊆ R₀) (hg : g ∈ R₀)
    (h : Desingularization.LogRegularModels.radical R₀ P = Desingularization.LogRegularModels.radical R₀ {g}) : Desingularization.LogRegularModels.radical R₁ (Desingularization.LogRegularModels.spanIn R₁ P) = Desingularization.LogRegularModels.radical R₁ {g} := by
  apply Set.Subset.antisymm
  · apply rad_spanIn_subset
    intro p hp
    have : p ∈ Desingularization.LogRegularModels.radical R₀ {g} := h ▸ mem_rad_of_mem (hP hp) hp
    obtain ⟨-, m, hm⟩ := this
    exact ⟨hle (hP hp), m, spanIn_subset_spanIn_of_le hle _ hm⟩
  · have hg1 : g ∈ Desingularization.LogRegularModels.radical R₁ (Desingularization.LogRegularModels.spanIn R₁ P) := by
      have : g ∈ Desingularization.LogRegularModels.radical R₀ P := h ▸ mem_rad_of_mem hg rfl
      obtain ⟨-, m, hm⟩ := this
      refine ⟨hle hg, m, ?_⟩
      have := spanIn_subset_spanIn_of_le hle P hm
      unfold Desingularization.LogRegularModels.spanIn at this ⊢
      rw [Submodule.span_eq]
      exact this
    rintro f ⟨hf, n, hn⟩
    apply rad_spanIn_subset (Set.singleton_subset_iff.mpr hg1)
    refine ⟨hf, n, ?_⟩
    unfold Desingularization.LogRegularModels.spanIn at hn ⊢
    rw [Submodule.span_eq]
    exact hn

theorem isOpenIn_spec {V : Desingularization.LogRegularModels.Model k K} {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAV : Desingularization.LogRegularModels.spec A ⊆ V) :
    Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.spec A) V :=
  ⟨hAV, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
