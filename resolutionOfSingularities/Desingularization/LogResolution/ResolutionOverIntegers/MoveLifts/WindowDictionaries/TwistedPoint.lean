import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.GradedTwist
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem le_localizationAt (A : Subalgebra Λ K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) {x : K} :
    x ∈ localizationAt A P ↔ ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A P a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) :
    IsUnitIn (localizationAt A P) (b : K) :=
  ⟨le_localizationAt _ P b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {j : ℕ} (G : TorusGrading k K j) (P : UntiltPoint Vp k K) (χ : (Fin j → ℤ) → UntiltField Vp P.ξ)
variable [IsDomain (UntiltRing Vp P.ξ)] (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R)
  (hχ : ∀ l m, χ (l + m) = χ l * χ m) (hχ0 : χ 0 = 1)

noncomputable def twistKernel : Ideal B := RingHom.ker (twistAlgHom G P χ B hB hBP hχ hχ0)

instance instIsPrimeTwistKernel : (twistKernel G P χ B hB hBP hχ hχ0).IsPrime := RingHom.ker_isPrime _

end
end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
