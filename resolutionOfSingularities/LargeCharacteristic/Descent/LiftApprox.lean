import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.LocalInvariant.Completion

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

theorem liftApprox_exists_sub_mem {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B]
    (ι : A →+* B) (hsurj : ∀ r : B, ∃ s : A, ι s - r ∈ maximalIdeal B) (I : Ideal A) {d : B}
    (hd : d ∈ I.map ι) : ∃ o ∈ I, ι o - d ∈ maximalIdeal B * I.map ι := by
  have hd' : d ∈ Submodule.span B (ι '' I) := hd
  clear hd
  induction hd' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, by simp⟩
  | zero => exact ⟨0, I.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨o₁, h₁, e₁⟩ := hx
    obtain ⟨o₂, h₂, e₂⟩ := hy
    refine ⟨o₁ + o₂, I.add_mem h₁ h₂, ?_⟩
    have : ι (o₁ + o₂) - (x + y) = (ι o₁ - x) + (ι o₂ - y) := by
      rw [map_add]
      ring
    rw [this]
    exact Ideal.add_mem _ e₁ e₂
  | smul r x hx ih =>
    obtain ⟨o, ho, e⟩ := ih
    obtain ⟨s, hs⟩ := hsurj r
    refine ⟨s * o, I.mul_mem_left s ho, ?_⟩
    have : ι (s * o) - r • x = ι s * (ι o - x) + (ι s - r) * x := by
      rw [map_mul, smul_eq_mul]
      ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ e) (Ideal.mul_mem_mul hs hx)

variable {N : ℕ} {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

theorem liftApprox_exists (g : Gauge N) (hdesc : DescentAt g O) {μ : ℕ}
    {P : Ideal (Completion O)} {m e f : ℕ} (x₀ : Fin m → Completion O)
    (Y₀ : Fin e → Completion O) (u₀ : Fin f → Completion O) (w : Fin e → ℚ)
    (hL : IsInvariantLift μ (ClassDD.dIdeal (Completion O) g) P x₀ Y₀ u₀ w) :
    ∃ (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O),
      (∀ i, algebraMap O (Completion O) (x i) - x₀ i ∈
        maximalIdeal (Completion O) * ClassDD.dIdeal (Completion O) g 1) ∧
      (∀ j, algebraMap O (Completion O) (Y j) - Y₀ j ∈
        maximalIdeal (Completion O) * ClassDD.dIdeal (Completion O) g (w j)) ∧
      (∀ i, algebraMap O (Completion O) (u i) - u₀ i ∈ maximalIdeal (Completion O) ^ 2) := by
  classical
  have hC := LocalInvariant.isLocalCompletion_adicCompletion O
  have hmod : ∀ (k : ℕ) (r : Completion O), ∃ s : O,
      algebraMap O (Completion O) s - r ∈ maximalIdeal (Completion O) ^ k := by
    intro k r
    obtain ⟨s, hs⟩ := hC.surjective_mod_pow k (Ideal.Quotient.mk _ r)
    exact ⟨s, Ideal.Quotient.eq.1 hs⟩
  have hsurj : ∀ r : Completion O, ∃ s : O,
      algebraMap O (Completion O) s - r ∈ maximalIdeal (Completion O) := fun r => by
    simpa using hmod 1 r
  have happ : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ d ∈ ClassDD.dIdeal (Completion O) g a, ∃ o : O,
      algebraMap O (Completion O) o - d ∈
        maximalIdeal (Completion O) * ClassDD.dIdeal (Completion O) g a := by
    intro a ha ha1 d hd
    rw [← hdesc.map_ideal a ha ha1] at hd ⊢
    obtain ⟨o, -, ho⟩ := liftApprox_exists_sub_mem _ hsurj _ hd
    exact ⟨o, ho⟩
  obtain ⟨hw, -, -, -, hdI, -, -⟩ := hL
  have hx₀ : ∀ i, x₀ i ∈ ClassDD.dIdeal (Completion O) g 1 := fun i => by
    rw [hdI 1 one_pos le_rfl]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hY₀ : ∀ j, Y₀ j ∈ ClassDD.dIdeal (Completion O) g (w j) := fun j => by
    rw [hdI _ (by exact_mod_cast (hw j).1) (by exact_mod_cast (hw j).2)]
    refine Ideal.mem_sup_right (Ideal.subset_span ⟨Finsupp.single j 1, ?_, ?_⟩)
    · simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply]
  choose x hx using fun i => happ 1 one_pos le_rfl (x₀ i) (hx₀ i)
  choose Y hY using fun j => happ (w j) (by exact_mod_cast (hw j).1)
    (by exact_mod_cast (hw j).2) (Y₀ j) (hY₀ j)
  choose u hu using fun i => hmod 2 (u₀ i)
  exact ⟨x, Y, u, hx, hY, hu⟩

end Descent

end LargeCharacteristic

end
