import Mathlib
open scoped nonZeroDivisors

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

variable {A G O : Type u} [CommRing A] [CommRing G] [CommRing O]

theorem chart_coe_eq (X : Subalgebra A (FractionRing A)) (β : A →+* O) (hβ : A⁰ ≤ O⁰.comap β)
    (lam : FractionRing A →+* FractionRing O) (hlam : ∀ a, lam (algebraMap A _ a) = algebraMap O _ (β a))
    (ψ : X →+* O) (hψ : ∀ a, ψ (algebraMap A X a) = β a) (x : X) :
    lam (x : FractionRing A) = algebraMap O (FractionRing O) (ψ x) := by
  obtain ⟨⟨a, t⟩, hx⟩ := IsLocalization.mk'_surjective A⁰ (x : FractionRing A)
  have hxt : (x : FractionRing A) * algebraMap A _ (t : A) = algebraMap A _ a := by
    rw [← hx, IsLocalization.mk'_spec]
  have hX : x * algebraMap A X (t : A) = algebraMap A X a := by
    apply Subtype.ext
    simpa using hxt
  have h1 := congrArg ψ hX
  rw [map_mul, hψ, hψ] at h1
  have h2 := congrArg lam hxt
  rw [map_mul, hlam, hlam] at h2
  have hu : IsUnit (algebraMap O (FractionRing O) (β t)) :=
    IsLocalization.map_units (FractionRing O) (⟨β t, hβ t.2⟩ : O⁰)
  refine hu.mul_left_injective ?_
  dsimp only
  rw [h2, ← map_mul, h1]

theorem span_le_of_agree (β₁ β₂ : A →+* G) (φ₁ φ₂ : FractionRing A →+* FractionRing G)
    (hφ₁ : ∀ a, φ₁ (algebraMap A _ a) = algebraMap G _ (β₁ a))
    (hφ₂ : ∀ a, φ₂ (algebraMap A _ a) = algebraMap G _ (β₂ a))
    (X₁ X₂ : Subalgebra A (FractionRing A)) (N₁ N₂ : Set (FractionRing A))
    (hN₂ : N₂ ⊆ X₂) (g : G →+* O) (hg : G⁰ ≤ O⁰.comap g)
    (hβ₁ : A⁰ ≤ O⁰.comap (g.comp β₁)) (hβ₂ : A⁰ ≤ O⁰.comap (g.comp β₂))
    (ψ₁ : X₁ →+* O) (ψ₂ : X₂ →+* O) (hψ₁ : ∀ a, ψ₁ (algebraMap A X₁ a) = g (β₁ a))
    (hψ₂ : ∀ a, ψ₂ (algebraMap A X₂ a) = g (β₂ a)) (s : G) (hs : IsUnit (g s))
    (hagree : ∀ z ∈ Submodule.span (Algebra.adjoin G ((φ₁ '' (X₁ : Set (FractionRing A))) ∪
        φ₂ '' (X₂ : Set (FractionRing A)))) (φ₁ '' N₁),
      s • z ∈ Submodule.span (Algebra.adjoin G ((φ₁ '' (X₁ : Set (FractionRing A))) ∪
        φ₂ '' (X₂ : Set (FractionRing A)))) (φ₂ '' N₂)) :
    Ideal.span (ψ₁ '' ((↑) ⁻¹' N₁)) ≤ Ideal.span (ψ₂ '' ((↑) ⁻¹' N₂)) := by
  set C := Algebra.adjoin G ((φ₁ '' (X₁ : Set (FractionRing A))) ∪ φ₂ '' (X₂ : Set (FractionRing A)))
  let lam : FractionRing G →+* FractionRing O := IsLocalization.map (FractionRing O) g hg
  have hlam : ∀ r, lam (algebraMap G _ r) = algebraMap O _ (g r) := fun r => IsLocalization.map_eq _ _
  let ι := algebraMap O (FractionRing O)
  have hinj : Function.Injective ι := IsFractionRing.injective O (FractionRing O)
  have e₁ : ∀ x : X₁, lam (φ₁ x) = ι (ψ₁ x) := fun x =>
    chart_coe_eq X₁ (g.comp β₁) hβ₁ (lam.comp φ₁) (fun a => by simp [hφ₁, hlam]) ψ₁ hψ₁ x
  have e₂ : ∀ x : X₂, lam (φ₂ x) = ι (ψ₂ x) := fun x =>
    chart_coe_eq X₂ (g.comp β₂) hβ₂ (lam.comp φ₂) (fun a => by simp [hφ₂, hlam]) ψ₂ hψ₂ x
  have hC : ∀ c ∈ C, lam c ∈ Set.range ι := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨ψ₁ ⟨x, hx⟩, (e₁ ⟨x, hx⟩).symm⟩
      · exact ⟨ψ₂ ⟨x, hx⟩, (e₂ ⟨x, hx⟩).symm⟩
    | algebraMap r => exact ⟨g r, (hlam r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, map_mul, ha, hb]⟩
  set J := Ideal.span (ψ₂ '' ((↑) ⁻¹' N₂))
  have hspan : ∀ w ∈ Submodule.span C (φ₂ '' N₂), ∃ o ∈ J, lam w = ι o := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨ψ₂ ⟨m, hN₂ hm⟩, Ideal.subset_span ⟨⟨m, hN₂ hm⟩, hm, rfl⟩, e₂ ⟨m, hN₂ hm⟩⟩
    | zero => exact ⟨0, J.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      exact ⟨a + b, J.add_mem ha hb, by rw [map_add, map_add, hax, hby]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨o, ho⟩ := hC c c.2
      refine ⟨o * a, J.mul_mem_left o ha, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_mul, hax, ho]
  rw [Ideal.span_le]
  rintro _ ⟨n, hn, rfl⟩
  have hz := hagree _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  obtain ⟨o, ho, he⟩ := hspan _ hz
  rw [Algebra.smul_def, map_mul, hlam, e₁] at he
  rw [← map_mul] at he
  have h := hinj he
  obtain ⟨u, hu⟩ := hs
  have : ψ₁ n = ↑u⁻¹ * o := by rw [← h, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact J.mul_mem_left _ ho

end Desingularization.FunctorialResolution.CanonicalBlowupTower
