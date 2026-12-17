import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.GradedMonomialNakayama
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts

universe u

namespace GradedNakayamaSpan

theorem pow_of_one_of_mul {S : Type*} [CommRing S] (E : S → Prop) (hE1 : E 1) (hEm : ∀ x y, E x → E y → E (x * y))
    {u : S} (hu : E u) (n : ℕ) : E (u ^ n) := by
  induction n with
  | zero => simpa using hE1
  | succ n ih =>
    rw [pow_succ]
    exact hEm _ _ ih hu

theorem exists_map_eq_mul_of_mem_span {S₁ A : Type*} [CommRing S₁] [CommRing A] (q : S₁ →+* A) (E : S₁ → Prop) (hE1 : E 1)
    (hEm : ∀ x y, E x → E y → E (x * y)) (u : S₁) (hEu : E u)
    (hloc : ∀ a : A, ∃ (y : S₁) (n : ℕ), q y = a * q u ^ n) (G : Set S₁) (μs : Set A)
    (hμ : ∀ μ ∈ μs, ∃ g ∈ Ideal.span G, ∃ c, E c ∧ q g = μ * q c) :
    ∀ x ∈ Ideal.span μs, ∃ g ∈ Ideal.span G, ∃ c, E c ∧ q g = x * q c := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hμ x hx
  | zero => exact ⟨0, Ideal.zero_mem _, 1, hE1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g₁, hg₁, c₁, hc₁, e₁⟩ := hx
    obtain ⟨g₂, hg₂, c₂, hc₂, e₂⟩ := hy
    refine ⟨g₁ * c₂ + g₂ * c₁,
      Ideal.add_mem _ (Ideal.mul_mem_right _ _ hg₁) (Ideal.mul_mem_right _ _ hg₂),
      c₁ * c₂, hEm _ _ hc₁ hc₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, map_mul]
    ring
  | smul a x _ hx =>
    obtain ⟨g, hg, c, hc, e⟩ := hx
    obtain ⟨y, n, hy⟩ := hloc a
    refine ⟨y * g, Ideal.mul_mem_left _ _ hg, u ^ n * c,
      hEm _ _ (pow_of_one_of_mul E hE1 hEm hEu n) hc, ?_⟩
    rw [map_mul, map_mul, hy, e, map_pow, smul_eq_mul]
    ring

theorem exists_mul_mem_span_sup_of_gradedMonomialNakayama (hN : GradedMonomialNakayama.{u}) {S₁ A : Type u} [CommRing S₁] [CommRing A] [IsNoetherianRing A]
    (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜] (X : Finset A) (ν : Aˣ) (d : ℕ)
    (hX : ∀ x ∈ X, ∃ i, x ∈ 𝒜 i) (hd : 1 ≤ d) (hν : (ν : A) ∈ 𝒜 d)
    (hc : ∀ (i : ℤ) (c : A), c ∈ 𝒜 i → ∃ (k : ℤ) (c₀ : A), c₀ ∈ 𝒜 0 ∧
      c - c₀ * ((ν ^ k : Aˣ) : A) ∈ Ideal.span (X : Set A))
    (q : S₁ →+* A) (E : S₁ → Prop) (hE1 : E 1) (hEm : ∀ x y, E x → E y → E (x * y)) (u : S₁) (hEu : E u)
    (hloc : ∀ a : A, ∃ (y : S₁) (n : ℕ), q y = a * q u ^ n)
    (I : Ideal S₁) (hker : ∀ y, q y = 0 → ∃ n : ℕ, y * u ^ n ∈ I)
    (hEX : ∀ (y : S₁) (n : ℕ), q y - q u ^ n ∈ Ideal.span (X : Set A) → E y)
    (l : ℤ) (G : Set S₁)
    (hmono : ∀ μ ∈ monomials X ν, μ ∈ 𝒜 l → ∃ g ∈ Ideal.span G, ∃ c, E c ∧ q g = μ * q c)
    (z : S₁) (hz : q z ∈ 𝒜 l) :
    ∃ f, E f ∧ z * f ∈ Ideal.span G ⊔ I := by
  obtain ⟨f₀, -, hf₀1, μs, hμs, hf⟩ := hN A 𝒜 X ν d hX hd hν hc l
  obtain ⟨g, hg, c, hcE, hgc⟩ := exists_map_eq_mul_of_mem_span q E hE1 hEm u hEu hloc G (μs : Set A)
    (fun μ hμ => hmono μ (hμs μ hμ).2 (hμs μ hμ).1) (f₀ * q z) (hf _ hz)
  obtain ⟨y₀, n₀, hy₀⟩ := hloc f₀
  have hE₀ : E y₀ := by
    refine hEX y₀ n₀ ?_
    have h1 : q y₀ - q u ^ n₀ = (f₀ - 1) * q u ^ n₀ := by
      rw [hy₀]
      ring
    rw [h1]
    exact Ideal.mul_mem_right _ _ hf₀1
  obtain ⟨m, hm⟩ := hker (y₀ * z * c - g * u ^ n₀) (by
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, hy₀, hgc]
    ring)
  refine ⟨y₀ * c * u ^ m, hEm _ _ (hEm _ _ hE₀ hcE) (pow_of_one_of_mul E hE1 hEm hEu m), ?_⟩
  have h2 : z * (y₀ * c * u ^ m) = g * u ^ (n₀ + m) + (y₀ * z * c - g * u ^ n₀) * u ^ m := by
    ring
  rw [h2]
  exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hg) hm

end GradedNakayamaSpan

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts
