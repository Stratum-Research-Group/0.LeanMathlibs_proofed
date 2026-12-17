import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.AdjoiningInverses
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
namespace Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.Divisibility
universe u

section

variable {k L : Type u} [Field k] [CommRing L] [Algebra k L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.exists_pow_mul_mem_span (R₁ : Subalgebra k L) {t s : L} (ht : t ∈ R₁) (hts : t * s = 1) (G : Set L) {x : L}
    (hx : x ∈ Submodule.span (Algebra.adjoin k ((R₁ : Set L) ∪ {s})) G) :
    ∃ M : ℕ, t ^ M * x ∈ Submodule.span R₁ G := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨M, hM⟩ := hy
    obtain ⟨N, hN⟩ := hz
    refine ⟨M + N, ?_⟩
    have e : t ^ (M + N) * (y + z) = (⟨t ^ N, R₁.pow_mem ht N⟩ : R₁) • (t ^ M * y) +
        (⟨t ^ M, R₁.pow_mem ht M⟩ : R₁) • (t ^ N * z) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hM) (Submodule.smul_mem _ _ hN)
  | smul a y _ hy =>
    obtain ⟨M, hM⟩ := hy
    obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin R₁ ht hts a.2
    refine ⟨M + N, ?_⟩
    have e : t ^ (M + N) * (a • y) = (⟨(a : L) * t ^ N, hN⟩ : R₁) • (t ^ M * y) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ hM

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.uniformizer_dvd (R₁ R₂ : Subalgebra k L) {t s : L} (ht : t ∈ R₁) (hts : t * s = 1)
    (hov : Algebra.adjoin k ((R₁ : Set L) ∪ R₂) = Algebra.adjoin k ((R₁ : Set L) ∪ {s})) (G : Set L)
    {π₁ π₂ : L} (hrad : ∀ x ∈ R₁, ∀ m : ℕ, x ^ m ∈ Submodule.span R₁ G → x ∈ Submodule.span R₁ {π₁})
    (hπ₂ : π₂ ∈ R₂) (hpow : ∃ m : ℕ, π₂ ^ m ∈ Submodule.span R₂ G) :
    ∃ v ∈ Algebra.adjoin k ((R₁ : Set L) ∪ R₂), π₂ = v * π₁ := by
  obtain ⟨m₀, hm₀⟩ := hpow
  set R₁₂ := Algebra.adjoin k ((R₁ : Set L) ∪ {s}) with hR₁₂
  have h2le : ∀ x ∈ R₂, x ∈ R₁₂ := fun x hx => hov ▸ Algebra.subset_adjoin (Or.inr hx)
  have hs : s ∈ R₁₂ := Algebra.subset_adjoin (Or.inr rfl)
  have hm : π₂ ^ (m₀ + 1) ∈ Submodule.span R₁₂ G := by
    have h : π₂ ^ m₀ ∈ Submodule.span R₁₂ G := by
      refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span R₁₂ G) (fun y hy => Submodule.subset_span hy)
        (Submodule.zero_mem _) (fun x y _ _ hx hy => Submodule.add_mem _ hx hy) (fun a x _ hx => ?_) hm₀
      have e : a • x = (⟨(a : L), h2le _ a.2⟩ : R₁₂) • x := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hx
    rw [pow_succ]
    have e : π₂ ^ m₀ * π₂ = (⟨π₂, h2le _ hπ₂⟩ : R₁₂) • π₂ ^ m₀ := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ _ h
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.exists_pow_mul_mem_span R₁ ht hts G hm
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin R₁ ht hts (h2le _ hπ₂)
  set N₀ := M + N
  have hx₀ : π₂ * t ^ N₀ ∈ R₁ := by
    have e : π₂ * t ^ N₀ = (π₂ * t ^ N) * t ^ M := by rw [pow_add]; ring
    rw [e]
    exact R₁.mul_mem hN (R₁.pow_mem ht M)
  have hpow' : (π₂ * t ^ N₀) ^ (m₀ + 1) ∈ Submodule.span R₁ G := by
    have e : (π₂ * t ^ N₀) ^ (m₀ + 1) = (⟨t ^ (N₀ * (m₀ + 1) - M), R₁.pow_mem ht _⟩ : R₁) •
        (t ^ M * π₂ ^ (m₀ + 1)) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_pow, ← pow_mul]
      have hle : M ≤ N₀ * (m₀ + 1) := by
        show M ≤ (M + N) * (m₀ + 1)
        nlinarith
      calc π₂ ^ (m₀ + 1) * t ^ (N₀ * (m₀ + 1))
          = π₂ ^ (m₀ + 1) * (t ^ (N₀ * (m₀ + 1) - M) * t ^ M) := by
            rw [← pow_add, Nat.sub_add_cancel hle]
        _ = t ^ (N₀ * (m₀ + 1) - M) * (t ^ M * π₂ ^ (m₀ + 1)) := by ring
    rw [e]
    exact Submodule.smul_mem _ _ hM
  have hdiv := hrad _ hx₀ _ hpow'
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hdiv
  refine ⟨(y : L) * s ^ N₀, ?_, ?_⟩
  · rw [hov]
    exact R₁₂.mul_mem (Algebra.subset_adjoin (Or.inl y.2)) (R₁₂.pow_mem hs _)
  · have e1 : (y : L) * π₁ = π₂ * t ^ N₀ := by rw [← hy]; rfl
    calc π₂ = π₂ * t ^ N₀ * s ^ N₀ := by rw [mul_assoc, ← mul_pow, hts, one_pow, mul_one]
      _ = (y : L) * π₁ * s ^ N₀ := by rw [e1]
      _ = (y : L) * s ^ N₀ * π₁ := by ring

end

end Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.Divisibility
