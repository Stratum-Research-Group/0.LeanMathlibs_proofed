import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesAlgebras
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.SpansOverBaseChange
universe u

section

open scoped Pointwise

section

variable {A B K KB : Type u} [CommRing A] [CommRing B] [CommRing K] [CommRing KB] [Algebra A B] [Algebra A K]
  [Algebra B KB] [Algebra A KB] [IsScalarTower A B KB]

variable (B) in
def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver (P : Submodule A KB) : Submodule B KB := Submodule.span B (P : Set KB)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver_add (P₁ P₂ : Submodule A KB) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver B (P₁ + P₂) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver B P₁ + _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver B P₂ := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver
  have h : P₁ ⊔ P₂ = Submodule.span A ((P₁ : Set KB) ∪ P₂) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [Submodule.add_eq_sup, Submodule.add_eq_sup, h, Submodule.span_span_of_tower, Submodule.span_union]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver_mul (P₁ P₂ : Submodule A KB) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver B (P₁ * P₂) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver B P₁ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver B P₂ := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver
  have h : P₁ * P₂ = Submodule.span A ((P₁ : Set KB) * (P₂ : Set KB)) := by
    rw [← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq]
  rw [h, Submodule.span_span_of_tower, Submodule.span_mul_span]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver_one : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver B (1 : Submodule A KB) = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver
  rw [Submodule.one_eq_span, Submodule.span_span_of_tower, ← Submodule.one_eq_span]

variable (B) in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange (f : K →ₐ[A] KB) (N : Submodule A K) : Submodule B KB :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver B (N.map f.toLinearMap)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_add (f : K →ₐ[A] KB) (N₁ N₂ : Submodule A K) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f (N₁ + N₂) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N₁ + _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N₂ := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange
  rw [Submodule.add_eq_sup, Submodule.map_sup, ← Submodule.add_eq_sup, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver_add]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_mul (f : K →ₐ[A] KB) (N₁ N₂ : Submodule A K) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f (N₁ * N₂) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N₁ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N₂ := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange
  rw [Submodule.map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver_mul]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_one (f : K →ₐ[A] KB) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f (1 : Submodule A K) = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange
  rw [Submodule.map_one, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver_one]

variable (B) in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChangeHom (f : K →ₐ[A] KB) : Submodule A K →* Submodule B KB where
  toFun := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f
  map_one' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_one f
  map_mul' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_mul f

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_pow (f : K →ₐ[A] KB) (N : Submodule A K) (n : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f (N ^ n) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N ^ n :=
  map_pow (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChangeHom B f) N n

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_prod (f : K →ₐ[A] KB) {ι : Type*} (s : Finset ι) (N : ι → Submodule A K) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f (∏ i ∈ s, N i) = ∏ i ∈ s, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f (N i) :=
  map_prod (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChangeHom B f) N s

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_span (f : K →ₐ[A] KB) (s : Set K) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f (Submodule.span A s) = Submodule.span B (f '' s) := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver
  rw [Submodule.map_span, Submodule.span_span_of_tower]
  rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_ofIdeal (f : K →ₐ[A] KB) (I : Ideal A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := KB) (I.map (algebraMap A B)) := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal
  rw [← Submodule.map_comp]
  have hl : f.toLinearMap ∘ₗ Algebra.linearMap A K = (Algebra.linearMap B KB).restrictScalars A ∘ₗ
      (Algebra.linearMap A B) := by
    ext
    simp [IsScalarTower.algebraMap_apply A B KB]
  rw [hl, Ideal.map, Submodule.map_span, Submodule.map_coe, Set.image_image]
  rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_baseChange_of_mem (f : K →ₐ[A] KB) {N : Submodule A K} {x : K} (hx : x ∈ N) : f x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N :=
  Submodule.subset_span (Submodule.mem_map_of_mem (f := f.toLinearMap) hx)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.integralOverSubmodule_baseChange (f : K →ₐ[A] KB) {N : Submodule A K} {x : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N) (f x) := by
  obtain ⟨n, a, ha, h⟩ := hx
  refine ⟨n, fun i => f (a i), fun i => ?_, ?_⟩
  · rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_pow]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_baseChange_of_mem f (ha i)
  · have := congrArg f h
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at this
    exact this

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_le_range {P PB : Type u} [CommRing P] [CommRing PB] [Algebra A P] [Algebra P K] [IsScalarTower A P K]
    [Algebra B PB] [Algebra PB KB] [IsScalarTower B PB KB] (f : K →ₐ[A] KB)
    (hf : ∀ p : P, ∃ q : PB, f (algebraMap P K p) = algebraMap PB KB q) {N : Submodule A K}
    (hN : N ≤ Subalgebra.toSubmodule (IsScalarTower.toAlgHom A P K).range) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N ≤ Subalgebra.toSubmodule (IsScalarTower.toAlgHom B PB KB).range := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.spanOver
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, rfl⟩ := hN hx
  obtain ⟨q, hq⟩ := hf p
  exact ⟨q, hq.symm⟩

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.SpansOverBaseChange
