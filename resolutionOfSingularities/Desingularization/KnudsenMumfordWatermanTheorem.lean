import Mathlib

namespace Desingularization.ConeComplex

def ratCone {r : ℕ} (s : Finset (Fin r → ℤ)) : Set (Fin r → ℚ) :=
  {x | ∃ a : (Fin r → ℤ) → ℚ, (∀ v, 0 ≤ a v) ∧ x = ∑ v ∈ s, a v • (fun i => (v i : ℚ))}

def toRat {r : ℕ} (v : Fin r → ℤ) : Fin r → ℚ := fun i => (v i : ℚ)

def IsFace {r : ℕ} (F V : Finset (Fin r → ℤ)) : Prop :=
  ∃ φ : (Fin r → ℤ) →+ ℤ, (∀ v ∈ V, 0 ≤ φ v) ∧ ∀ v, v ∈ F ↔ v ∈ V ∧ φ v = 0

def IsCellComplex (n : ℕ) (r : Fin n → ℕ) (V : (i : Fin n) → Finset (Fin (r i) → ℤ))
    (ℓ : (i : Fin n) → (Fin (r i) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
    (g : (j i : Fin n) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)) : Prop :=
  (∀ i, ∀ v ∈ V i, 0 < ℓ i v) ∧
  (∀ j i, le j i → Function.Injective (g j i)) ∧
  (∀ j i, le j i → ∀ (x : Fin (r i) → ℤ) (a : ℤ), a ≠ 0 → (∃ y, g j i y = a • x) → ∃ y, g j i y = x) ∧
  (∀ j i, le j i → IsFace ((V j).image (g j i)) (V i)) ∧
  (∀ j i, le j i → ∀ v ∈ V j, ℓ i (g j i v) = ℓ j v) ∧
  (∀ i (F : Finset (Fin (r i) → ℤ)), F.Nonempty → IsFace F (V i) → ∃ j, le j i ∧ (V j).image (g j i) = F) ∧
  (∀ j j' i, le j i → le j' i → (V j).image (g j i) = (V j').image (g j' i) → j = j') ∧
  (∀ k j i, le k j → le j i → le k i ∧ ∀ v ∈ V k, g k i v = g j i (g k j v))

def IsUnimodular {r : ℕ} (ℓ : (Fin r → ℤ) →+ ℤ) (c : ℕ) (s : Finset (Fin r → ℤ)) : Prop :=
  (∀ v ∈ s, ℓ v = c) ∧ LinearIndependent ℤ (fun v : s => (v : Fin r → ℤ)) ∧
  ∀ (x : Fin r → ℤ) (a : ℤ), (c : ℤ) ∣ ℓ x → a ≠ 0 →
    a • x ∈ Submodule.span ℤ (s : Set (Fin r → ℤ)) → x ∈ Submodule.span ℤ (s : Set (Fin r → ℤ))

def IsUnimodularTriangulation {r : ℕ} (V : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (c : ℕ)
    (T : Finset (Finset (Fin r → ℤ))) : Prop :=
  (∀ s ∈ T, ∀ t ⊆ s, t ∈ T) ∧
  (∀ s ∈ T, (∀ v ∈ s, toRat v ∈ ratCone V) ∧ IsUnimodular ℓ c s) ∧
  (∀ x ∈ ratCone V, ∃ s ∈ T, x ∈ ratCone s) ∧
  (∀ s ∈ T, ∀ t ∈ T, ratCone s ∩ ratCone t = ratCone (s ∩ t))

def IsStrictlyConcave {r : ℕ} (T : Finset (Finset (Fin r → ℤ))) (ω : (Fin r → ℤ) → ℤ) : Prop :=
  ∀ s ∈ T, (∀ t ∈ T, s ⊆ t → t = s) →
    ∃ m : (Fin r → ℤ) →+ ℤ, (∀ v ∈ s, m v = ω v) ∧ ∀ t ∈ T, ∀ v ∈ t, v ∉ s → ω v < m v

def KnudsenMumfordWaterman : Prop :=
  ∀ (n : ℕ) (r : Fin n → ℕ) (V : (i : Fin n) → Finset (Fin (r i) → ℤ))
    (ℓ : (i : Fin n) → (Fin (r i) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
    (g : (j i : Fin n) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)),
    IsCellComplex n r V ℓ le g →
    ∃ (c : ℕ) (T : (i : Fin n) → Finset (Finset (Fin (r i) → ℤ))) (ω : (i : Fin n) → (Fin (r i) → ℤ) → ℤ),
      1 ≤ c ∧
      (∀ i, IsUnimodularTriangulation (V i) (ℓ i) c (T i)) ∧
      (∀ i, IsStrictlyConcave (T i) (ω i)) ∧
      (∀ j i, le j i → ∀ s ∈ T j, s.image (g j i) ∈ T i) ∧
      (∀ j i, le j i → ∀ t ∈ T i, (∀ v ∈ t, toRat v ∈ ratCone ((V j).image (g j i))) →
        ∃ s ∈ T j, s.image (g j i) = t) ∧
      (∀ j i, le j i → ∀ s ∈ T j, ∀ v ∈ s, ω i (g j i v) = ω j v)

end Desingularization.ConeComplex
