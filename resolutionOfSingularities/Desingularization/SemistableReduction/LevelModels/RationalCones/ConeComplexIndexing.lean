import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman

namespace Desingularization.SemistableReduction.LevelSubrings

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

def IsConeComplexIndexed {ι : Type*} (r : ι → ℕ) (V : (i : ι) → Finset (Fin (r i) → ℤ))
    (ℓ : (i : ι) → (Fin (r i) → ℤ) →+ ℤ) (le : ι → ι → Prop)
    (g : (j i : ι) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)) : Prop :=
  (∀ i, ∀ v ∈ V i, 0 < ℓ i v) ∧
  (∀ j i, le j i → Function.Injective (g j i)) ∧
  (∀ j i, le j i → ∀ (x : Fin (r i) → ℤ) (a : ℤ), a ≠ 0 → (∃ y, g j i y = a • x) → ∃ y, g j i y = x) ∧
  (∀ j i, le j i → IsFaceOf ((V j).image (g j i)) (V i)) ∧
  (∀ j i, le j i → ∀ v ∈ V j, ℓ i (g j i v) = ℓ j v) ∧
  (∀ i (F : Finset (Fin (r i) → ℤ)), F.Nonempty → IsFaceOf F (V i) →
    ∃ j, le j i ∧ (V j).image (g j i) = F) ∧
  (∀ j j' i, le j i → le j' i → (V j).image (g j i) = (V j').image (g j' i) → j = j') ∧
  (∀ k j i, le k j → le j i → le k i ∧ ∀ v ∈ V k, g k i v = g j i (g k j v))

theorem IsConeComplexIndexed.comap {ι κ : Type*} (e : κ ≃ ι) {r : ι → ℕ} {V : (i : ι) → Finset (Fin (r i) → ℤ)}
    {ℓ : (i : ι) → (Fin (r i) → ℤ) →+ ℤ} {le : ι → ι → Prop}
    {g : (j i : ι) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)} (h : IsConeComplexIndexed r V ℓ le g) :
    IsConeComplexIndexed (fun x => r (e x)) (fun x => V (e x)) (fun x => ℓ (e x)) (fun y x => le (e y) (e x))
      (fun y x => g (e y) (e x)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun x => h1 (e x), fun y x => h2 (e y) (e x), fun y x => h3 (e y) (e x),
    fun y x => h4 (e y) (e x), fun y x => h5 (e y) (e x), ?_, ?_, fun z y x => h8 (e z) (e y) (e x)⟩
  · intro x F hF hfF
    obtain ⟨p, hp, hpF⟩ := h6 (e x) F hF hfF
    obtain ⟨y, rfl⟩ := e.surjective p
    exact ⟨y, hp, hpF⟩
  · intro y y' x hy hy' himg
    exact e.injective (h7 _ _ _ hy hy' himg)

section

variable {ι : Type*} [DecidableEq ι] {κ : ι → Type*} (r : (i : ι) → κ i → ℕ)

def sigmaHeight : (Σ i, κ i) → ℕ := fun a => r a.1 a.2

variable {r}

def sigmaFaceLE (le : (i : ι) → κ i → κ i → Prop) : (Σ i, κ i) → (Σ i, κ i) → Prop
  | ⟨i, j'⟩, ⟨i', j⟩ => if hh : i = i' then (by subst hh; exact le i j' j) else False

def sigmaFaceMap (g : (i : ι) → (j i' : κ i) → (Fin (r i j) → ℤ) →+ (Fin (r i i') → ℤ)) :
    (a b : Σ i, κ i) → (Fin (sigmaHeight r a) → ℤ) →+ (Fin (sigmaHeight r b) → ℤ)
  | ⟨i, j'⟩, ⟨i', j⟩ => if hh : i = i' then (by subst hh; exact g i j' j) else 0

variable {le : (i : ι) → κ i → κ i → Prop}
  {g : (i : ι) → (j i' : κ i) → (Fin (r i j) → ℤ) →+ (Fin (r i i') → ℤ)}

@[simp] theorem sigmaFaceLE_mk (i : ι) (j' j : κ i) : sigmaFaceLE le ⟨i, j'⟩ ⟨i, j⟩ ↔ le i j' j := by
  simp [sigmaFaceLE]

theorem fst_eq_of_sigmaFaceLE {a b : Σ i, κ i} (h : sigmaFaceLE le a b) : a.1 = b.1 := by
  obtain ⟨i, j'⟩ := a
  obtain ⟨i', j⟩ := b
  by_contra hh
  simp [sigmaFaceLE, hh] at h

@[simp] theorem sigmaFaceMap_mk (i : ι) (j' j : κ i) : sigmaFaceMap (r := r) g ⟨i, j'⟩ ⟨i, j⟩ = g i j' j := by
  unfold sigmaFaceMap
  exact dif_pos rfl

end

def castAddEquiv {a b : ℕ} (h : a = b) : (Fin a → ℤ) ≃+ (Fin b → ℤ) := by subst h; exact AddEquiv.refl _

@[simp] theorem castAddEquiv_self {a : ℕ} (h : a = a) : castAddEquiv h = AddEquiv.refl _ := rfl

section

variable {ι : Type*} [DecidableEq ι] {κ : ι → Type*} {r : (i : ι) → κ i → ℕ}
  {V : (i : ι) → (j : κ i) → Finset (Fin (r i j) → ℤ)}
  {ℓ : (i : ι) → (j : κ i) → (Fin (r i j) → ℤ) →+ ℤ}
  {le : (i : ι) → κ i → κ i → Prop}
  {g : (i : ι) → (j i' : κ i) → (Fin (r i j) → ℤ) →+ (Fin (r i i') → ℤ)}

theorem IsConeComplexIndexed.sigma (h : ∀ i, IsConeComplexIndexed (r i) (V i) (ℓ i) (le i) (g i)) :
    IsConeComplexIndexed (sigmaHeight r) (fun a => V a.1 a.2) (fun a => ℓ a.1 a.2) (sigmaFaceLE le) (sigmaFaceMap g) := by
  refine ⟨fun a v hv => (h a.1).1 a.2 v hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j'⟩ ⟨i', j⟩ hl
    obtain rfl : i = i' := fst_eq_of_sigmaFaceLE hl
    rw [sigmaFaceLE_mk] at hl
    rw [sigmaFaceMap_mk]
    exact (h i).2.1 j' j hl
  · rintro ⟨i, j'⟩ ⟨i', j⟩ hl
    obtain rfl : i = i' := fst_eq_of_sigmaFaceLE hl
    rw [sigmaFaceLE_mk] at hl
    rw [sigmaFaceMap_mk]
    exact (h i).2.2.1 j' j hl
  · rintro ⟨i, j'⟩ ⟨i', j⟩ hl
    obtain rfl : i = i' := fst_eq_of_sigmaFaceLE hl
    rw [sigmaFaceLE_mk] at hl
    rw [sigmaFaceMap_mk]
    exact (h i).2.2.2.1 j' j hl
  · rintro ⟨i, j'⟩ ⟨i', j⟩ hl
    obtain rfl : i = i' := fst_eq_of_sigmaFaceLE hl
    rw [sigmaFaceLE_mk] at hl
    rw [sigmaFaceMap_mk]
    exact (h i).2.2.2.2.1 j' j hl
  · rintro ⟨i, j⟩ F hF hfF
    obtain ⟨j', hl, himg⟩ := (h i).2.2.2.2.2.1 j F hF hfF
    exact ⟨⟨i, j'⟩, (sigmaFaceLE_mk _ _ _).2 hl, by rw [sigmaFaceMap_mk]; exact himg⟩
  · rintro ⟨i1, j1⟩ ⟨i2, j2⟩ ⟨i, j⟩ hl1 hl2 himg
    obtain rfl : i1 = i := fst_eq_of_sigmaFaceLE hl1
    obtain rfl : i2 = i1 := fst_eq_of_sigmaFaceLE hl2
    rw [sigmaFaceLE_mk] at hl1 hl2
    rw [sigmaFaceMap_mk, sigmaFaceMap_mk] at himg
    rw [(h _).2.2.2.2.2.2.1 j1 j2 j hl1 hl2 himg]
  · rintro ⟨ik, k⟩ ⟨ij, j⟩ ⟨i, l⟩ hkj hji
    obtain rfl : ik = ij := fst_eq_of_sigmaFaceLE hkj
    obtain rfl : ik = i := fst_eq_of_sigmaFaceLE hji
    rw [sigmaFaceLE_mk] at hkj hji
    obtain ⟨a, b⟩ := (h _).2.2.2.2.2.2.2 k j l hkj hji
    refine ⟨(sigmaFaceLE_mk _ _ _).2 a, ?_⟩
    intro v hv
    simp only [sigmaFaceMap_mk]
    exact b v hv

end

end Desingularization.SemistableReduction.LevelSubrings
