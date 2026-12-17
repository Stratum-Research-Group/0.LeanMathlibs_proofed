import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.EtalePresentations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.HeightOnePrimes
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.Truncation
open AddMonoidAlgebra

universe u

section

section
variable {k κ : Type u} [CommRing k] [CommRing κ] [Algebra k κ] {r : ℕ} {Q F : AddSubmonoid (Fin r → ℤ)}

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation (F : AddSubmonoid (Fin r → ℤ)) (q : Fin r → ℤ) : AddMonoidAlgebra κ F :=
  if h : q ∈ F then single ⟨q, h⟩ 1 else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_mem {q : Fin r → ℤ} (h : q ∈ F) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation (κ := κ) F q = single ⟨q, h⟩ 1 := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation; rw [dif_pos h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_not_mem {q : Fin r → ℤ} (h : q ∉ F) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation (κ := κ) F q = 0 := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation; rw [dif_neg h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_add (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) {a b : Fin r → ℤ} (ha : a ∈ Q) (hb : b ∈ Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation (κ := κ) F (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation F a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation F b := by
  by_cases hab : a + b ∈ F
  · have haF : a ∈ F := hface a ha b hb hab
    have hbF : b ∈ F := hface b hb a ha (by rwa [add_comm])
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_mem hab, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_mem haF, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_mem hbF, single_mul_single, mul_one]
    rfl
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_not_mem hab]
    by_cases haF : a ∈ F
    · have hbF : b ∉ F := fun hbF => hab (F.add_mem haF hbF)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_not_mem hbF, mul_zero]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_not_mem haF, zero_mul]

variable (Q F) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationMonoidHom (_hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) :
    Multiplicative Q →* AddMonoidAlgebra κ F where
  toFun q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation F ((Multiplicative.toAdd q : Q) : Fin r → ℤ)
  map_one' := by
    rw [toAdd_one, ZeroMemClass.coe_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_mem F.zero_mem]; rfl
  map_mul' a b := by
    rw [toAdd_mul, AddSubmonoid.coe_add]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_add hface (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2

variable (Q F) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom (hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) :
    AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra κ F :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra κ F) Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationMonoidHom Q F hFQ hface)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom_single (hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) (q : Q) (a : k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom (k := k) (κ := κ) Q F hFQ hface (single q a) = a • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation F (q : Fin r → ℤ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom; rw [lift_single]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom_surjective (hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F)
    (hk : Function.Surjective (algebraMap k κ)) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom (k := k) (κ := κ) Q F hFQ hface) := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single f a =>
    obtain ⟨a', rfl⟩ := hk a
    refine ⟨single ⟨f, hFQ f.2⟩ a', ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_mem f.2, smul_single, Algebra.smul_def, mul_one]

end

end

section

section
variable {k κ : Type u} [CommRing k] [CommRing κ] [Algebra k κ] {r : ℕ} {Q F : AddSubmonoid (Fin r → ℤ)}
  (hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) (c : ℕ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c →+* MvPolynomial (Fin c) (AddMonoidAlgebra κ F) :=
  MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom (k := k) (κ := κ) Q F hFQ hface).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_surjective (hk : Function.Surjective (algebraMap k κ)) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap (k := k) (κ := κ) hFQ hface c) :=
  MvPolynomial.map_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom_surjective hFQ hface hk)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_C (a : AddMonoidAlgebra k Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap (κ := κ) hFQ hface c (MvPolynomial.C a) = MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom (k := k) (κ := κ) Q F hFQ hface a) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap; rw [MvPolynomial.map_C]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_X (i : Fin c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap (k := k) (κ := κ) hFQ hface c (MvPolynomial.X i) = MvPolynomial.X i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap; rw [MvPolynomial.map_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_monomial (q : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap (κ := κ) hFQ hface c (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q) = MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation F (q : Fin r → ℤ)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationAlgHom_single, one_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_monomial_of_not_mem (q : Q) (h : (q : Fin r → ℤ) ∉ F) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap (κ := κ) hFQ hface c (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q) = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_monomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_not_mem h, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_natCast (n : ℕ) (hn : (n : κ) = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap (κ := κ) hFQ hface c (n : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) = 0 := by
  rw [map_natCast, ← map_natCast (algebraMap κ (MvPolynomial (Fin c) (AddMonoidAlgebra κ F))) n, hn, map_zero]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.Truncation
