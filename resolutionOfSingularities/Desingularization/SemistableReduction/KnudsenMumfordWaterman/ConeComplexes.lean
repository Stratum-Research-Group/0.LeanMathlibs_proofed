import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman

namespace Desingularization.SemistableReduction.RationalConeComplexes

abbrev RatVec (r : ℕ) : Type := Fin r → ℚ

abbrev LinearForm (r : ℕ) : Type := RatVec r →ₗ[ℚ] ℚ

def IsIntegral {r : ℕ} (p : RatVec r) : Prop := ∀ i, ∃ k : ℤ, p i = k

def finiteCone {r : ℕ} (S : Finset (RatVec r)) : Set (RatVec r) :=
  {x | ∃ a : RatVec r → ℚ, (∀ v, 0 ≤ a v) ∧ x = ∑ v ∈ S, a v • v}

def halfOpenBox {r : ℕ} (S : Finset (RatVec r)) : Set (RatVec r) :=
  {x | ∃ a : RatVec r → ℚ, (∀ v, 0 ≤ a v ∧ a v < 1) ∧ x = ∑ v ∈ S, a v • v}

def IsLinearIndep {r : ℕ} (S : Finset (RatVec r)) : Prop := LinearIndepOn ℚ id (S : Set (RatVec r))

abbrev ratSpan {r : ℕ} (S : Finset (RatVec r)) : Submodule ℚ (RatVec r) := Submodule.span ℚ (S : Set (RatVec r))

abbrev intSpan {r : ℕ} (S : Finset (RatVec r)) : AddSubgroup (RatVec r) := AddSubgroup.closure (S : Set (RatVec r))

def IsPointed {r : ℕ} (B : Finset (RatVec r)) : Prop := ∃ l : LinearForm r, ∀ a ∈ B, 0 < l a

def IsMajorant {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ) (m : LinearForm r) : Prop := ∀ a ∈ B, g a ≤ m a

def IsContactSet {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ) (m : LinearForm r) (C : Finset (RatVec r)) : Prop :=
  IsMajorant B g m ∧ ∀ a, a ∈ C ↔ a ∈ B ∧ m a = g a

def IsFullContactSet {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ) (C : Finset (RatVec r)) : Prop :=
  (∃ m, IsContactSet B g m C) ∧ ratSpan C = ratSpan B

def IsTight {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ) (S : Finset (RatVec r)) : Prop :=
  S ⊆ B ∧ ∃ m, IsMajorant B g m ∧ ∀ a ∈ S, m a = g a

def IsSimplicial {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ) : Prop := ∀ S, IsTight B g S → IsLinearIndep S

def FarkasLemma : Prop := ∀ (r : ℕ) (S : Finset (RatVec r)) (p : RatVec r), p ∉ finiteCone S →
  ∃ u : LinearForm r, (∀ a ∈ S, 0 ≤ u a) ∧ u p < 0

def NotTightOfSmallerCombination : Prop := ∀ (r : ℕ) (B S : Finset (RatVec r)) (g : RatVec r → ℚ) (α lam : RatVec r → ℚ), S ⊆ B →
  (∀ a, 0 ≤ α a) → (∀ a, 0 ≤ lam a) → ∑ a ∈ S, α a • a = ∑ a ∈ B, lam a • a →
  ∑ a ∈ S, α a * g a < ∑ a ∈ B, lam a * g a → ¬ IsTight B g S

def ExistsFullContactLeOfMajorant : Prop := ∀ (r : ℕ) (B : Finset (RatVec r)) (g : RatVec r → ℚ) (m : LinearForm r) (p : RatVec r),
  IsMajorant B g m → p ∈ finiteCone B →
  ∃ (m' : LinearForm r) (C : Finset (RatVec r)), IsContactSet B g m' C ∧ ratSpan C = ratSpan B ∧
    (∀ a ∈ B, m a = g a → a ∈ C) ∧ m' p ≤ m p

def ExistsFullContactSetMemCone : Prop := ∀ (r : ℕ) (B : Finset (RatVec r)) (g : RatVec r → ℚ) (p : RatVec r), IsPointed B → p ∈ finiteCone B →
  ∃ C, IsFullContactSet B g C ∧ p ∈ finiteCone C

def TightIffTightFace : Prop := ∀ (r : ℕ) (B B₀ S : Finset (RatVec r)) (g : RatVec r → ℚ) (u : LinearForm r), (∀ a ∈ B, 0 ≤ u a) →
  (∀ a, a ∈ B₀ ↔ a ∈ B ∧ u a = 0) → S ⊆ B₀ → (IsTight B g S ↔ IsTight B₀ g S)

def TightIffTightImage : Prop := ∀ (r r' : ℕ) (f : RatVec r →ₗ[ℚ] RatVec r') (B S : Finset (RatVec r)) (g : RatVec r → ℚ)
  (g' : RatVec r' → ℚ), Function.Injective f → (∀ a ∈ B, g' (f a) = g a) →
  (IsTight B g S ↔ S ⊆ B ∧ IsTight (B.image f) g' (S.image f))

def TightSubsetContactOfPerturbation : Prop := ∀ (r : ℕ) (B : Finset (RatVec r)) (g : RatVec r → ℚ) (D : Finset (Finset (RatVec r))),
  (∀ C ∈ D, ∃ m, IsContactSet B g m C) → (∀ p ∈ finiteCone B, ∃ C ∈ D, p ∈ finiteCone C) →
  ∃ δ : ℚ, 0 < δ ∧ ∀ g' : RatVec r → ℚ, (∀ a ∈ B, |g' a - g a| ≤ δ) →
    ∀ S, IsTight B g' S → ∃ C ∈ D, S ⊆ C

def TightContactOfPerturbation : Prop := ∀ (r : ℕ) (B C S : Finset (RatVec r)) (g η : RatVec r → ℚ) (ε : ℚ) (m : LinearForm r),
  IsContactSet B g m C → 0 < ε → S ⊆ C → IsTight B (fun a => g a + ε * η a) S → IsTight C η S

def ConeInterEqConeInterOfTight : Prop := ∀ (r : ℕ) (B S S' : Finset (RatVec r)) (g : RatVec r → ℚ), IsSimplicial B g →
  IsTight B g S → IsTight B g S' → finiteCone S ∩ finiteCone S' = finiteCone (S ∩ S')

def IsCoordinates {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ) (p : RatVec r) (a : RatVec r → ℚ) : Prop :=
  (∀ v, 0 ≤ a v) ∧ (∀ v, v ∉ B → a v = 0) ∧ IsTight B g (B.filter fun v => 0 < a v) ∧
    p = ∑ v ∈ B, a v • v

def ExistsUniqueCoordinates : Prop := ∀ (r : ℕ) (B : Finset (RatVec r)) (g : RatVec r → ℚ) (p : RatVec r), IsPointed B →
  IsSimplicial B g → p ∈ finiteCone B → ∃! a, IsCoordinates B g p a

def MemConeIffSupportSubset : Prop := ∀ (r : ℕ) (B ρ : Finset (RatVec r)) (g : RatVec r → ℚ) (p : RatVec r) (a : RatVec r → ℚ),
  IsSimplicial B g → IsCoordinates B g p a → IsTight B g ρ → (p ∈ finiteCone ρ ↔ ∀ v, 0 < a v → v ∈ ρ)

def CoordinateSumLeContactForm : Prop := ∀ (r : ℕ) (B C : Finset (RatVec r)) (g : RatVec r → ℚ) (p : RatVec r) (a : RatVec r → ℚ) (m : LinearForm r),
  IsSimplicial B g → IsCoordinates B g p a → IsContactSet B g m C →
  ∑ v ∈ B, a v * g v ≤ m p ∧ (∑ v ∈ B, a v * g v = m p ↔ p ∈ finiteCone C)

def ExistsStrictMajorantOfTight : Prop := ∀ (r : ℕ) (B S : Finset (RatVec r)) (g : RatVec r → ℚ), IsSimplicial B g → IsTight B g S →
  ∃ m : LinearForm r, (∀ a ∈ S, m a = g a) ∧ ∀ a ∈ B, a ∉ S → g a < m a

structure RationalConeComplex (n : ℕ) (r : Fin n → ℕ) where
  V : (i : Fin n) → Finset (RatVec (r i))
  l : (i : Fin n) → LinearForm (r i)
  le : Fin n → Fin n → Prop
  g : (j i : Fin n) → RatVec (r j) →ₗ[ℚ] RatVec (r i)

def RationalConeComplex.cellCone {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (i : Fin n) : Set (RatVec (r i)) := finiteCone (X.V i)

def RationalConeComplex.faceCone {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (j i : Fin n) : Set (RatVec (r i)) := X.g j i '' X.cellCone j

def RationalConeComplex.nonzeroLatticePoints {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (i : Fin n) : Set (RatVec (r i)) :=
  {p | IsIntegral p ∧ p ∈ X.cellCone i ∧ p ≠ 0}

structure RationalConeComplex.IsAdmissible {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) : Prop where
  pos : ∀ i, ∀ v ∈ X.V i, 0 < X.l i v
  vint : ∀ i, ∀ v ∈ X.V i, IsIntegral v
  lint : ∀ i p, IsIntegral p → ∃ k : ℤ, X.l i p = k
  gint : ∀ j i, X.le j i → ∀ p, IsIntegral p → IsIntegral (X.g j i p)
  inj : ∀ j i, X.le j i → Function.Injective (X.g j i)
  hl : ∀ j i, X.le j i → ∀ p ∈ ratSpan (X.V j), X.l i (X.g j i p) = X.l j p
  comp : ∀ k j i, X.le k j → X.le j i → X.le k i ∧ ∀ p ∈ ratSpan (X.V k), X.g k i p = X.g j i (X.g k j p)
  fn : ∀ j i, X.le j i → ∃ u : LinearForm (r i), (∀ p ∈ X.cellCone i, 0 ≤ u p) ∧ ∀ p ∈ X.cellCone i, (u p = 0 ↔ p ∈ X.faceCone j i)
  isIntegralOfIntegralTransition : ∀ j i, X.le j i → ∀ q ∈ X.cellCone j, IsIntegral (X.g j i q) → IsIntegral q
  vface : ∀ j i, X.le j i → ∀ v, v ∈ (X.V j).image (X.g j i) ↔ v ∈ X.V i ∧ v ∈ X.faceCone j i
  home : ∃ (H : Type) (home : (i : Fin n) → RatVec (r i) → H),
    (∀ i, Set.InjOn (home i) (X.nonzeroLatticePoints i)) ∧
    (∀ k i, X.le k i → ∀ q ∈ X.nonzeroLatticePoints k, home i (X.g k i q) = home k q) ∧
    (∀ i i', ∀ p ∈ X.nonzeroLatticePoints i, ∀ p' ∈ X.nonzeroLatticePoints i', home i p = home i' p' → X.l i p = X.l i' p')

def RationalConeComplex.lattice {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (i : Fin n) (c : ℕ) : Set (RatVec (r i)) :=
  {p | IsIntegral p ∧ ∃ k : ℤ, X.l i p = c * k}

def RationalConeComplex.HasCompatibleUnimodularTriangulation {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) : Prop :=
  ∃ (c : ℕ) (T : (i : Fin n) → Finset (Finset (RatVec (r i)))) (w : (i : Fin n) → RatVec (r i) → ℤ), 1 ≤ c ∧
    (∀ i, ∀ s ∈ T i, ∀ t ⊆ s, t ∈ T i) ∧
    (∀ i, ∀ s ∈ T i, ∀ v ∈ s, IsIntegral v ∧ v ∈ X.cellCone i ∧ X.l i v = c) ∧
    (∀ i, ∀ s ∈ T i, IsLinearIndep s ∧ ∀ p ∈ X.lattice i c, p ∈ ratSpan s → p ∈ intSpan s) ∧
    (∀ i, ∀ p ∈ X.cellCone i, ∃ s ∈ T i, p ∈ finiteCone s) ∧
    (∀ i, ∀ s ∈ T i, ∀ t ∈ T i, finiteCone s ∩ finiteCone t = finiteCone (s ∩ t)) ∧
    (∀ j i, X.le j i → ∀ s ∈ T j, s.image (X.g j i) ∈ T i) ∧
    (∀ j i, X.le j i → ∀ t ∈ T i, (∀ v ∈ t, v ∈ X.faceCone j i) → ∃ s ∈ T j, s.image (X.g j i) = t) ∧
    (∀ j i, X.le j i → ∀ s ∈ T j, ∀ v ∈ s, w i (X.g j i v) = w j v) ∧
    (∀ i, ∀ s ∈ T i, ∃ m : LinearForm (r i), (∀ p, IsIntegral p → ∃ k : ℤ, m p = k) ∧ (∀ v ∈ s, m v = w i v) ∧
      ∀ t ∈ T i, ∀ v ∈ t, v ∉ s → (w i v : ℚ) < m v)

noncomputable def ratExtendForm {r : ℕ} (f : (Fin r → ℤ) →+ ℤ) : LinearForm r :=
  ∑ j, ((f (Pi.single j 1) : ℤ) : ℚ) • (LinearMap.proj j : RatVec r →ₗ[ℚ] ℚ)

noncomputable def ratExtendMap {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) : RatVec r →ₗ[ℚ] RatVec r' :=
  LinearMap.pi fun i => ratExtendForm ((Pi.evalAddMonoidHom (fun _ => ℤ) i).comp f)

noncomputable def ofIntegral (n : ℕ) (r : Fin n → ℕ) (V : (i : Fin n) → Finset (Fin (r i) → ℤ))
    (ℓ : (i : Fin n) → (Fin (r i) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
    (g : (j i : Fin n) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)) : RationalConeComplex n r where
  V := fun i => (V i).image Desingularization.SemistableReduction.KnudsenMumfordWaterman.toRatVec
  l := fun i => ratExtendForm (ℓ i)
  le := le
  g := fun j i => ratExtendMap (g j i)

def IsAdmissibleOfIsConeComplex : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (V : (i : Fin n) → Finset (Fin (r i) → ℤ))
  (ℓ : (i : Fin n) → (Fin (r i) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
  (g : (j i : Fin n) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)),
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r V ℓ le g → (ofIntegral n r V ℓ le g).IsAdmissible

def ExistsIntegralTriangulationOfRational : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (V : (i : Fin n) → Finset (Fin (r i) → ℤ))
  (ℓ : (i : Fin n) → (Fin (r i) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
  (g : (j i : Fin n) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)),
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r V ℓ le g → (ofIntegral n r V ℓ le g).HasCompatibleUnimodularTriangulation →
  ∃ (c : ℕ) (T : (i : Fin n) → Finset (Finset (Fin (r i) → ℤ)))
    (ω : (i : Fin n) → (Fin (r i) → ℤ) → ℤ), 1 ≤ c ∧
    (∀ i, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsUnimodularTriangulation (V i) (ℓ i) c (T i)) ∧
    (∀ i, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlyConcaveOn (T i) (ω i)) ∧
    (∀ j i, le j i → ∀ s ∈ T j, s.image (g j i) ∈ T i) ∧
    (∀ j i, le j i → ∀ t ∈ T i, (∀ v ∈ t, Desingularization.SemistableReduction.KnudsenMumfordWaterman.toRatVec v ∈ Desingularization.SemistableReduction.KnudsenMumfordWaterman.rationalCone ((V j).image (g j i))) →
      ∃ s ∈ T j, s.image (g j i) = t) ∧
    (∀ j i, le j i → ∀ s ∈ T j, ∀ v ∈ s, ω i (g j i v) = ω j v)

structure WeightedPointConfig (n : ℕ) (r : Fin n → ℕ) where
  c : ℕ
  A : (i : Fin n) → Finset (RatVec (r i))
  w : (i : Fin n) → RatVec (r i) → ℚ

structure WeightedPointConfig.IsAdapted {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (s : WeightedPointConfig n r) : Prop where
  cpos : 1 ≤ s.c
  mem : ∀ i, ∀ a ∈ s.A i, IsIntegral a ∧ a ∈ X.cellCone i ∧ X.l i a = s.c
  gen : ∀ i, finiteCone (s.A i) = X.cellCone i
  compA : ∀ j i, X.le j i → ∀ p, p ∈ (s.A j).image (X.g j i) ↔ p ∈ s.A i ∧ p ∈ X.faceCone j i
  compw : ∀ j i, X.le j i → ∀ a ∈ s.A j, s.w i (X.g j i a) = s.w j a

def WeightedPointConfig.IsSimplicial {n : ℕ} {r : Fin n → ℕ} (s : WeightedPointConfig n r) : Prop := ∀ i, Desingularization.SemistableReduction.RationalConeComplexes.IsSimplicial (s.A i) (s.w i)

def WeightedPointConfig.IsSimplex {n : ℕ} {r : Fin n → ℕ} (s : WeightedPointConfig n r) (i : Fin n) (S : Finset (RatVec (r i))) : Prop :=
  IsTight (s.A i) (s.w i) S

def RationalConeComplex.spanLattice {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (i : Fin n) (c : ℕ) (S : Finset (RatVec (r i))) :
    AddSubgroup (RatVec (r i)) where
  carrier := {p | p ∈ X.lattice i c ∧ p ∈ ratSpan S}
  zero_mem' := ⟨⟨fun _ => ⟨0, by simp⟩, 0, by simp⟩, Submodule.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨⟨ha, ka, hka⟩, ha'⟩ ⟨⟨hb, kb, hkb⟩, hb'⟩
    refine ⟨⟨fun t => ?_, ka + kb, ?_⟩, Submodule.add_mem _ ha' hb'⟩
    · obtain ⟨x, hx⟩ := ha t
      obtain ⟨y, hy⟩ := hb t
      exact ⟨x + y, by simp [hx, hy]⟩
    · rw [map_add, hka, hkb]; push_cast; ring
  neg_mem' := by
    rintro a ⟨⟨ha, ka, hka⟩, ha'⟩
    refine ⟨⟨fun t => ?_, -ka, ?_⟩, Submodule.neg_mem _ ha'⟩
    · obtain ⟨x, hx⟩ := ha t
      exact ⟨-x, by simp [hx]⟩
    · rw [map_neg, hka]; push_cast; ring

noncomputable def RationalConeComplex.index {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (i : Fin n) (c : ℕ)
    (S : Finset (RatVec (r i))) : ℕ := (intSpan S).relIndex (X.spanLattice i c S)

def SimplicesCompatibleWithFaces : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r), X.IsAdmissible → s.IsAdapted X →
  ∀ j i, X.le j i → (∀ S, s.IsSimplex j S → s.IsSimplex i (S.image (X.g j i))) ∧
    ∀ S', s.IsSimplex i S' → (∀ v ∈ S', v ∈ X.faceCone j i) → ∃ S, s.IsSimplex j S ∧ S.image (X.g j i) = S'

def ExistsCompatibleNumbering : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r), X.IsAdmissible → s.IsAdapted X →
  ∃ (N : ℕ) (ν : (i : Fin n) → RatVec (r i) → ℕ), (∀ i, ∀ a ∈ s.A i, 1 ≤ ν i a ∧ ν i a ≤ N) ∧
    (∀ i, Set.InjOn (ν i) (s.A i)) ∧ ∀ j i, X.le j i → ∀ a ∈ s.A j, ν i (X.g j i a) = ν j a

def ExistsWeightedPointConfig : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r), X.IsAdmissible → ∃ s : WeightedPointConfig n r, s.IsAdapted X

def ExistsGenericWeights : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r), X.IsAdmissible → s.IsAdapted X →
  ∃ w' : (i : Fin n) → RatVec (r i) → ℚ, (WeightedPointConfig.mk s.c s.A w').IsAdapted X ∧ (WeightedPointConfig.mk s.c s.A w').IsSimplicial ∧
    ∀ i S, IsTight (s.A i) (w' i) S → IsTight (s.A i) (s.w i) S

def SimplexIndexNeZero : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r), X.IsAdmissible → s.IsAdapted X → s.IsSimplicial →
  ∀ i S, s.IsSimplex i S → X.index i s.c S ≠ 0

def ExistsUniqueBoxRepresentative : Prop := ∀ (r : ℕ) (S : Finset (RatVec r)) (p : RatVec r), IsLinearIndep S → p ∈ ratSpan S →
  ∃! q, q ∈ halfOpenBox S ∧ p - q ∈ intSpan S

def HasTriangulationOfIndexOne : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r), X.IsAdmissible → s.IsAdapted X → s.IsSimplicial →
  (∀ i S, s.IsSimplex i S → X.index i s.c S = 1) → X.HasCompatibleUnimodularTriangulation

abbrev CellFamily (n : ℕ) (r : Fin n → ℕ) : Type := (i : Fin n) → Set (RatVec (r i))

structure IsCompatibleBoxSelection {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (s : WeightedPointConfig n r) (M : CellFamily n r) : Prop where
  mem : ∀ i, ∀ p ∈ M i, p ∈ X.lattice i s.c ∧ p ∈ X.cellCone i ∧ p ≠ 0
  comp : ∀ j i, X.le j i → X.g j i '' M j = M i ∩ X.faceCone j i
  one : ∀ i ρ, s.IsSimplex i ρ → (M i ∩ halfOpenBox ρ).Subsingleton

def Marks {n : ℕ} {r : Fin n → ℕ} (M : CellFamily n r) (i : Fin n) (ρ : Finset (RatVec (r i))) : Prop :=
  (M i ∩ halfOpenBox ρ).Nonempty

def ExistsMarkingOfIndexGeTwo : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r), X.IsAdmissible → s.IsAdapted X → s.IsSimplicial →
  ∀ i ρ, s.IsSimplex i ρ → 2 ≤ X.index i s.c ρ → ∃ M, IsCompatibleBoxSelection X s M ∧ Marks M i ρ

def IndexDecreaseOfMarking : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r) (M : CellFamily n r), X.IsAdmissible → s.IsAdapted X →
  s.IsSimplicial → IsCompatibleBoxSelection X s M →
  ∃ (s' : WeightedPointConfig n r) (Φ : CellFamily n r → CellFamily n r), s'.IsAdapted X ∧ s'.IsSimplicial ∧
    (∀ M', IsCompatibleBoxSelection X s M' → IsCompatibleBoxSelection X s' (Φ M')) ∧
    ∀ i S, s'.IsSimplex i S → ∃ ρ, s.IsSimplex i ρ ∧ X.index i s'.c S ≤ X.index i s.c ρ ∧
      (Marks M i ρ → X.index i s'.c S < X.index i s.c ρ) ∧
      (X.index i s'.c S = X.index i s.c ρ → ∀ M', IsCompatibleBoxSelection X s M' → Marks M' i ρ → Marks (Φ M') i S)

def IndexReduction : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r) (V : ℕ), X.IsAdmissible → s.IsAdapted X → s.IsSimplicial →
  2 ≤ V → (∀ i S, s.IsSimplex i S → X.index i s.c S ≤ V) →
  ∃ s' : WeightedPointConfig n r, s'.IsAdapted X ∧ s'.IsSimplicial ∧ ∀ i S, s'.IsSimplex i S → X.index i s'.c S < V

def AdmissibleHasUnimodularTriangulation : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r), X.IsAdmissible → X.HasCompatibleUnimodularTriangulation

end Desingularization.SemistableReduction.RationalConeComplexes
