import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SliceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial {Y : Scheme.{u}} (x : Γ(Y, ⊤)) (g : ℤ[X]) : Γ(Y, ⊤) :=
  g.eval₂ (Int.castRingHom _) x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsAdmissibleSlicePolynomial (p N : ℕ) (g : ℤ[X]) : Prop :=
  g.Monic ∧ g.natDegree.Prime ∧ N < g.natDegree ∧ Irreducible (g.map (Int.castRingHom ℚ)) ∧
    Irreducible (g.map (Int.castRingHom (ZMod p)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsAdmissiblePolynomial : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (L : Finset ℕ) (N : ℕ), ∃ g : ℤ[X], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsAdmissibleSlicePolynomial p N g ∧
    ∀ ℓ ∈ L, ℓ.Prime → Irreducible (g.map (Int.castRingHom (ZMod ℓ)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceAvoidsPoint : Prop :=
  ∀ (Y : Scheme.{u}) (x : Γ(Y, ⊤)) (w : Y), ∃ N : ℕ, ∀ g : ℤ[X], g.Monic → N < g.natDegree →
    Irreducible (g.map (Int.castRingHom ℚ)) →
    (∀ ℓ : ℕ, ℓ.Prime → CharP (Y.residueField w) ℓ → Irreducible (g.map (Int.castRingHom (ZMod ℓ)))) →
    w ∈ Y.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial x g)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsSlicingDatum (p : ℕ) (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a b : Y.X ⟶ V.X) (m : ℕ) (β : ULift.{u} (Fin (m + 1)) → Γ(Y.X, ⊤))
    (ξ : V.X) (y : Y.X) : Prop :=
  Smooth a ∧ Smooth b ∧ Etale (AffineSpace.homOfVector a β) ∧ Etale (AffineSpace.homOfVector b β) ∧
    CharP (V.X.residueField ξ) p ∧ a y = ξ ∧ b y = ξ ∧
    (∀ z : Y.X, a z = ξ → z ⤳ y → z = y) ∧ (∀ z : Y.X, b z = ξ → z ⤳ y → z = y)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice {Y : Scheme.{u}} (x : Γ(Y, ⊤)) (g : ℤ[X]) (t : Y) : Prop :=
  t ∉ Y.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial x g) ∧ t ∈ Y.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial x (derivative g))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsMaximalSlicePoint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a b : Y.X ⟶ V.X) (m : ℕ)
    (β : ULift.{u} (Fin (m + 1)) → Γ(Y.X, ⊤)) (ξ : V.X) (y : Y.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsSlicingDatum p V Y a b m β ξ y →
    ∃ N : ℕ, ∀ g : ℤ[X], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsAdmissibleSlicePolynomial p N g → ∃ t : Y.X, y ⤳ t ∧ a t = ξ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g t ∧
      ∀ z : Y.X, a z = ξ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g z → z ⤳ t → z = t

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceMaximalityTransfers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a b : Y.X ⟶ V.X) (m : ℕ)
    (β : ULift.{u} (Fin (m + 1)) → Γ(Y.X, ⊤)) (ξ : V.X) (y : Y.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsSlicingDatum p V Y a b m β ξ y →
    ∃ N : ℕ, ∀ g : ℤ[X], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsAdmissibleSlicePolynomial p N g → ∀ t : Y.X, y ⤳ t → a t = ξ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g t →
      (∀ z : Y.X, a z = ξ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g z → z ⤳ t → z = t) →
      b t = ξ ∧ ∀ z : Y.X, b z = ξ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g z → z ⤳ t → z = t

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsSliceSubscheme : Prop :=
  ∀ (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a b : Y.X ⟶ V.X), Smooth a → Smooth b → ∀ (m : ℕ)
    (β : ULift.{u} (Fin (m + 1)) → Γ(Y.X, ⊤)),
    Etale (AffineSpace.homOfVector a β) → Etale (AffineSpace.homOfVector b β) → ∀ g : ℤ[X], g.Monic →
    ∃ (Y1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ι : Y1.X ⟶ Y.X) (β1 : ULift.{u} (Fin m) → Γ(Y1.X, ⊤)),
      Smooth (ι ≫ a) ∧ Smooth (ι ≫ b) ∧
      Etale (AffineSpace.homOfVector (ι ≫ a) β1) ∧ Etale (AffineSpace.homOfVector (ι ≫ b) β1) ∧
      Function.Injective ι ∧ (∀ z z' : Y1.X, ι z ⤳ ι z' → z ⤳ z') ∧
      (∀ x : Y.X, (∃ z, ι z = x) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g x) ∧
      ∀ y1 : Y1.X, Function.Surjective (ι.stalkMap y1).hom ∧
        RingHom.ker (ι.stalkMap y1).hom = Ideal.span {(Y.X.presheaf.germ ⊤ (ι y1) trivial).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsLocallyClosedHypersurface : Prop :=
  ∀ (Y : Scheme.{u}) (f w : Γ(Y, ⊤)), ∃ (Y1 : Scheme.{u}) (ι : Y1 ⟶ Y), IsImmersion ι ∧ QuasiCompact ι ∧
    (∀ x : Y, (∃ z, ι z = x) ↔ x ∉ Y.basicOpen f ∧ x ∈ Y.basicOpen w) ∧
    ∀ y1 : Y1, Function.Surjective (ι.stalkMap y1).hom ∧
      RingHom.ker (ι.stalkMap y1).hom = Ideal.span {(Y.presheaf.germ ⊤ (ι y1) trivial).hom f}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceInheritsEtaleCoordinates : Prop :=
  ∀ (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a b : Y.X ⟶ V.X), Smooth a → Smooth b → ∀ (m : ℕ)
    (β : ULift.{u} (Fin (m + 1)) → Γ(Y.X, ⊤)),
    Etale (AffineSpace.homOfVector a β) → Etale (AffineSpace.homOfVector b β) → ∀ g : ℤ[X], g.Monic →
    ∀ (Y1 : Scheme.{u}) (ι : Y1 ⟶ Y.X), IsImmersion ι → (∀ x : Y.X, (∃ z, ι z = x) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g x) →
    (∀ y1 : Y1, Function.Surjective (ι.stalkMap y1).hom ∧
      RingHom.ker (ι.stalkMap y1).hom = Ideal.span {(Y.X.presheaf.germ ⊤ (ι y1) trivial).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g)}) →
    IsReduced Y1 ∧ Smooth (ι ≫ a) ∧ Smooth (ι ≫ b) ∧ ∃ β1 : ULift.{u} (Fin m) → Γ(Y1, ⊤),
      Etale (AffineSpace.homOfVector (ι ≫ a) β1) ∧ Etale (AffineSpace.homOfVector (ι ≫ b) β1)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
