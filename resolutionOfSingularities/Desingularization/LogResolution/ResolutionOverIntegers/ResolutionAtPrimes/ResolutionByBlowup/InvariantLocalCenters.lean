import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.FunctorialResolution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.SingleBlowup.ResolutionByOneBlowup Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.Functoriality.FunctorialResolutionOfVarieties

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers

structure SmoothMorphism {k : Type u} [Field k] (W V : Variety k) where
  f : W.X ⟶ V.X
  smooth : Smooth f
  overK : f ≫ V.s = W.s

variable {k : Type u} [Field k]

def IsAdmissibleTowerOfLength (V : Variety k) (T : IteratedBlowup V.X) (j : ℕ) : Prop :=
  ∃ R : V.X.Opens, (∀ x : V.X, x ∈ R ↔ IsRegularLocalRing (V.X.presheaf.stalk x)) ∧
    ∀ i : ℕ, (((T.c i).support : Set (T.Y i)) ⊆ T.p i ⁻¹' nonRegularLocus V.X) ∧
      IsNowhereDense ((T.c i).support : Set (T.Y i)) ∧ (j ≤ i → T.c i = ⊤) ∧
      IsProper (T.p i) ∧ IsReduced (T.Y i) ∧ Dense ((T.p i ⁻¹ᵁ R : (T.Y i).Opens) : Set (T.Y i)) ∧
      IsIso (T.p i ∣_ R)

def IsTowerPullback {V W : Variety k} (T : IteratedBlowup V.X) (T' : IteratedBlowup W.X) (f : W.X ⟶ V.X) : Prop :=
  ∃ g : ∀ i, T'.Y i ⟶ T.Y i,
    ∀ i, IsPullback (g i) (T'.p i) (T.p i) f ∧
      (∀ h : T'.Y i ⟶ T.Y i, h ≫ T.p i = T'.p i ≫ f → h = g i) ∧
      T'.π i ≫ g i = g (i + 1) ≫ T.π i ∧
      T'.c i = (T.c i).comap (g i)

structure FunctorialBlowupTower (k : Type u) [Field k] (j : ℕ) where
  T : ∀ V : Variety k, IteratedBlowup V.X
  ok : ∀ V : Variety k, IsAdmissibleTowerOfLength V (T V) j
  func : ∀ (V W : Variety k) (a : SmoothMorphism W V), IsTowerPullback (T V) (T W) a.f
  covers : ∀ V : Variety k, 0 < j → nonRegularLocus V.X ⊆ (T V).p 0 '' ((T V).c 0).support

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers
