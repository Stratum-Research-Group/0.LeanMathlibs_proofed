import Mathlib
import Foliation.Compat.OneBlowup.ResolutionByOneBlowup
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Foliation.Compat.FiniteGeneration
def NonemptyFinSubset (r : ℕ) : Type := {S : Finset (Fin r) // S.Nonempty}
instance instPreorderNonemptyFinSubset (r : ℕ) : Preorder (NonemptyFinSubset r) where
  le S T := T.1 ⊆ S.1
  le_refl S := Finset.Subset.refl _
  le_trans _ _ _ h1 h2 := h2.trans h1
def NonemptyFinSubset.union {r : ℕ} (S T : NonemptyFinSubset r) : NonemptyFinSubset r := ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩
variable {K : Type u} [Field K]
def IsAwayLocalizationCover (A C : Subring K) : Prop :=
  A ≤ C ∧ ∃ (m : ℕ) (g c : Fin m → K), (∀ l, g l ∈ A) ∧ (∀ l, c l ∈ C) ∧ ∑ l, c l * g l = 1 ∧
    ∀ y ∈ C, ∀ l, ∃ n : ℕ, g l ^ n * y ∈ A
structure SubringAtlas (K : Type u) [Field K] (r : ℕ) where

  subring : NonemptyFinSubset r → Subring K

  isAwayLocalizationCover : ∀ S T : NonemptyFinSubset r, S ≤ T → IsAwayLocalizationCover (subring T) (subring S)

  subring_union : ∀ S T : NonemptyFinSubset r, subring (S.union T) = subring S ⊔ subring T
namespace SubringAtlas
variable {r : ℕ} (c : SubringAtlas K r)
lemma subring_le_of_le {S T : NonemptyFinSubset r} (h : S ≤ T) : c.subring T ≤ c.subring S :=
  (c.isAwayLocalizationCover S T h).1
noncomputable def specDiagram : NonemptyFinSubset r ⥤ Scheme.{u} where
  obj S := Spec (CommRingCat.of (c.subring S))
  map {S T} h := Spec.map (CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le h.le)))
  map_id S := by
    have : CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le (𝟙 S).le)) = 𝟙 _ := by ext; rfl
    rw [this, Spec.map_id]
  map_comp {S T U} f g := by
    rw [← Spec.map_comp]; rfl
noncomputable abbrev glued [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)]
    [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected] : Scheme.{u} := colimit c.specDiagram
end SubringAtlas
end Foliation.Compat.FiniteGeneration
namespace Foliation.Compat.FiniteGeneration
variable {K : Type u} [Field K]
namespace SubringAtlas
variable {r : ℕ} (c : SubringAtlas K r)
noncomputable def toSpec [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)]
    [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected] {A : Type u} [CommRing A] (ψ : A →+* K)
    (h : ∀ S a, ψ a ∈ c.subring S) : c.glued ⟶ Spec (CommRingCat.of A) :=
  colimit.desc c.specDiagram
    { pt := Spec (CommRingCat.of A)
      ι := { app := fun S => Spec.map (CommRingCat.ofHom (ψ.codRestrict (c.subring S) (h S)))
             naturality := fun S T f => by
               simp only [Functor.const_obj_map]
               dsimp [specDiagram]
               rw [← Spec.map_comp]; rfl } }
noncomputable def specDiagramHomOfLE (c' : SubringAtlas K r) (hle : ∀ S, c'.subring S ≤ c.subring S) : c.specDiagram ⟶ c'.specDiagram where
  app S := Spec.map (CommRingCat.ofHom (Subring.inclusion (hle S)))
  naturality S T f := by
    dsimp [specDiagram]
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl
noncomputable def gluedMapOfLE (c' : SubringAtlas K r) (hle : ∀ S, c'.subring S ≤ c.subring S)
    [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)] [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected]
    [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c'.specDiagram.map h)] [(c'.specDiagram ⋙ Scheme.forget).IsLocallyDirected] :
    c.glued ⟶ c'.glued :=
  colimMap (c.specDiagramHomOfLE c' hle)
end SubringAtlas
noncomputable def sectionsInFunctionField (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] (U : X.Opens) [Nonempty U] : Subring X.functionField :=
  (X.germToFunctionField U).hom.range
def OpenImmersionOfAwayLocalizationCover : Prop := ∀ (K : Type u) [Field K] (A C : Subring K) (h : IsAwayLocalizationCover A C),
  IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subring.inclusion h.1)))
def SpecDiagramLocallyDirected : Prop := ∀ (K : Type u) [Field K] (r : ℕ) (c : SubringAtlas K r),
  (c.specDiagram ⋙ Scheme.forget).IsLocallyDirected
def GluedIsIntegral : Prop := ∀ (K : Type u) [Field K] (r : ℕ) (c : SubringAtlas K r)
  [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)] [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected],
  Nonempty (NonemptyFinSubset r) → AlgebraicGeometry.IsIntegral c.glued
def GluedIsSeparated : Prop := ∀ (K : Type u) [Field K] (r : ℕ) (c : SubringAtlas K r)
  [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)] [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected],
  (∀ S, IsNoetherianRing (c.subring S)) → c.glued.IsSeparated
def ToSpecFiniteType : Prop := ∀ (K : Type u) [Field K] (r : ℕ) (c : SubringAtlas K r)
  [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)] [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected]
  (A : Type u) [CommRing A] (ψ : A →+* K) (h : ∀ S a, ψ a ∈ c.subring S),
  (∀ S, ∃ s : Finset K, c.subring S = Subring.closure (Set.range ψ ∪ (s : Set K))) →
  LocallyOfFiniteType (c.toSpec ψ h) ∧ QuasiCompact (c.toSpec ψ h)
def GluedMapFlatPreimmersion : Prop := ∀ (K : Type u) [Field K] (r : ℕ) (c c' : SubringAtlas K r)
  [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)] [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected]
  [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c'.specDiagram.map h)] [(c'.specDiagram ⋙ Scheme.forget).IsLocallyDirected]
  (M : Submonoid K) (hle : ∀ S, c'.subring S ≤ c.subring S),
  0 ∉ M → (∀ S, (M : Set K) ⊆ c'.subring S) → (∀ S, ∀ x ∈ c.subring S, ∃ m ∈ M, m * x ∈ c'.subring S) →
  (∀ m ∈ M, ∀ S, m⁻¹ ∈ c.subring S) →
  Flat (c.gluedMapOfLE c' hle) ∧ IsPreimmersion (c.gluedMapOfLE c' hle)
def AffineOpenInfSectionsEqSup : Prop := ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] [X.IsSeparated] (U V : X.Opens) [Nonempty U] [Nonempty V]
  [Nonempty ↑(U ⊓ V)], IsAffineOpen U → IsAffineOpen V →
  IsAffineOpen (U ⊓ V) ∧ sectionsInFunctionField X (U ⊓ V) = sectionsInFunctionField X U ⊔ sectionsInFunctionField X V
def SectionsAwayLocalizationCoverOfLE : Prop := ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] (U V : X.Opens) [Nonempty U] [Nonempty V],
  IsAffineOpen U → IsAffineOpen V → U ≤ V → IsAwayLocalizationCover (sectionsInFunctionField X V) (sectionsInFunctionField X U)
def GluedIsoOfAffineCover : Prop := ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] (r : ℕ) (U : NonemptyFinSubset r → X.Opens) [∀ S, Nonempty (U S)]
  (c : SubringAtlas X.functionField r)
  [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)] [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected],
  (∀ S, IsAffineOpen (U S)) → (∀ S T, U (S.union T) = U S ⊓ U T) → (⨆ S, U S = ⊤) →
  (∀ S, c.subring S = sectionsInFunctionField X (U S)) → Nonempty (c.glued ≅ X)
def ExistsFinitelyGeneratedSubringAtlas : Prop := ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
  ∃ (r : ℕ) (φ : k →+* X.functionField) (G : Fin r → Finset X.functionField) (c : SubringAtlas X.functionField r),
    Nonempty (NonemptyFinSubset r) ∧ (∀ S, c.subring S = Subring.closure (Set.range φ ∪ ⋃ i ∈ S.1, (G i : Set X.functionField))) ∧
    ∀ [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)] [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected],
      Nonempty (c.glued ≅ X)
def SubringAtlasSpreadsOut : Prop := ∀ (k0 k : Type u) [Field k0] [Field k] [Algebra k0 k] [Algebra.EssFiniteType k0 k]
  (K : Type u) [Field K] (φ : k →+* K) (r : ℕ) (G : Fin r → Finset K) (c : SubringAtlas K r),
  (∀ S, c.subring S = Subring.closure (Set.range φ ∪ ⋃ i ∈ S.1, (G i : Set K))) →
  ∃ (c' : SubringAtlas K r) (H : Finset K) (M : Submonoid K),
    (∀ S, c'.subring S = Subring.closure
      (Set.range (φ.comp (algebraMap k0 k)) ∪ (H : Set K) ∪ ⋃ i ∈ S.1, (G i : Set K))) ∧
    0 ∉ M ∧ (∀ S, (M : Set K) ⊆ c'.subring S) ∧ (∀ S, c'.subring S ≤ c.subring S) ∧
    (∀ S, ∀ x ∈ c.subring S, ∃ m ∈ M, m * x ∈ c'.subring S) ∧ (∀ m ∈ M, ∀ S, m⁻¹ ∈ c.subring S)
def FlatPreimmersionStalkMapIso : Prop := ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [Flat j] [IsPreimmersion j] (x : X), IsIso (j.stalkMap x)
def FlatPreimmersionIntegralGenericPoint : Prop := ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [Flat j] [IsPreimmersion j] [Nonempty X] [AlgebraicGeometry.IsIntegral Y],
  AlgebraicGeometry.IsIntegral X ∧ genericPoint Y ∈ Set.range j
def ResolutionPullbackFlatPreimmersion : Prop := ∀ {X Y W' : Scheme.{u}} (j : X ⟶ Y) [Flat j] [IsPreimmersion j] [Nonempty X] [AlgebraicGeometry.IsIntegral Y]
  (π' : W' ⟶ Y) (U' : Y.Opens), AlgebraicGeometry.IsIntegral W' → (∀ w, IsRegularLocalRing (W'.presheaf.stalk w)) → IsProper π' →
  (U' : Set Y).Nonempty → IsIso (π' ∣_ U') → (∀ y, y ∈ U' ↔ IsRegularLocalRing (Y.presheaf.stalk y)) →
  AlgebraicGeometry.IsIntegral (pullback π' j) ∧ (∀ w, IsRegularLocalRing ((pullback π' j).presheaf.stalk w)) ∧
  IsProper (pullback.snd π' j) ∧ ((j ⁻¹ᵁ U' : X.Opens) : Set X).Nonempty ∧ IsIso (pullback.snd π' j ∣_ (j ⁻¹ᵁ U')) ∧
  ∀ x, x ∈ j ⁻¹ᵁ U' ↔ IsRegularLocalRing (X.presheaf.stalk x)
end Foliation.Compat.FiniteGeneration
namespace Foliation.Compat.FiniteGeneration
def BlowupPullbackFlatPreimmersion : Prop := ∀ {X Y W' : Scheme.{u}} (j : X ⟶ Y) [Flat j] [IsPreimmersion j] (π' : W' ⟶ Y)
  (a : Y.IdealSheafData), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π' a → Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (pullback.snd π' j) (a.comap j)
def SncComplementPreimageFlatPreimmersion : Prop := ∀ {W W' : Scheme.{u}} (q : W ⟶ W') [Flat q] [IsPreimmersion q] (V' : W'.Opens),
  Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W' V' → Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (q ⁻¹ᵁ V')
end Foliation.Compat.FiniteGeneration
