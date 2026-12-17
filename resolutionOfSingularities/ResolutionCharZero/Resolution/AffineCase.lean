import Mathlib
import Foliation.Compat.Blowups.BlowupBasic
import Foliation.Compat.Blowups.BlowupCoproduct
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.NoSuperfluous
import ResolutionCharZero.Blowup.NoetherianBlowup
import ResolutionCharZero.Blowup.Prune
import ResolutionCharZero.Blowup.Sequence
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Coordinates.SNCOpenImmersion
import ResolutionCharZero.Descent.AffineRule
import Foliation.Compat.Blowups.SchemeCoproduct
import Foliation.Compat.Blowups.IdealSheafData
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Resolution.Extract
import ResolutionCharZero.Resolution.StrongResolution
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

namespace ExtractSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  (S : ExtractSetup k Y pY)

def levelStruct (i : ℕ) : S.level i ⟶ Spec (CommRingCat.of k) :=
  S.ambientSeq.structMap i ≫ S.ambientStruct

@[simp] theorem levelStruct_def (i : ℕ) :
    S.levelStruct i = S.ambientSeq.structMap i ≫ S.ambientStruct := rfl

def boundary (i : ℕ) : List (S.level i).IdealSheafData := S.princSeq.boundary i

theorem boundary_def (i : ℕ) : S.boundary i = S.princSeq.boundary i := rfl

def aliveDown (i : ℕ) : S.aliveScheme i ⟶ S.aliveScheme 0 :=
  Nat.rec (motive := fun j => S.aliveScheme j ⟶ S.aliveScheme 0) (𝟙 _)
    (fun j ih => S.aliveMap j ≫ ih) i

@[simp] theorem aliveDown_zero : S.aliveDown 0 = 𝟙 (S.aliveScheme 0) := rfl

@[simp] theorem aliveDown_succ (i : ℕ) :
    S.aliveDown (i + 1) = S.aliveMap i ≫ S.aliveDown i := rfl

def aliveToBase : S.aliveScheme 0 ⟶ Y :=
  (coprod.inl : S.aliveScheme 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom

theorem aliveToBase_def :
    S.aliveToBase = (coprod.inl : S.aliveScheme 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom := rfl

theorem aliveToBase_comp : S.aliveToBase ≫ pY = S.aliveι 0 ≫ S.levelStruct 0 := by
  have hemb : S.emb ≫ S.ambientStruct = pY := S.emb_comp
  have hz : S.ambientSeq.structMap 0 = S.ambientSeq.isoZero.hom :=
    BlowupSeq.structMap_zero S.ambientSeq
  have hspec := S.totalIsoZero_spec
  calc S.aliveToBase ≫ pY
      = (coprod.inl : S.aliveScheme 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom ≫ pY := by
        rw [aliveToBase_def, Category.assoc]
    _ = ((coprod.inl : S.aliveScheme 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom ≫
          (S.emb ≫ S.ambientSeq.isoZero.inv)) ≫
          (S.ambientSeq.isoZero.hom ≫ S.ambientStruct) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, hemb]
    _ = S.aliveι 0 ≫ S.levelStruct 0 := by
        rw [hspec, levelStruct_def, hz]

def frozenToBase (i : ℕ) : S.frozenScheme i ⟶ Y :=
  S.frozenι i ≫ S.aliveDown i ≫ S.aliveToBase

theorem frozenToBase_def (i : ℕ) :
    S.frozenToBase i = S.frozenι i ≫ S.aliveDown i ≫ S.aliveToBase := rfl

def AliveEmptyAtEnd : Prop := S.aliveIdeal S.len = ⊤

def FrozenSmooth : Prop :=
  ∀ i, i < S.len →
    AlgebraicGeometry.Smooth (S.frozenι i ≫ S.aliveι i ≫ S.levelStruct i)

def FrozenDense : Prop :=
  ∀ i, i < S.len →
    Dense ((S.frozenToBase i).base ⁻¹' (pY.smoothLocus : Set ↥Y))

def CentersOverSing (h : S.IsExtractionBlowup) : Prop :=
  (S.rawSeq h).CentersOver ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def FrozenClopenInCenter : Prop :=
  ∀ i, i < S.len →
    ∃ (T : (S.ambientCenter i).subscheme.Opens),
      IsClosed ((T : Set ↥((S.ambientCenter i).subscheme))) ∧
      ∃ e : S.frozenScheme i ≅ T.toScheme,
        e.hom ≫ T.ι ≫ (S.ambientCenter i).subschemeι = S.frozenι i ≫ S.aliveι i

def FrozenOffBoundary : Prop :=
  ∀ i, i < S.len → ∀ (j : ℕ) (hj : j < (S.boundary i).length),
    ∀ C ∈ irreducibleComponents ↥(S.frozenScheme i),
      ¬ ((S.frozenι i ≫ S.aliveι i).base '' C ⊆
        ((((S.boundary i).get ⟨j, hj⟩).support : TopologicalSpace.Closeds ↥(S.level i)) :
          Set ↥(S.level i)))

def FrozenSingEqBoundary : Prop :=
  ∀ i, i < S.len →
    (S.frozenToBase i).base ⁻¹' ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) =
      (S.frozenι i ≫ S.aliveι i).base ⁻¹'
        (⋃ D ∈ S.boundary i,
          ((D.support : TopologicalSpace.Closeds ↥(S.level i)) : Set ↥(S.level i)))

def CentersSNC : Prop :=
  ∀ i, i < S.len → HasSNCWith (S.levelStruct i) (S.ambientCenter i) (S.boundary i)

def LevelsSmooth : Prop :=
  ∀ i, i ≤ S.len → AlgebraicGeometry.Smooth (S.levelStruct i)

def BoundarySNC : Prop :=
  ∀ i, i ≤ S.len → IsSNCPosition (S.levelStruct i) (S.boundary i)

theorem inl_comp_rawSeq_structMap (h : S.IsExtractionBlowup) (j : ℕ) :
    (coprod.inl : S.aliveScheme j ⟶ S.totalSpace j) ≫ (S.rawSeq h).structMap j =
      S.aliveDown j ≫ S.aliveToBase := by
  induction j with
  | zero =>
    have h0 : (S.rawSeq h).structMap 0 = S.totalIsoZero.hom :=
      BlowupSeq.structMap_zero (S.rawSeq h)
    rw [h0, S.aliveDown_zero, Category.id_comp, S.aliveToBase_def]
  | succ j ih =>
    have hdown : (S.rawSeq h).down (Nat.le_succ j) = S.transition j := by
      rw [BlowupSeq.down_def]
      exact S.totalTower_map_succ j
    have hd := (S.rawSeq h).structMap_down (Nat.le_succ j)
    rw [hdown] at hd
    have e1 : (coprod.inl : S.aliveScheme (j + 1) ⟶ S.totalSpace (j + 1)) ≫
          (S.rawSeq h).structMap (j + 1)
        = ((coprod.inl : S.aliveScheme (j + 1) ⟶ S.totalSpace (j + 1)) ≫ S.transition j)
            ≫ (S.rawSeq h).structMap j :=
      ((Category.assoc (coprod.inl : S.aliveScheme (j + 1) ⟶ S.totalSpace (j + 1))
            (S.transition j) ((S.rawSeq h).structMap j)).trans
        (congrArg (fun f : S.totalSpace (j + 1) ⟶ Y =>
          (coprod.inl : S.aliveScheme (j + 1) ⟶ S.totalSpace (j + 1)) ≫ f) hd)).symm
    have e2 : ((coprod.inl : S.aliveScheme (j + 1) ⟶ S.totalSpace (j + 1)) ≫ S.transition j)
            ≫ (S.rawSeq h).structMap j
        = (S.aliveMap j ≫ (coprod.inl : S.aliveScheme j ⟶ S.totalSpace j))
            ≫ (S.rawSeq h).structMap j :=
      congrArg (fun g : S.aliveScheme (j + 1) ⟶ S.totalSpace j =>
        g ≫ (S.rawSeq h).structMap j) (S.transition_inl j)
    have e3 : (S.aliveMap j ≫ (coprod.inl : S.aliveScheme j ⟶ S.totalSpace j))
            ≫ (S.rawSeq h).structMap j
        = S.aliveMap j ≫ ((coprod.inl : S.aliveScheme j ⟶ S.totalSpace j)
            ≫ (S.rawSeq h).structMap j) :=
      Category.assoc _ _ _
    have e4 : S.aliveMap j ≫ ((coprod.inl : S.aliveScheme j ⟶ S.totalSpace j)
            ≫ (S.rawSeq h).structMap j)
        = S.aliveMap j ≫ (S.aliveDown j ≫ S.aliveToBase) :=
      congrArg (fun g : S.aliveScheme j ⟶ Y => S.aliveMap j ≫ g) ih
    have e5 : S.aliveMap j ≫ (S.aliveDown j ≫ S.aliveToBase)
        = S.aliveDown (j + 1) ≫ S.aliveToBase := by
      rw [S.aliveDown_succ j, Category.assoc]
    exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

end ExtractSetup

def AffineAliveEmptyAtEnd (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).AliveEmptyAtEnd

def AffineFrozenSmooth (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).FrozenSmooth

def AffineFrozenDense (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).FrozenDense

def AffineCentersOverSing (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (hwork : ExtractionWorks A hemb hsnc hsm) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).CentersOverSing (hwork k Y pY)

def AffineFrozenClopenInCenter (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).FrozenClopenInCenter

def AffineFrozenOffBoundary (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).FrozenOffBoundary

def AffineFrozenSingEqBoundary (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).FrozenSingEqBoundary

def AffineCentersSNC (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).CentersSNC

def AffineLevelsSmooth (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).LevelsSmooth

def AffineBoundarySNC (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : EmptyFamilyIsSNCPosition.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).BoundarySNC

private theorem smooth_from_initial {Z : Scheme.{u}} (f : (⊥_ Scheme.{u}) ⟶ Z) :
    AlgebraicGeometry.Smooth f := by
  have hf : f = initial.to Z := initial.hom_ext _ _
  rw [hf]
  infer_instance

private theorem preimage_base_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : Set ↥C) :
    (f ≫ g).base ⁻¹' W = f.base ⁻¹' (g.base ⁻¹' W) := by
  ext x
  simp

private theorem dense_of_isEmpty_space {α : Type u} [TopologicalSpace α] [IsEmpty α]
    (T : Set α) : Dense T := fun x => isEmptyElim x

private theorem isSNC_of_isEmpty {X : Scheme.{u}} (hX : IsEmpty ↥X)
    (D : X.IdealSheafData) : IsSNC D := fun x => (hX.false x).elim

private theorem smooth_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

private theorem dense_preimage_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g) (W : Set ↥Z)
    (hg : Dense (g.base ⁻¹' W)) : Dense (f.base ⁻¹' W) := by
  rw [h]
  exact hg

private theorem isSNC_reducedPreimage_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (W : TopologicalSpace.Closeds ↥Z) (hg : IsSNC (reducedPreimage g W)) :
    IsSNC (reducedPreimage f W) := by
  rw [h]
  exact hg

private theorem dense_coprod {A B : Scheme.{u}} (T : Set ↥(A ⨿ B))
    (hA : Dense ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' T))
    (hB : Dense ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' T)) : Dense T := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨z, hz⟩ := hne
  by_cases hzl : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, ha⟩ := hzl
    have hopen : _root_.IsOpen ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨a, ?_⟩
      rw [Set.mem_preimage, ha]
      exact hz
    obtain ⟨x, hxU, hxT⟩ := (dense_iff_inter_open.mp hA) _ hopen hne2
    exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, hxU, hxT⟩
  · have hzr : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [Desingularization.Blowup.range_coprod_inr_eq_compl]
      exact hzl
    obtain ⟨b, hb⟩ := hzr
    have hopen : _root_.IsOpen ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨b, ?_⟩
      rw [Set.mem_preimage, hb]
      exact hz
    obtain ⟨x, hxU, hxT⟩ := (dense_iff_inter_open.mp hB) _ hopen hne2
    exact ⟨(coprod.inr : B ⟶ A ⨿ B).base x, hxU, hxT⟩

private theorem dense_preimage_coprod {A B Z : Scheme.{u}} (g : A ⨿ B ⟶ Z) (W : Set ↥Z)
    (hA : Dense (((coprod.inl : A ⟶ A ⨿ B) ≫ g).base ⁻¹' W))
    (hB : Dense (((coprod.inr : B ⟶ A ⨿ B) ≫ g).base ⁻¹' W)) :
    Dense (g.base ⁻¹' W) := by
  refine dense_coprod _ ?_ ?_
  · rwa [preimage_base_comp] at hA
  · rwa [preimage_base_comp] at hB

private theorem dense_preimage_coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : Set ↥Z) (ha : Dense (a.base ⁻¹' W)) (hb : Dense (b.base ⁻¹' W)) :
    Dense ((coprod.desc a b).base ⁻¹' W) := by
  refine dense_preimage_coprod (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem isSNC_reducedPreimage_coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z)
    (ha : IsSNC (reducedPreimage a W)) (hb : IsSNC (reducedPreimage b W)) :
    IsSNC (reducedPreimage (coprod.desc a b) W) := by
  refine IsSNC.reducedPreimage_coprod (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem smooth_of_isEmpty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (hA : IsEmpty ↥A)
    (hP : AlgebraicGeometry.Smooth ((coprod.inr : P ⟶ A ⨿ P) ≫ g)) :
    AlgebraicGeometry.Smooth g := by
  have hdesc : coprod.desc ((coprod.inl : A ⟶ A ⨿ P) ≫ g)
      ((coprod.inr : P ⟶ A ⨿ P) ≫ g) = g :=
    coprod.hom_ext (by rw [coprod.inl_desc]) (by rw [coprod.inr_desc])
  have hA' : AlgebraicGeometry.Smooth ((coprod.inl : A ⟶ A ⨿ P) ≫ g) := by
    have := hA
    exact Desingularization.Blowup.smooth_of_isEmpty _
  exact smooth_of_eq hdesc.symm (Desingularization.Blowup.smooth_coprod_desc _ _ hA' hP)

private theorem dense_preimage_of_isEmpty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (W : Set ↥Z)
    (hA : IsEmpty ↥A)
    (hP : Dense (((coprod.inr : P ⟶ A ⨿ P) ≫ g).base ⁻¹' W)) : Dense (g.base ⁻¹' W) := by
  have := hA
  exact dense_preimage_coprod g W (dense_of_isEmpty_space _) hP

private theorem isSNC_reducedPreimage_of_isEmpty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z) (hA : IsEmpty ↥A)
    (hP : IsSNC (reducedPreimage ((coprod.inr : P ⟶ A ⨿ P) ≫ g) W)) :
    IsSNC (reducedPreimage g W) :=
  IsSNC.reducedPreimage_coprod g W (isSNC_of_isEmpty hA _) hP

private theorem smooth_eqToHom_comp_comp {X₁ X₂ Z W : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (p : Z ⟶ W) (hg : AlgebraicGeometry.Smooth (g ≫ p)) :
    AlgebraicGeometry.Smooth ((eqToHom e ≫ g) ≫ p) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem isProper_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (hg : AlgebraicGeometry.IsProper g) : AlgebraicGeometry.IsProper (eqToHom e ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem dense_preimage_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (W : Set ↥Z) (hg : Dense (g.base ⁻¹' W)) : Dense ((eqToHom e ≫ g).base ⁻¹' W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem isSNC_reducedPreimage_eqToHom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂)
    (g : X₂ ⟶ Z) (W : TopologicalSpace.Closeds ↥Z) (hg : IsSNC (reducedPreimage g W)) :
    IsSNC (reducedPreimage (eqToHom e ≫ g) W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem image_mem_irreducibleComponents_of_inverse {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    {C : Set β} (hC : C ∈ irreducibleComponents β) :
    g '' C ∈ irreducibleComponents α := by
  obtain ⟨hirr, hmax⟩ := hC
  refine ⟨hirr.image g hg.continuousOn, ?_⟩
  intro b hb hsub
  have hb' : IsIrreducible (f '' b) := hb.image f hf.continuousOn
  have hCsub : C ⊆ f '' b := by
    intro y hy
    exact ⟨g y, hsub ⟨y, hy, rfl⟩, hfg y⟩
  have hmax' := hmax hb' hCsub
  intro x hx
  exact ⟨f x, hmax' ⟨x, hx, rfl⟩, hgf x⟩

private theorem support_prod_eq_iUnion {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ((L.prod.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ⋃ D ∈ L, ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  induction L with
  | nil =>
      rw [Desingularization.Blowup.idealSheafData_prod_nil]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_top]
  | cons D E ih =>
      rw [Desingularization.Blowup.idealSheafData_prod_cons]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_mul, ih]

private theorem support_comap_eq_preimage {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) :
    (((I.comap f).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = f.base ⁻¹' ((I.support : TopologicalSpace.Closeds ↥Z) : Set ↥Z) := by
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem isProper_structMap (hproper : Desingularization.Blowup.BlowupIsProper.{u}) {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (s : BlowupSeq X) :
    ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsProper (s.structMap i) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [BlowupSeq.structMap_zero s]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < s.length := hn
      have : AlgebraicGeometry.IsNoetherian (s.obj n) :=
        isNoetherian_blowupSeq_obj s n (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.structMap n) := ih (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.blowupMap n) :=
        hproper _ _ _ _ (s.isBlowup_blowupMap n hlt)
      have h1 : s.blowupMap n ≫ s.structMap n = s.structMap (n + 1) := by
        rw [BlowupSeq.blowupMap_eq_down]
        exact s.structMap_down (Nat.le_succ n)
      rw [← h1]
      infer_instance

private theorem aliveDown_comp_levelStruct {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) :
    ∀ i : ℕ, S.aliveDown i ≫ S.aliveι 0 ≫ S.levelStruct 0 = S.aliveι i ≫ S.levelStruct i := by
  intro i
  induction i with
  | zero => rw [S.aliveDown_zero, Category.id_comp]
  | succ j ih =>
      have h2 : S.blowdown j ≫ S.ambientSeq.structMap j = S.ambientSeq.structMap (j + 1) := by
        rw [show S.blowdown j = S.ambientSeq.blowupMap j from rfl, BlowupSeq.blowupMap_eq_down]
        exact S.ambientSeq.structMap_down (Nat.le_succ j)
      have h1 : S.blowdown j ≫ S.levelStruct j = S.levelStruct (j + 1) := by
        rw [S.levelStruct_def j, S.levelStruct_def (j + 1), ← Category.assoc, h2]
      calc S.aliveDown (j + 1) ≫ S.aliveι 0 ≫ S.levelStruct 0
          = S.aliveMap j ≫ (S.aliveDown j ≫ S.aliveι 0 ≫ S.levelStruct 0) := by
            rw [S.aliveDown_succ j, Category.assoc]
        _ = S.aliveMap j ≫ S.aliveι j ≫ S.levelStruct j := by rw [ih]
        _ = (S.aliveMap j ≫ S.aliveι j) ≫ S.levelStruct j := by rw [Category.assoc]
        _ = (S.aliveι (j + 1) ≫ S.blowdown j) ≫ S.levelStruct j := by rw [S.aliveMap_comp]
        _ = S.aliveι (j + 1) ≫ (S.blowdown j ≫ S.levelStruct j) := by rw [Category.assoc]
        _ = S.aliveι (j + 1) ≫ S.levelStruct (j + 1) := by rw [h1]

private theorem frozenToBase_comp_eq {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) (i : ℕ) :
    S.frozenToBase i ≫ pY = S.frozenι i ≫ S.aliveι i ≫ S.levelStruct i := by
  rw [S.frozenToBase_def i, Category.assoc, Category.assoc, S.aliveToBase_comp,
    aliveDown_comp_levelStruct S i]

private theorem inr_comp_eq_desc {A₁ A₀ P Q Z : Scheme.{u}} (φ : Q ⟶ A₀)
    (τ : (A₁ ⨿ (P ⨿ Q)) ⟶ (A₀ ⨿ P)) (u : (A₁ ⨿ (P ⨿ Q)) ⟶ Z) (v : (A₀ ⨿ P) ⟶ Z)
    (w : Q ⟶ Z)
    (hτ : (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ τ
        = coprod.desc (coprod.inr : P ⟶ (A₀ ⨿ P)) (φ ≫ (coprod.inl : A₀ ⟶ (A₀ ⨿ P))))
    (hv : τ ≫ v = u)
    (hw : φ ≫ ((coprod.inl : A₀ ⟶ (A₀ ⨿ P)) ≫ v) = w) :
    (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ u
      = coprod.desc ((coprod.inr : P ⟶ (A₀ ⨿ P)) ≫ v) w := by
  rw [← hw, ← hv, ← Category.assoc (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) τ v, hτ]
  apply coprod.hom_ext <;> simp

private theorem isSNC_reducedPreimage_frozenToBase {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    (S : ExtractSetup k Y pY)
    (hClopen : S.FrozenClopenInCenter) (hOffMarks : S.FrozenOffBoundary)
    (hSing : S.FrozenSingEqBoundary) (hCentersSNC : S.CentersSNC) (hMarks : S.BoundarySNC)
    (hLevels : S.LevelsSmooth) (hsncClopen : SNCRestrictsToClopen.{u})
    (i : ℕ) (hi : i < S.len) :
    IsSNC (reducedPreimage (S.frozenToBase i) (singularLocus pY)) := by
  obtain ⟨T, hTclosed, e, he⟩ := hClopen i hi
  have : AlgebraicGeometry.Smooth (S.levelStruct i) := hLevels i (le_of_lt hi)
  have hoi : AlgebraicGeometry.IsOpenImmersion e.inv := inferInstance
  have hgf : ∀ x : ↥(S.frozenScheme i), e.inv.base (e.hom.base x) = x := by
    intro x
    simp
  have hfg : ∀ x : ↥(T.toScheme), e.hom.base (e.inv.base x) = x := by
    intro x
    simp
  have hmor : e.inv ≫ (S.frozenι i ≫ S.aliveι i) = T.ι ≫ (S.ambientCenter i).subschemeι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : ∀ x : ↥(T.toScheme),
      (S.frozenι i ≫ S.aliveι i).base (e.inv.base x)
        = (T.ι ≫ (S.ambientCenter i).subschemeι).base x := by
    intro x
    have hh := congrArg (fun f : T.toScheme ⟶ S.level i => f.base x) hmor
    simpa using hh
  have hcond : ∀ D ∈ S.boundary i, ∀ C ∈ irreducibleComponents ↥(T.toScheme),
      ¬ ((T.ι ≫ (S.ambientCenter i).subschemeι).base '' C ⊆
        ((D.support : TopologicalSpace.Closeds ↥(S.level i)) : Set ↥(S.level i))) := by
    intro D hD C hC hsub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have hC' : e.inv.base '' C ∈ irreducibleComponents ↥(S.frozenScheme i) :=
      image_mem_irreducibleComponents_of_inverse e.hom.base e.inv.base
        (Scheme.Hom.continuous _) (Scheme.Hom.continuous _) hgf hfg hC
    have himg : (S.frozenι i ≫ S.aliveι i).base '' (e.inv.base '' C)
        = (T.ι ≫ (S.ambientCenter i).subschemeι).base '' C := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hbase x)
    have hoff := hOffMarks i hi j hj (e.inv.base '' C) hC'
    rw [List.get_eq_getElem] at hoff
    exact hoff (by rw [himg]; exact hsub)
  have hsnc1 := hsncClopen k (S.level i) (S.levelStruct i) (S.boundary i) (S.ambientCenter i)
      (hMarks i (le_of_lt hi)) (hCentersSNC i hi) T hTclosed hcond
  have hpre : ∀ W : Set ↥(S.level i),
      (T.ι ≫ (S.ambientCenter i).subschemeι).base ⁻¹' W
        = e.inv.base ⁻¹' ((S.frozenι i ≫ S.aliveι i).base ⁻¹' W) := by
    intro W
    ext x
    simp only [Set.mem_preimage]
    rw [← hbase x]
  have hJsupp : (((((S.boundary i).prod.comap
        (T.ι ≫ (S.ambientCenter i).subschemeι)).support) :
          TopologicalSpace.Closeds ↥(T.toScheme)) : Set ↥(T.toScheme))
      = (T.ι ≫ (S.ambientCenter i).subschemeι).base ⁻¹'
        (⋃ D ∈ S.boundary i,
          ((D.support : TopologicalSpace.Closeds ↥(S.level i)) : Set ↥(S.level i))) := by
    rw [support_comap_eq_preimage, support_prod_eq_iUnion]
  have hrp : reducedPreimage (e.inv ≫ S.frozenToBase i) (singularLocus pY)
      = ((S.boundary i).prod.comap (T.ι ≫ (S.ambientCenter i).subschemeι)).radical := by
    refine reducedPreimage_eq_radical _ _ _ ?_
    rw [hJsupp, hpre, ← hSing i hi, preimage_base_comp]
  refine IsSNC.of_jointly_surjective (reducedPreimage (S.frozenToBase i) (singularLocus pY))
      (fun _ : Unit => T.toScheme) (fun _ => e.inv) (fun _ => hoi) ?_ ?_
  · intro x
    exact ⟨(), e.hom.base x, hgf x⟩
  · intro _
    rw [comap_reducedPreimage_of_isOpenImmersion e.inv (S.frozenToBase i) (singularLocus pY), hrp]
    exact hsnc1

private theorem smooth_frozenTotalMap_comp {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY)
    (G : ∀ j, S.frozenTotal j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.frozenToBase j))
    (hSmooth : S.FrozenSmooth) :
    ∀ j, j ≤ S.len → AlgebraicGeometry.Smooth (G j ≫ pY) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact smooth_from_initial (G 0 ≫ pY)
  | succ j ih =>
      intro hj
      have hj' : j < S.len := hj
      have e1 : G (j + 1) ≫ pY
          = coprod.desc (G j ≫ pY) (S.frozenToBase j ≫ pY) :=
        (congrArg (fun t : S.frozenTotal (j + 1) ⟶ Y => t ≫ pY) (hG j)).trans
          (coprod.desc_comp pY (G j) (S.frozenToBase j))
      refine smooth_of_eq e1 ?_
      refine Desingularization.Blowup.smooth_coprod_desc _ _ (ih (le_of_lt hj')) ?_
      exact smooth_of_eq (frozenToBase_comp_eq S j) (hSmooth j hj')

private theorem dense_preimage_frozenTotalMap {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY)
    (G : ∀ j, S.frozenTotal j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.frozenToBase j))
    (hDense : S.FrozenDense) :
    ∀ j, j ≤ S.len → Dense ((G j).base ⁻¹' (pY.smoothLocus : Set ↥Y)) := by
  intro j
  induction j with
  | zero =>
      intro _
      have : IsEmpty ↥(S.frozenTotal 0) := (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
      exact dense_of_isEmpty_space _
  | succ j ih =>
      intro hj
      have hj' : j < S.len := hj
      refine dense_preimage_of_eq (hG j) _ ?_
      exact dense_preimage_coprod_desc _ _ _ (ih (le_of_lt hj')) (hDense j hj')

private theorem isSNC_reducedPreimage_frozenTotalMap {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    (S : ExtractSetup k Y pY) (G : ∀ j, S.frozenTotal j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.frozenToBase j))
    (hClopen : S.FrozenClopenInCenter) (hOffMarks : S.FrozenOffBoundary)
    (hSing : S.FrozenSingEqBoundary) (hCentersSNC : S.CentersSNC) (hMarks : S.BoundarySNC)
    (hLevels : S.LevelsSmooth) (hsncClopen : SNCRestrictsToClopen.{u}) :
    ∀ j, j ≤ S.len → IsSNC (reducedPreimage (G j) (singularLocus pY)) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact isSNC_of_isEmpty (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
        (reducedPreimage (G 0) (singularLocus pY))
  | succ j ih =>
      intro hj
      have hj' : j < S.len := hj
      refine isSNC_reducedPreimage_of_eq (hG j) _ ?_
      exact isSNC_reducedPreimage_coprod_desc _ _ _ (ih (le_of_lt hj'))
        (isSNC_reducedPreimage_frozenToBase S hClopen hOffMarks hSing hCentersSNC hMarks hLevels
          hsncClopen j hj')

private theorem isStrongResolution_prunedSeq_of_setup {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    (S : ExtractSetup k Y pY) (h : S.IsExtractionBlowup)
    (hEmpty : S.AliveEmptyAtEnd) (hSmooth : S.FrozenSmooth) (hDense : S.FrozenDense)
    (hCenters : S.CentersOverSing h) (hClopen : S.FrozenClopenInCenter)
    (hOffMarks : S.FrozenOffBoundary) (hSing : S.FrozenSingEqBoundary)
    (hCentersSNC : S.CentersSNC) (hLevels : S.LevelsSmooth) (hMarks : S.BoundarySNC)
    (hsncClopen : SNCRestrictsToClopen.{u}) (hproper : Desingularization.Blowup.BlowupIsProper.{u}) :
    IsStrongResolution k Y pY (S.prunedSeq h) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_locallyOfFiniteType pY
  have hFeq : ∀ j : ℕ, S.transition j ≫ (S.rawSeq h).structMap j
      = (S.rawSeq h).structMap (j + 1) := by
    intro j
    have hdown : (S.rawSeq h).down (Nat.le_succ j) = S.transition j := by
      rw [BlowupSeq.down_def]
      exact S.totalTower_map_succ j
    have hd := (S.rawSeq h).structMap_down (Nat.le_succ j)
    rw [hdown] at hd
    exact hd
  have hWeq : ∀ j : ℕ, S.frozenι j ≫ ((coprod.inl : S.aliveScheme j ⟶ S.totalSpace j) ≫
      (S.rawSeq h).structMap j) = S.frozenToBase j := by
    intro j
    rw [S.inl_comp_rawSeq_structMap h j]
    exact (S.frozenToBase_def j).symm
  have hGeq : ∀ j : ℕ,
      ((coprod.inr : S.frozenTotal (j + 1) ⟶ S.totalSpace (j + 1)) ≫
          (S.rawSeq h).structMap (j + 1))
        = coprod.desc ((coprod.inr : S.frozenTotal j ⟶ S.totalSpace j) ≫
            (S.rawSeq h).structMap j) (S.frozenToBase j) := fun j =>
    inr_comp_eq_desc (S.frozenι j) (S.transition j) ((S.rawSeq h).structMap (j + 1))
      ((S.rawSeq h).structMap j) (S.frozenToBase j) (coprod.inr_desc _ _) (hFeq j) (hWeq j)
  have haliveEmpty : IsEmpty ↥(S.aliveScheme S.len) := by
    have h2 : Set.range ⇑(S.aliveι S.len)
        = (((S.aliveIdeal S.len).support : TopologicalSpace.Closeds ↥(S.level S.len)) :
          Set ↥(S.level S.len)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _
    have h3 : (((S.aliveIdeal S.len).support : TopologicalSpace.Closeds ↥(S.level S.len)) :
        Set ↥(S.level S.len)) = ∅ := by
      have h1 : S.aliveIdeal S.len = ⊤ := hEmpty
      simp [h1, AlgebraicGeometry.Scheme.IdealSheafData.support_top]
    rw [h3] at h2
    exact Set.range_eq_empty_iff.mp h2
  have htop : (S.prunedSeq h).topMap
      = eqToHom (BlowupSeq.prune_top (S.rawSeq h)) ≫ (S.rawSeq h).topMap :=
    BlowupSeq.prune_topMap (S.rawSeq h)
  have htop2 : (S.rawSeq h).topMap = (S.rawSeq h).structMap S.len :=
    BlowupSeq.topMap_eq_structMap (S.rawSeq h)
  have hsmfroz : AlgebraicGeometry.Smooth
      (((coprod.inr : S.frozenTotal S.len ⟶ S.totalSpace S.len) ≫
        (S.rawSeq h).structMap S.len) ≫ pY) :=
    smooth_frozenTotalMap_comp S
      (fun j => (coprod.inr : S.frozenTotal j ⟶ S.totalSpace j) ≫ (S.rawSeq h).structMap j)
      hGeq hSmooth S.len le_rfl
  have hdnfroz : Dense ((((coprod.inr : S.frozenTotal S.len ⟶ S.totalSpace S.len) ≫
      (S.rawSeq h).structMap S.len)).base ⁻¹' (pY.smoothLocus : Set ↥Y)) :=
    dense_preimage_frozenTotalMap S
      (fun j => (coprod.inr : S.frozenTotal j ⟶ S.totalSpace j) ≫ (S.rawSeq h).structMap j)
      hGeq hDense S.len le_rfl
  have hsncfroz : IsSNC (reducedPreimage
      ((coprod.inr : S.frozenTotal S.len ⟶ S.totalSpace S.len) ≫
        (S.rawSeq h).structMap S.len) (singularLocus pY)) :=
    isSNC_reducedPreimage_frozenTotalMap S
      (fun j => (coprod.inr : S.frozenTotal j ⟶ S.totalSpace j) ≫ (S.rawSeq h).structMap j)
      hGeq hClopen hOffMarks hSing hCentersSNC hMarks hLevels hsncClopen S.len le_rfl
  have hstruct : AlgebraicGeometry.Smooth ((S.rawSeq h).structMap S.len ≫ pY) := by
    refine smooth_of_isEmpty_left (A := S.aliveScheme S.len) (P := S.frozenTotal S.len)
      ((S.rawSeq h).structMap S.len ≫ pY) haliveEmpty ?_
    exact smooth_of_eq (Category.assoc _ _ _).symm hsmfroz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop, htop2]
    refine smooth_eqToHom_comp_comp _ _ _ ?_
    exact hstruct
  · rw [htop, htop2]
    exact isProper_eqToHom_comp _ _
      (isProper_structMap hproper (S.rawSeq h) S.len le_rfl)
  · exact isIso_restrict_topMap_smoothLocus pY _ (BlowupSeq.prune_centersOver _ hCenters)
  · rw [htop, htop2]
    refine dense_preimage_eqToHom_comp _ _ _ ?_
    exact dense_preimage_of_isEmpty_left (A := S.aliveScheme S.len) (P := S.frozenTotal S.len)
      _ _ haliveEmpty hdnfroz
  · exact BlowupSeq.prune_centersOver _ hCenters
  · rw [htop, htop2]
    refine isSNC_reducedPreimage_eqToHom_comp _ _ _ ?_
    exact isSNC_reducedPreimage_of_isEmpty_left (A := S.aliveScheme S.len)
      (P := S.frozenTotal S.len) _ _ haliveEmpty hsncfroz

theorem isStrongResolution_prunedSeq (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : EmptyFamilyIsSNCPosition.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hwork : ExtractionWorks A hemb hsnc hsm)
    (hEmpty : AffineAliveEmptyAtEnd A hemb hsnc hsm)
    (hSmooth : AffineFrozenSmooth A hemb hsnc hsm)
    (hDense : AffineFrozenDense A hemb hsnc hsm)
    (hCenters : AffineCentersOverSing A hemb hsnc hsm hwork)
    (hClopen : AffineFrozenClopenInCenter A hemb hsnc hsm)
    (hOffMarks : AffineFrozenOffBoundary A hemb hsnc hsm)
    (hSing : AffineFrozenSingEqBoundary A hemb hsnc hsm)
    (hCentersSNC : AffineCentersSNC A hemb hsnc hsm)
    (hLevels : AffineLevelsSmooth A hemb hsnc hsm)
    (hMarks : AffineBoundarySNC A hemb hsnc hsm)
    (hsncClopen : SNCRestrictsToClopen.{u}) (hproper : Desingularization.Blowup.BlowupIsProper.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y],
      IsStrongResolution k Y pY
        ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).prunedSeq (hwork k Y pY)) := by
  intro k _ _ Y pY _ _ _ _
  exact isStrongResolution_prunedSeq_of_setup (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)
    (hwork k Y pY) (hEmpty k Y pY) (hSmooth k Y pY) (hDense k Y pY) (hCenters k Y pY)
    (hClopen k Y pY) (hOffMarks k Y pY) (hSing k Y pY) (hCentersSNC k Y pY) (hLevels k Y pY)
    (hMarks k Y pY) hsncClopen hproper

end Hironaka

end
