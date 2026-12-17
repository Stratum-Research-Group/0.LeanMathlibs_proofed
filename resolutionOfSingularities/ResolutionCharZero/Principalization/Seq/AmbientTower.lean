import Mathlib
import Foliation.Compat.Blowups.BlowupExistence
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.SeqRel
import Foliation.Compat.Blowups.StrictTransform
import Foliation.Compat.Blowups.SchemeMorphismProperties
import ResolutionCharZero.Principalization.Seq.BlowupData
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

def BlowupOfNoetherianIsNoetherian : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z → AlgebraicGeometry.IsNoetherian X'

structure AmbientStage {S : Scheme.{u}} (s : BlowupData S) (n : ℕ) : Type (u + 1) where
  amb : Scheme.{u}
  emb : s.obj n ⟶ amb
  emb_isClosedImmersion : AlgebraicGeometry.IsClosedImmersion emb
  amb_isNoetherian : n ≤ s.length → AlgebraicGeometry.IsNoetherian amb

private theorem isClosedImmersion_isoZero_comp_aux {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (s : BlowupData S) :
    AlgebraicGeometry.IsClosedImmersion (s.isoZero.hom ≫ ι) := by
  have : AlgebraicGeometry.IsClosedImmersion s.isoZero.hom := inferInstance
  infer_instance

private theorem isNoetherian_blowup_aux (hno : BlowupOfNoetherianIsNoetherian.{u})
    {A : Scheme.{u}} (hA : AlgebraicGeometry.IsNoetherian A) (Z : A.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (Desingularization.Blowup.blowup Z) := by
  have := hA
  exact hno A (Desingularization.Blowup.blowup Z) (Desingularization.Blowup.blowup.proj Z) Z (Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj Z)

private theorem comap_imageIdeal {S' A : Scheme.{u}} (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) :
    (imageIdeal σ J).comap σ = J := by
  have h : imageIdeal σ J = J.map σ := rfl
  rw [h]
  exact Desingularization.Blowup.comap_map_of_isClosedImmersion σ J

private theorem support_comap_subset {S' A : Scheme.{u}} (σ : S' ⟶ A) (Z : A.IdealSheafData) :
    σ.base ⁻¹' (Z.support : Set ↥A) ⊆ ((Z.comap σ).support : Set ↥S') := by
  simp [Scheme.IdealSheafData.support_comap]

private theorem exists_step_aux (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    {S' A : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian A] (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) {S'' : Scheme.{u}}
    (f : S'' ⟶ S') (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f J)
    (hc : ∀ T ∈ irreducibleComponents ↥S', ¬ T ⊆ (J.support : Set ↥S')) :
    ∃ τ : S'' ⟶ Desingularization.Blowup.blowup (imageIdeal σ J),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ Desingularization.Blowup.blowup.proj (imageIdeal σ J) = f ≫ σ ∧
      τ.ker = Desingularization.Blowup.strictTransform (Desingularization.Blowup.blowup.proj (imageIdeal σ J)) (imageIdeal σ J) σ.ker := by
  have hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf (Desingularization.Blowup.blowup.proj (imageIdeal σ J)) (imageIdeal σ J) :=
    Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj _
  have hcomap : (imageIdeal σ J).comap σ = J := comap_imageIdeal σ J
  have hsupp : ∀ T ∈ irreducibleComponents ↥S',
      ¬ (σ.base '' T) ⊆ ((imageIdeal σ J).support : Set ↥A) := by
    intro T hT hsub
    refine hc T hT ?_
    have h2 := (Set.image_subset_iff.mp hsub).trans (support_comap_subset σ (imageIdeal σ J))
    rwa [hcomap] at h2
  obtain ⟨ψ, hψ1, hψ2⟩ := hres A (Desingularization.Blowup.blowup (imageIdeal σ J)) S' σ
    (Desingularization.Blowup.blowup.proj (imageIdeal σ J)) (imageIdeal σ J) hπ hsupp
  rw [hcomap] at hψ2
  have hab : hψ2.lift f hf.1 ≫ ψ = f := hψ2.lift_comp f hf.1
  have hba : hf.lift ψ hψ2.1 ≫ f = ψ := hf.lift_comp ψ hψ2.1
  have hid1 : hψ2.lift f hf.1 ≫ hf.lift ψ hψ2.1 = 𝟙 S'' := by
    refine hf.hom_ext hf.1 ?_ (Category.id_comp f)
    rw [Category.assoc, hba, hab]
  have hid2 : hf.lift ψ hψ2.1 ≫ hψ2.lift f hf.1 = 𝟙 _ := by
    refine (show Desingularization.Blowup.IsBlowupAlongIdealSheaf _ _ from hψ2).hom_ext hψ2.1 ?_ (Category.id_comp ψ)
    rw [Category.assoc, hab, hba]
  have : IsIso (hψ2.lift f hf.1) := ⟨⟨hf.lift ψ hψ2.1, hid1, hid2⟩⟩
  refine ⟨hψ2.lift f hf.1 ≫
      (Desingularization.Blowup.strictTransform (Desingularization.Blowup.blowup.proj (imageIdeal σ J)) (imageIdeal σ J) σ.ker).subschemeι,
    inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hψ1, ← Category.assoc, hab]
  · rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _

private theorem exists_ambientStepHom (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (_hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ∃ τ : s.obj (n + 1) ⟶ Desingularization.Blowup.blowup (imageIdeal σ (s.center n)),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ Desingularization.Blowup.blowup.proj (imageIdeal σ (s.center n)) = s.map n ≫ σ ∧
      τ.ker = Desingularization.Blowup.strictTransform (Desingularization.Blowup.blowup.proj (imageIdeal σ (s.center n)))
          (imageIdeal σ (s.center n)) σ.ker := by
  have := hσ
  have := hA
  have : AlgebraicGeometry.IsLocallyNoetherian A := inferInstance
  exact exists_step_aux hres σ (s.center n) (s.map n) (s.isBlowup n hn) hc

private def ambientStepHom (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    s.obj (n + 1) ⟶ Desingularization.Blowup.blowup (imageIdeal σ (s.center n)) :=
  (exists_ambientStepHom hres hno s n hn A σ hσ hA hc).choose

private theorem isClosedImmersion_ambientStepHom (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    AlgebraicGeometry.IsClosedImmersion (ambientStepHom hres hno s n hn A σ hσ hA hc) :=
  (exists_ambientStepHom hres hno s n hn A σ hσ hA hc).choose_spec.1

private theorem ambientStepHom_comp (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ambientStepHom hres hno s n hn A σ hσ hA hc ≫ Desingularization.Blowup.blowup.proj (imageIdeal σ (s.center n)) =
      s.map n ≫ σ :=
  (exists_ambientStepHom hres hno s n hn A σ hσ hA hc).choose_spec.2.1

private theorem ker_ambientStepHom (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    (ambientStepHom hres hno s n hn A σ hσ hA hc).ker =
      Desingularization.Blowup.strictTransform (Desingularization.Blowup.blowup.proj (imageIdeal σ (s.center n)))
        (imageIdeal σ (s.center n)) σ.ker :=
  (exists_ambientStepHom hres hno s n hn A σ hσ hA hc).choose_spec.2.2

private def ambientStageZero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) : AmbientStage s 0 where
  amb := X
  emb := s.isoZero.hom ≫ ι
  emb_isClosedImmersion := isClosedImmersion_isoZero_comp_aux ι s
  amb_isNoetherian := fun _ => inferInstance

private def ambientStageStep (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : AmbientStage s n) :
    Σ t : AmbientStage s (n + 1), (t.amb ⟶ st.amb) :=
  if h : n < s.length then
    ⟨{ amb := Desingularization.Blowup.blowup (imageIdeal st.emb (s.center n))
       emb := ambientStepHom hres hno s n h st.amb st.emb st.emb_isClosedImmersion
         (st.amb_isNoetherian (Nat.le_of_lt h)) (hcen n h)
       emb_isClosedImmersion := isClosedImmersion_ambientStepHom hres hno s n h st.amb st.emb
         st.emb_isClosedImmersion (st.amb_isNoetherian (Nat.le_of_lt h)) (hcen n h)
       amb_isNoetherian := fun _ =>
         isNoetherian_blowup_aux hno (st.amb_isNoetherian (Nat.le_of_lt h))
           (imageIdeal st.emb (s.center n)) },
     Desingularization.Blowup.blowup.proj (imageIdeal st.emb (s.center n))⟩
  else
    ⟨{ amb := s.obj (n + 1)
       emb := 𝟙 (s.obj (n + 1))
       emb_isClosedImmersion := inferInstance
       amb_isNoetherian := fun hle => absurd (Nat.lt_of_succ_le hle) h },
     s.map n ≫ st.emb⟩

private theorem ambientStageStep_isBlowup (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : AmbientStage s n) (h : n < s.length) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (ambientStageStep hres hno s hcen n st).2 (imageIdeal st.emb (s.center n)) := by
  unfold ambientStageStep
  rw [dif_pos h]
  exact Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj _

private theorem ambientStageStep_emb_comp (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : AmbientStage s n) :
    (ambientStageStep hres hno s hcen n st).1.emb ≫ (ambientStageStep hres hno s hcen n st).2 =
      s.map n ≫ st.emb := by
  unfold ambientStageStep
  by_cases h : n < s.length
  · rw [dif_pos h]
    exact ambientStepHom_comp hres hno s n h st.amb st.emb st.emb_isClosedImmersion
      (st.amb_isNoetherian (Nat.le_of_lt h)) (hcen n h)
  · rw [dif_neg h]
    exact Category.id_comp _

private theorem ambientStageStep_ker (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) {S : Scheme.{u}} (s : BlowupData S)
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : AmbientStage s n) (h : n < s.length) :
    (ambientStageStep hres hno s hcen n st).1.emb.ker =
      Desingularization.Blowup.strictTransform (ambientStageStep hres hno s hcen n st).2
        (imageIdeal st.emb (s.center n)) st.emb.ker := by
  unfold ambientStageStep
  rw [dif_pos h]
  exact ker_ambientStepHom hres hno s n h st.amb st.emb st.emb_isClosedImmersion
    (st.amb_isNoetherian (Nat.le_of_lt h)) (hcen n h)

private def ambientStage {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ∀ n : ℕ, AmbientStage s n := fun n =>
  Nat.rec (motive := fun n => AmbientStage s n) (ambientStageZero ι s)
    (fun m st => (ambientStageStep hres hno s hcen m st).1) n

private def ambientStageMap {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (ambientStage ι s hres hno hcen (n + 1)).amb ⟶ (ambientStage ι s hres hno hcen n).amb :=
  (ambientStageStep hres hno s hcen n (ambientStage ι s hres hno hcen n)).2

private theorem isBlowup_ambientStageMap {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (ambientStageMap ι s hres hno hcen n)
      (imageIdeal (ambientStage ι s hres hno hcen n).emb (s.center n)) :=
  ambientStageStep_isBlowup hres hno s hcen n (ambientStage ι s hres hno hcen n) hn

def ambientTower {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) : BlowupData X where
  length := s.length
  obj := fun n => (ambientStage ι s hres hno hcen n).amb
  map := fun n => ambientStageMap ι s hres hno hcen n
  isoZero := Iso.refl X
  center := fun n => imageIdeal (ambientStage ι s hres hno hcen n).emb (s.center n)
  isBlowup := fun n hn => isBlowup_ambientStageMap ι s hres hno hcen n hn

def ambientEmb {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    s.obj n ⟶ (ambientTower ι s hres hno hcen).obj n :=
  (ambientStage ι s hres hno hcen n).emb

@[simp]
theorem ambientTower_length {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (ambientTower ι s hres hno hcen).length = s.length := rfl

theorem ambientTower_obj_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (ambientTower ι s hres hno hcen).obj 0 = X := rfl

theorem ambientTower_isoZero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (ambientTower ι s hres hno hcen).isoZero = Iso.refl X := rfl

@[simp]
theorem ambientTower_center {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (ambientTower ι s hres hno hcen).center n =
      imageIdeal (ambientEmb ι s hres hno hcen n) (s.center n) := rfl

theorem isNoetherian_ambientTower_obj {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((ambientTower ι s hres hno hcen).obj n) :=
  (ambientStage ι s hres hno hcen n).amb_isNoetherian hn

theorem isClosedImmersion_ambientEmb {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (ambientEmb ι s hres hno hcen n) :=
  (ambientStage ι s hres hno hcen n).emb_isClosedImmersion

theorem ambientEmb_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ambientEmb ι s hres hno hcen 0 = s.isoZero.hom ≫ ι := rfl

theorem ambientEmb_comp_map {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    ambientEmb ι s hres hno hcen (n + 1) ≫ (ambientTower ι s hres hno hcen).map n =
      s.map n ≫ ambientEmb ι s hres hno hcen n :=
  ambientStageStep_emb_comp hres hno s hcen n (ambientStage ι s hres hno hcen n)

theorem ker_ambientEmb_succ {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    (ambientEmb ι s hres hno hcen (n + 1)).ker =
      Desingularization.Blowup.strictTransform ((ambientTower ι s hres hno hcen).map n)
        ((ambientTower ι s hres hno hcen).center n)
        (ambientEmb ι s hres hno hcen n).ker :=
  ambientStageStep_ker hres hno s hcen n (ambientStage ι s hres hno hcen n) hn

theorem isPushforwardSeq_ambientTower {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupData S) (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (hcen : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    IsPushforwardSeq ι s.toSeq (ambientTower ι s hres hno hcen).toSeq := by
  refine ⟨rfl, ⟨fun i _ => ambientEmb ι s hres hno hcen i,
    fun i _ => isClosedImmersion_ambientEmb ι s hres hno hcen i, ?_, ?_, ?_, ?_⟩⟩
  · show (s.isoZero.hom ≫ ι) ≫ 𝟙 X = s.isoZero.hom ≫ ι
    exact Category.comp_id _
  · intro i hi
    show ambientEmb ι s hres hno hcen (i + 1) ≫
        (ambientTower ι s hres hno hcen).toSeq.blowupMap i =
      s.toSeq.blowupMap i ≫ ambientEmb ι s hres hno hcen i
    rw [BlowupData.toSeq_blowupMap, BlowupData.toSeq_blowupMap]
    exact ambientEmb_comp_map ι s hres hno hcen i
  · intro i _
    rfl
  · intro i hi
    show (ambientEmb ι s hres hno hcen (i + 1)).ker =
      Desingularization.Blowup.strictTransform ((ambientTower ι s hres hno hcen).toSeq.blowupMap i)
        ((ambientTower ι s hres hno hcen).toSeq.center i)
        (ambientEmb ι s hres hno hcen i).ker
    rw [BlowupData.toSeq_blowupMap]
    exact ker_ambientEmb_succ ι s hres hno hcen i hi

end Hironaka
