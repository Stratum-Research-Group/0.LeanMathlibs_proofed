import Mathlib
import Foliation.EquivariantResolution.ClosedImmersionLift
import Foliation.EquivariantResolution.BlowupLift
import Foliation.EquivariantResolution.LiftIsoFamilies

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

set_option linter.style.haveILetI false

namespace Foliation.EquivariantResolution

open Statement Hironaka

section Tower

variable {k : Type u} [Field k]

open Classical in

noncomputable def blowupDataLiftTower (hB : ExistsUniqueLiftAlongBlowup.{u}) {X : Scheme.{u}} (d : BlowupData X)
    (p : X ⟶ Spec (CommRingCat.of k)) (θ0 : SchemeDerivation k (d.obj 0) (BlowupData.proj d 0 ≫ p)) :
    ∀ i : ℕ, SchemeDerivation k (d.obj i) (BlowupData.proj d i ≫ p)
  | 0 => θ0
  | i + 1 =>
    if h : i < d.length ∧ (blowupDataLiftTower hB d p θ0 i).Preserves (d.center i) then
      withStructMap (show BlowupData.proj d (i + 1) ≫ p = d.map i ≫ (BlowupData.proj d i ≫ p) by
          rw [BlowupData.proj_succ, Category.assoc])
        (hB k (d.obj i) (d.obj (i + 1)) (BlowupData.proj d i ≫ p) (d.map i) (d.center i) (d.isBlowup i h.1)
          (blowupDataLiftTower hB d p θ0 i) h.2).exists.choose
    else SchemeDerivation.zero k _ _

theorem blowupDataLiftTower_zero (hB : ExistsUniqueLiftAlongBlowup.{u}) {X : Scheme.{u}} (d : BlowupData X)
    (p : X ⟶ Spec (CommRingCat.of k)) (θ0 : SchemeDerivation k (d.obj 0) (BlowupData.proj d 0 ≫ p)) :
    blowupDataLiftTower hB d p θ0 0 = θ0 := rfl

theorem blowupDataLiftTower_succ_isLift (hB : ExistsUniqueLiftAlongBlowup.{u}) {X : Scheme.{u}} (d : BlowupData X)
    (p : X ⟶ Spec (CommRingCat.of k)) (θ0 : SchemeDerivation k (d.obj 0) (BlowupData.proj d 0 ≫ p)) (i : ℕ)
    (hi : i < d.length) (hp : (blowupDataLiftTower hB d p θ0 i).Preserves (d.center i)) :
    (blowupDataLiftTower hB d p θ0 (i + 1)).IsLift (d.map i) (blowupDataLiftTower hB d p θ0 i) := by
  have e : blowupDataLiftTower hB d p θ0 (i + 1) =
      withStructMap (show BlowupData.proj d (i + 1) ≫ p = d.map i ≫ (BlowupData.proj d i ≫ p) by
          rw [BlowupData.proj_succ, Category.assoc])
        (hB k (d.obj i) (d.obj (i + 1)) (BlowupData.proj d i ≫ p) (d.map i) (d.center i) (d.isBlowup i hi)
          (blowupDataLiftTower hB d p θ0 i) hp).exists.choose := by
    rw [blowupDataLiftTower, dif_pos ⟨hi, hp⟩]
  rw [e]
  exact (hB k (d.obj i) (d.obj (i + 1)) (BlowupData.proj d i ≫ p) (d.map i) (d.center i) (d.isBlowup i hi)
          (blowupDataLiftTower hB d p θ0 i) hp).exists.choose_spec

theorem der_eq_of_isLift_blowup (hB : ExistsUniqueLiftAlongBlowup.{u}) {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    (π : X' ⟶ X) (I : X.IdealSheafData) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (θ : SchemeDerivation k X p) (hθ : θ.Preserves I)
    {q₁ q₂ : X' ⟶ Spec (CommRingCat.of k)} (h₁ : q₁ = π ≫ p) (h₂ : q₂ = π ≫ p)
    (η₁ : SchemeDerivation k X' q₁) (η₂ : SchemeDerivation k X' q₂) (l₁ : η₁.IsLift π θ) (l₂ : η₂.IsLift π θ) :
    η₁.der = η₂.der := by
  subst h₁ h₂
  exact congrArg SchemeDerivation.der ((hB k X X' p π I hπ θ hθ).unique l₁ l₂)

end Tower

theorem liftsAlongAmbientTower_of_liftPreservesBlowupTransforms (hB : ExistsUniqueLiftAlongBlowup.{u}) (hT : LiftPreservesBlowupTransforms.{u}) : LiftsAlongAmbientTower.{u} := by
  intro hres hno k _ S X p ι _ _ s hcen θ θbar hι hlow
  obtain ⟨θb, hb0, hbs⟩ := hlow
  let D := BlowupData.ofSeq s
  let A := ambientTower ι D hres hno hcen
  let emb : ∀ i, D.obj i ⟶ A.obj i := fun i => ambientEmb ι D hres hno hcen i
  have hembCI : ∀ i, IsClosedImmersion (emb i) := isClosedImmersion_ambientEmb ι D hres hno hcen
  have h0 : BlowupData.proj A 0 ≫ p = p := by
    show (Iso.refl X).hom ≫ p = p
    simp
  let θ0 : SchemeDerivation k (A.obj 0) (BlowupData.proj A 0 ≫ p) := withStructMap h0 θ
  let θA := blowupDataLiftTower hB A p θ0
  have hprojD : ∀ i, BlowupData.proj D i = s.structMap i := BlowupData.ofSeq_proj s
  have hsm : ∀ i, s.structMap (i + 1) = s.blowupMap i ≫ s.structMap i := by
    intro i
    rw [BlowupSeq.blowupMap_eq_down, BlowupSeq.structMap_down]
  have hprojemb : ∀ i, emb i ≫ BlowupData.proj A i = BlowupData.proj D i ≫ ι := by
    intro i
    induction i with
    | zero =>
      show (s.isoZero.hom ≫ ι) ≫ (Iso.refl X).hom = s.isoZero.hom ≫ ι
      simp
    | succ i ih =>
      show emb (i + 1) ≫ (A.map i ≫ BlowupData.proj A i) = (D.map i ≫ BlowupData.proj D i) ≫ ι
      rw [← Category.assoc, ambientEmb_comp_map ι D hres hno hcen i, Category.assoc, ih, Category.assoc]
  have presC : ∀ i, i < s.length → (θb i).IsLift (emb i) (θA i) → (θA i).Preserves (A.center i) := by
    intro i hi hinv
    obtain ⟨ζ, hζ, -⟩ := existsUniqueInducedOnSubscheme k (D.obj i) (s.structMap i ≫ ι ≫ p) (θb i) (D.center i) (hbs i hi).1
    have hl := derivationLiftComp k _ _ _ _ _ _ (emb i) (D.center i).subschemeι (θA i) (θb i) ζ hinv hζ
    haveI := hembCI i
    exact liftPreservesKer k _ _ _ _ ((D.center i).subschemeι ≫ emb i) (θA i) ζ hl
  have inv : ∀ i, i ≤ s.length → (θb i).IsLift (emb i) (θA i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hl := derivationLiftComp k _ _ _ _ _ _ ι s.isoZero.hom θ θbar (θb 0) hι hb0
      exact isLift_congr_der rfl rfl hl
    | succ i ih =>
      intro hi
      have hi' : i < s.length := hi
      have hinv := ih hi'.le
      have hpc := presC i hi' hinv
      have hlA : (θA (i + 1)).IsLift (A.map i) (θA i) := blowupDataLiftTower_succ_isLift hB A p θ0 i hi' hpc
      have hkerI : (θA i).Preserves (emb i).ker := by
        haveI := hembCI i
        exact liftPreservesKer k _ _ _ _ (emb i) (θA i) (θb i) hinv
      have hq : A.map i ≫ (BlowupData.proj A i ≫ p) = BlowupData.proj A (i + 1) ≫ p := by
        rw [BlowupData.proj_succ, Category.assoc]
      have hkerS : (θA (i + 1)).Preserves (emb (i + 1)).ker := by
        have hk := (hT k (A.obj i) (A.obj (i + 1)) (BlowupData.proj A i ≫ p) (A.map i) (A.center i)
          (A.isBlowup i hi') (θA i) (withStructMap hq (θA (i + 1))) hpc (isLift_congr_der rfl rfl hlA)).2.2
          (emb i).ker hkerI
        rw [show emb (i + 1) = ambientEmb ι D hres hno hcen (i + 1) from rfl,
          ker_ambientEmb_succ ι D hres hno hcen i hi']
        exact preserves_congr_der rfl hk
      haveI := hembCI (i + 1)
      obtain ⟨η, hη, -⟩ := existsUniqueLiftToClosedImmersion k (A.obj (i + 1)) (D.obj (i + 1)) (BlowupData.proj A (i + 1) ≫ p)
        (emb (i + 1)) (θA (i + 1)) hkerS
      have hη2 := derivationLiftComp k _ _ _ _ _ _ (A.map i) (emb (i + 1)) (θA i) (θA (i + 1)) η hlA hη
      have hη3 : η.IsLift (D.map i ≫ emb i) (θA i) :=
        isLift_of_hom_eq (ambientEmb_comp_map ι D hres hno hcen i) hη2
      haveI := hembCI i
      have hη4 : η.IsLift (D.map i) (θb i) :=
        isLiftCancelClosedImmersion k _ _ _ _ _ _ (emb i) (D.map i) (θA i) (θb i) η hinv hη3
      have hq1 : emb (i + 1) ≫ BlowupData.proj A (i + 1) ≫ p = s.blowupMap i ≫ (s.structMap i ≫ ι ≫ p) := by
        have hq1' : emb (i + 1) ≫ BlowupData.proj A (i + 1) ≫ p = D.map i ≫ (BlowupData.proj D i ≫ ι ≫ p) := by
          rw [← Category.assoc, hprojemb (i + 1), BlowupData.proj_succ]
          simp only [Category.assoc]
        rw [hq1', hprojD i]
        rfl
      have hq2 : s.structMap (i + 1) ≫ ι ≫ p = s.blowupMap i ≫ (s.structMap i ≫ ι ≫ p) := by
        rw [hsm i]
        simp only [Category.assoc]
      have hder := der_eq_of_isLift_blowup hB (s.blowupMap i) (s.center i) (s.isBlowup_blowupMap i hi') (θb i)
        (hbs i hi').1 hq1 hq2 η (θb (i + 1)) hη4 (hbs i hi').2
      exact isLift_congr_der rfl hder hη
  rw [liftsAlongBlowupSeq_toSeq_iff]
  refine ⟨θA, ?_, fun i hi => ⟨presC i hi (inv i hi.le), blowupDataLiftTower_succ_isLift hB A p θ0 i hi (presC i hi (inv i hi.le))⟩⟩
  show θ0.IsLift (Iso.refl X).hom θ
  exact isLift_congr_der rfl rfl (isLift_derivationIdComp_id p θ)

theorem liftsAlongPrependIdentityBlowup : LiftsAlongPrependIdentityBlowup.{u} := by
  intro k _ X p Z hZ d θ hθZ hd
  rw [liftsAlongBlowupSeq_toSeq_iff] at hd ⊢
  obtain ⟨θs, h0, hst⟩ := hd
  have hproj : ∀ n, BlowupData.proj (BlowupData.prepend Z hZ d) (n + 1) = BlowupData.proj d n := by
    intro n
    induction n with
    | zero =>
      show d.isoZero.hom ≫ (Iso.refl X).hom = d.isoZero.hom
      simp
    | succ n ih =>
      show d.map n ≫ BlowupData.proj (BlowupData.prepend Z hZ d) (n + 1) = d.map n ≫ BlowupData.proj d n
      rw [ih]
  have hp0 : BlowupData.proj (BlowupData.prepend Z hZ d) 0 ≫ p = p := by
    show (Iso.refl X).hom ≫ p = p
    simp
  let θs' : ∀ i, SchemeDerivation k ((BlowupData.prepend Z hZ d).obj i)
      (BlowupData.proj (BlowupData.prepend Z hZ d) i ≫ p) := fun i =>
    match i with
    | 0 => withStructMap hp0 θ
    | n + 1 => withStructMap (congrArg (· ≫ p) (hproj n)) (θs n)
  refine ⟨θs', ?_, fun i hi => ?_⟩
  · show (withStructMap hp0 θ).IsLift (Iso.refl X).hom θ
    exact isLift_congr_der rfl rfl (isLift_derivationIdComp_id p θ)
  · cases i with
    | zero =>
      refine ⟨preserves_congr_der (θ := θ) rfl hθZ, ?_⟩
      show (withStructMap (congrArg (· ≫ p) (hproj 0)) (θs 0)).IsLift d.isoZero.hom (withStructMap hp0 θ)
      exact isLift_congr_der rfl rfl h0
    | succ n =>
      have hn : n < d.length := by
        have : n + 1 < d.length + 1 := hi
        omega
      refine ⟨preserves_congr_der rfl (hst n hn).1, ?_⟩
      show (withStructMap (congrArg (· ≫ p) (hproj (n + 1))) (θs (n + 1))).IsLift (d.map n)
        (withStructMap (congrArg (· ≫ p) (hproj n)) (θs n))
      exact isLift_congr_der rfl rfl (hst n hn).2

theorem divisorReductionPreIdealPreserved : DivisorReductionPreIdealPreserved.{u} := by
  intro T hV j hj θ hE
  unfold DivisorRedStep.preIdeal
  split_ifs with h
  · have := hV.isNoetherian
    have hN : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
    have hNE : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
      (T.boundary.get ⟨j, hj⟩).subschemeι.isClosedEmbedding.isInducing.noetherianSpace
    let V : (T.boundary.get ⟨j, hj⟩).subscheme.Opens := ⟨_, h⟩
    have hNV : TopologicalSpace.NoetherianSpace ↥V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
    obtain ⟨θE, hθE, -⟩ := existsUniqueInducedOnSubscheme T.base T.scheme T.structMap θ (T.boundary.get ⟨j, hj⟩) hE
    obtain ⟨θV, hθV, -⟩ := existsUniqueLiftOpenImmersion T.base (T.boundary.get ⟨j, hj⟩).subscheme V.toScheme
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) V.ι θE
    have hl := derivationLiftComp T.base _ _ _ _ _ _ (T.boundary.get ⟨j, hj⟩).subschemeι V.ι θ θE θV hθE hθV
    haveI : QuasiCompact (V.ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
      ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
    exact liftPreservesKer T.base _ _ _ _ (V.ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) θ θV hl
  · intro U a _
    simp

end Foliation.EquivariantResolution
