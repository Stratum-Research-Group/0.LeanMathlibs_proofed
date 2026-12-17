import Foliation.EquivariantResolution.ComponentIdealPreservation
import Foliation.EquivariantResolution.ClosedImmersionLift
import Foliation.EquivariantResolution.PreservedIdealSheaf
import Foliation.EquivariantResolution.StrictTransformPreserves
import Foliation.EquivariantResolution.LocalIsomorphism

universe u

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

section Glue

variable {k : Type u} [Field k]

noncomputable def coprodDerivation {X₁ X₂ : Scheme.{u}} {q₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {q₂ : X₂ ⟶ Spec (CommRingCat.of k)} (θ₁ : SchemeDerivation k X₁ q₁) (θ₂ : SchemeDerivation k X₂ q₂) :
    SchemeDerivation k (X₁ ⨿ X₂) (coprod.desc q₁ q₂) :=
  (existsUniqueCoprodDerivation k X₁ X₂ (coprod.desc q₁ q₂) (withStructMap (coprod.inl_desc q₁ q₂) θ₁)
    (withStructMap (coprod.inr_desc q₁ q₂) θ₂)).exists.choose

theorem isLift_inl_coprodDerivation {X₁ X₂ : Scheme.{u}} {q₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {q₂ : X₂ ⟶ Spec (CommRingCat.of k)} (θ₁ : SchemeDerivation k X₁ q₁) (θ₂ : SchemeDerivation k X₂ q₂) :
    θ₁.IsLift coprod.inl (coprodDerivation θ₁ θ₂) :=
  (existsUniqueCoprodDerivation k X₁ X₂ (coprod.desc q₁ q₂) (withStructMap (coprod.inl_desc q₁ q₂) θ₁)
    (withStructMap (coprod.inr_desc q₁ q₂) θ₂)).exists.choose_spec.1

theorem isLift_inr_coprodDerivation {X₁ X₂ : Scheme.{u}} {q₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {q₂ : X₂ ⟶ Spec (CommRingCat.of k)} (θ₁ : SchemeDerivation k X₁ q₁) (θ₂ : SchemeDerivation k X₂ q₂) :
    θ₂.IsLift coprod.inr (coprodDerivation θ₁ θ₂) :=
  (existsUniqueCoprodDerivation k X₁ X₂ (coprod.desc q₁ q₂) (withStructMap (coprod.inl_desc q₁ q₂) θ₁)
    (withStructMap (coprod.inr_desc q₁ q₂) θ₂)).exists.choose_spec.2

noncomputable def inducedOnSubscheme {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} (θ : SchemeDerivation k X p)
    (I : X.IdealSheafData) : SchemeDerivation k I.subscheme (I.subschemeι ≫ p) := by
  classical
  exact if hP : θ.Preserves I then (existsUniqueInducedOnSubscheme k X p θ I hP).exists.choose else SchemeDerivation.zero k _ _

theorem inducedOnSubscheme_isLift {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} (θ : SchemeDerivation k X p)
    (I : X.IdealSheafData) (hP : θ.Preserves I) : (inducedOnSubscheme θ I).IsLift I.subschemeι θ := by
  unfold inducedOnSubscheme
  rw [dif_pos hP]
  exact (existsUniqueInducedOnSubscheme k X p θ I hP).exists.choose_spec

theorem isLift_congr_der' {X Y : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)}
    {q q' : Y ⟶ Spec (CommRingCat.of k)} (π : Y ⟶ X) {θ : SchemeDerivation k X p} {θ₁ : SchemeDerivation k X p'}
    {η : SchemeDerivation k Y q} {η₁ : SchemeDerivation k Y q'} (h : θ₁.der = θ.der) (h' : η₁.der = η.der) :
    η.IsLift π θ → η₁.IsLift π θ₁ := by
  intro hL U V e a
  rw [h, h']
  exact hL U V e a

theorem preserves_congr_der' {X : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)}
    {θ : SchemeDerivation k X p} {θ₁ : SchemeDerivation k X p'} (h : θ₁.der = θ.der) (I : X.IdealSheafData) :
    θ.Preserves I → θ₁.Preserves I := by
  intro hP U a ha
  rw [h]
  exact hP U a ha

theorem mem_range_inl_or_mem_range_inr {X₁ X₂ : Scheme.{u}} (y : (X₁ ⨿ X₂ : Scheme.{u})) :
    y ∈ Set.range (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).base ∨ y ∈ Set.range (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).base := by
  have := (isCompl_range_inl_inr X₁ X₂).sup_eq_top
  have hy : y ∈ (Set.range (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).base ⊔ Set.range (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).base) := by
    rw [this]; trivial
  exact hy

theorem isLift_of_hom_eq' {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {θ : SchemeDerivation k X p} {η : SchemeDerivation k Y q} {π π' : Y ⟶ X} (h : π = π')
    (hL : η.IsLift π' θ) : η.IsLift π θ := h ▸ hL

theorem isOpenImmersion_inl_comp_inr {A B C : Scheme.{u}} :
    IsOpenImmersion ((coprod.inl : B ⟶ B ⨿ C) ≫ (coprod.inr : B ⨿ C ⟶ A ⨿ (B ⨿ C))) := inferInstance

theorem isOpenImmersion_inr_comp_inr {A B C : Scheme.{u}} :
    IsOpenImmersion ((coprod.inr : C ⟶ B ⨿ C) ≫ (coprod.inr : B ⨿ C ⟶ A ⨿ (B ⨿ C))) := inferInstance

theorem inl_comp_inr_comp_desc_desc {A B C T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (h : C ⟶ T) :
    ((coprod.inl : B ⟶ B ⨿ C) ≫ (coprod.inr : B ⨿ C ⟶ A ⨿ (B ⨿ C))) ≫ coprod.desc f (coprod.desc g h) = g := by
  rw [Category.assoc, coprod.inr_desc, coprod.inl_desc]

theorem inr_comp_inr_comp_desc_desc {A B C T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (h : C ⟶ T) :
    ((coprod.inr : C ⟶ B ⨿ C) ≫ (coprod.inr : B ⨿ C ⟶ A ⨿ (B ⨿ C))) ≫ coprod.desc f (coprod.desc g h) = h := by
  rw [Category.assoc, coprod.inr_desc, coprod.inr_desc]

end Glue

section Setup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType pY]

noncomputable abbrev extractionLevelStructMap (S : ExtractSetup k Y pY) (i : ℕ) : S.level i ⟶ Spec (CommRingCat.of k) :=
  S.ambientSeq.structMap i ≫ S.ambientStruct

noncomputable def extractionAliveDerivation (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    (i : ℕ) : SchemeDerivation k (S.aliveScheme i) (S.aliveι i ≫ extractionLevelStructMap S i) :=
  inducedOnSubscheme (θa i) (S.aliveIdeal i)

noncomputable def extractionFrozenDerivation (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    (i : ℕ) : SchemeDerivation k (S.frozenScheme i) (S.frozenι i ≫ S.aliveι i ≫ extractionLevelStructMap S i) :=
  inducedOnSubscheme (extractionAliveDerivation S θa i) (S.frozenIdeal i)

noncomputable def extractionFrozenTotalDerivation (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    (i : ℕ) : Σ q : S.frozenTotal i ⟶ Spec (CommRingCat.of k), SchemeDerivation k (S.frozenTotal i) q :=
  Nat.rec (motive := fun j => Σ q : S.frozenTotal j ⟶ Spec (CommRingCat.of k),
      SchemeDerivation k (S.frozenTotal j) q)
    ⟨initial.to _, SchemeDerivation.zero k _ _⟩
    (fun j ih => ⟨coprod.desc ih.1 (S.frozenι j ≫ S.aliveι j ≫ extractionLevelStructMap S j), coprodDerivation ih.2 (extractionFrozenDerivation S θa j)⟩) i

noncomputable def extractionTotalDerivation (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    (i : ℕ) : SchemeDerivation k (S.totalSpace i) (coprod.desc (S.aliveι i ≫ extractionLevelStructMap S i) (extractionFrozenTotalDerivation S θa i).1) :=
  coprodDerivation (extractionAliveDerivation S θa i) (extractionFrozenTotalDerivation S θa i).2

theorem preserves_aliveIdeal_of_preserves_ambientCenter (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    (hcen : ∀ i, i < S.len → (θa i).Preserves (S.ambientCenter i))
    (hstep : ∀ i, i < S.len → (θa (i + 1)).IsLift (S.blowdown i) (θa i))
    (h0 : (θa 0).Preserves (S.aliveIdeal 0)) : ∀ i, i ≤ S.len → (θa i).Preserves (S.aliveIdeal i) := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have hlt : i < S.len := hi
    have hsm : S.blowdown i ≫ extractionLevelStructMap S i = extractionLevelStructMap S (i + 1) := by
      show S.ambientSeq.blowupMap i ≫ S.ambientSeq.structMap i ≫ S.ambientStruct =
        S.ambientSeq.structMap (i + 1) ≫ S.ambientStruct
      rw [S.ambientSeq.structMap_succ, Category.assoc]
    exact (liftPreservesBlowupTransforms k _ _ (extractionLevelStructMap S i) (S.blowdown i) (S.ambientCenter i) (S.ambientSeq.isBlowup i hlt)
      (θa i) (withStructMap hsm (θa (i + 1))) (hcen i hlt) (hstep i hlt)).2.2 (S.aliveIdeal i) (ih hlt.le)

theorem extractionAliveDerivation_isLift (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    {i : ℕ} (hP : (θa i).Preserves (S.aliveIdeal i)) : (extractionAliveDerivation S θa i).IsLift (S.aliveι i) (θa i) :=
  inducedOnSubscheme_isLift _ _ hP

theorem extractionAliveDerivation_isLift_aliveMap (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    (hstep : ∀ i, i < S.len → (θa (i + 1)).IsLift (S.blowdown i) (θa i)) {i : ℕ} (hlt : i < S.len)
    (hP : (θa i).Preserves (S.aliveIdeal i)) (hP' : (θa (i + 1)).Preserves (S.aliveIdeal (i + 1))) :
    (extractionAliveDerivation S θa (i + 1)).IsLift (S.aliveMap i) (extractionAliveDerivation S θa i) := by
  refine isLiftCancelClosedImmersion k (S.level i) (S.aliveScheme i) (S.aliveScheme (i + 1)) (extractionLevelStructMap S i) _ _ (S.aliveι i)
    (S.aliveMap i) (θa i) (extractionAliveDerivation S θa i) (extractionAliveDerivation S θa (i + 1)) (extractionAliveDerivation_isLift S θa hP) ?_
  rw [S.aliveMap_comp]
  exact derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _ (hstep i hlt) (extractionAliveDerivation_isLift S θa hP')

theorem extractionAliveDerivation_preserves_frozenIdeal (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    {i : ℕ} [AlgebraicGeometry.IsNoetherian (S.level i)] : (extractionAliveDerivation S θa i).Preserves (S.frozenIdeal i) := by
  haveI := S.aliveScheme_noetherianSpace i
  apply vanishingIdealOfComponentsPreserved k _ _ _ (S.frozenClosed i)
  intro x hx
  rw [S.frozenClosed_coe i, S.frozenLocus_eq i] at hx
  obtain ⟨C, hC, hxC⟩ := hx
  refine ⟨C, ((S.mem_frozenComponents i C).mp hC).1, hxC, ?_⟩
  rw [S.frozenClosed_coe i, S.frozenLocus_eq i]
  exact Set.subset_sUnion_of_mem hC

theorem extractionFrozenDerivation_isLift (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    {i : ℕ} [AlgebraicGeometry.IsNoetherian (S.level i)] : (extractionFrozenDerivation S θa i).IsLift (S.frozenι i) (extractionAliveDerivation S θa i) :=
  inducedOnSubscheme_isLift _ _ (extractionAliveDerivation_preserves_frozenIdeal S θa)

theorem extractionAliveDerivation_preserves_aliveCenter (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    {i : ℕ} [AlgebraicGeometry.IsNoetherian (S.level i)] (hcen : (θa i).Preserves (S.ambientCenter i))
    (hP : (θa i).Preserves (S.aliveIdeal i)) : (extractionAliveDerivation S θa i).Preserves (S.aliveCenter i) := by
  haveI := S.aliveScheme_noetherianSpace i
  have htr : (extractionAliveDerivation S θa i).Preserves (S.ambientCenterTrace i) :=
    preservesComapOfLift k _ _ _ _ (S.aliveι i) (θa i) (extractionAliveDerivation S θa i) _ (extractionAliveDerivation_isLift S θa hP) hcen
  have hV := openImmersionLift_isLift (S.frozenCompl i).ι (extractionAliveDerivation S θa i)
  exact preservesClosureOfOpenSubscheme k _ _ (extractionAliveDerivation S θa i) (S.frozenCompl i) _ _ hV
    (preservesComapOfLift k _ _ _ _ (S.frozenCompl i).ι _ _ _ hV htr) inferInstance

theorem extractionTotalDerivation_isLift_transition (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    (hstep : ∀ i, i < S.len → (θa (i + 1)).IsLift (S.blowdown i) (θa i)) {i : ℕ} (hlt : i < S.len)
    [AlgebraicGeometry.IsNoetherian (S.level i)]
    (hP : (θa i).Preserves (S.aliveIdeal i)) (hP' : (θa (i + 1)).Preserves (S.aliveIdeal (i + 1))) :
    (extractionTotalDerivation S θa (i + 1)).IsLift (S.transition i) (extractionTotalDerivation S θa i) := by
  apply isLiftOfOpenCoverSource k _ _ _ _ (S.transition i) (extractionTotalDerivation S θa i) (extractionTotalDerivation S θa (i + 1))
  intro y
  rcases mem_range_inl_or_mem_range_inr y with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · refine ⟨_, coprod.inl, inferInstance, _, extractionAliveDerivation S θa (i + 1), ⟨z, rfl⟩, isLift_inl_coprodDerivation _ _, ?_⟩
    rw [S.transition_inl]
    exact derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _ (isLift_inl_coprodDerivation _ _) (extractionAliveDerivation_isLift_aliveMap S θa hstep hlt hP hP')
  · rcases mem_range_inl_or_mem_range_inr (X₁ := S.frozenTotal i) (X₂ := S.frozenScheme i) z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine ⟨S.frozenTotal i, _, isOpenImmersion_inl_comp_inr, _, (extractionFrozenTotalDerivation S θa i).2, ⟨w, rfl⟩, ?_, ?_⟩
      · exact derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _
          (isLift_inr_coprodDerivation (extractionAliveDerivation S θa (i + 1)) (extractionFrozenTotalDerivation S θa (i + 1)).2)
          (isLift_inl_coprodDerivation (extractionFrozenTotalDerivation S θa i).2 (extractionFrozenDerivation S θa i))
      · exact isLift_of_hom_eq' (inl_comp_inr_comp_desc_desc _ _ _) (isLift_inr_coprodDerivation _ _)
    · refine ⟨S.frozenScheme i, _, isOpenImmersion_inr_comp_inr, _, extractionFrozenDerivation S θa i, ⟨w, rfl⟩, ?_, ?_⟩
      · exact derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _
          (isLift_inr_coprodDerivation (extractionAliveDerivation S θa (i + 1)) (extractionFrozenTotalDerivation S θa (i + 1)).2)
          (isLift_inr_coprodDerivation (extractionFrozenTotalDerivation S θa i).2 (extractionFrozenDerivation S θa i))
      · exact isLift_of_hom_eq' (inr_comp_inr_comp_desc_desc _ _ _)
          (derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _ (isLift_inl_coprodDerivation _ _) (extractionFrozenDerivation_isLift S θa))

theorem extractionTotalDerivation_preserves_totalCenter (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    {i : ℕ} [AlgebraicGeometry.IsNoetherian (S.level i)] (hcen : (θa i).Preserves (S.ambientCenter i))
    (hP : (θa i).Preserves (S.aliveIdeal i)) : (extractionTotalDerivation S θa i).Preserves (S.totalCenter i) := by
  have hC := extractionAliveDerivation_preserves_aliveCenter S θa hcen hP
  have h1 : (inducedOnSubscheme (extractionAliveDerivation S θa i) (S.aliveCenter i)).IsLift ((S.aliveCenter i).subschemeι ≫ coprod.inl)
      (extractionTotalDerivation S θa i) :=
    derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _ (isLift_inl_coprodDerivation _ _) (inducedOnSubscheme_isLift _ _ hC)
  exact liftPreservesKer k _ _ _ _ ((S.aliveCenter i).subschemeι ≫ coprod.inl) (extractionTotalDerivation S θa i) _ h1

theorem extractionTotalDerivation_isLift_totalIsoZero (S : ExtractSetup k Y pY) (θa : ∀ i : ℕ, SchemeDerivation k (S.level i) (extractionLevelStructMap S i))
    (θ : SchemeDerivation k Y pY) (hθ : θ.IsLift (S.emb ≫ S.ambientSeq.isoZero.inv) (θa 0))
    (hP : (θa 0).Preserves (S.aliveIdeal 0)) : (extractionTotalDerivation S θa 0).IsLift S.totalIsoZero.hom θ := by
  apply isLiftOfOpenCoverSource k _ _ _ _ S.totalIsoZero.hom θ (extractionTotalDerivation S θa 0)
  intro y
  rcases mem_range_inl_or_mem_range_inr y with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · refine ⟨_, coprod.inl, inferInstance, _, extractionAliveDerivation S θa 0, ⟨z, rfl⟩, isLift_inl_coprodDerivation _ _, ?_⟩
    haveI := S.emb_closedImmersion
    refine isLiftCancelClosedImmersion k (S.level 0) Y (S.aliveScheme 0) (extractionLevelStructMap S 0) pY _ (S.emb ≫ S.ambientSeq.isoZero.inv)
      (coprod.inl ≫ S.totalIsoZero.hom) (θa 0) θ (extractionAliveDerivation S θa 0) hθ ?_
    have e : (coprod.inl ≫ S.totalIsoZero.hom) ≫ S.emb ≫ S.ambientSeq.isoZero.inv = S.aliveι 0 := by
      rw [Category.assoc]
      exact S.totalIsoZero_spec
    rw [e]
    exact extractionAliveDerivation_isLift S θa hP
  · haveI : IsEmpty ↥(S.frozenTotal 0) := inferInstanceAs (IsEmpty ↥(⊥_ Scheme.{u}))
    exact isEmptyElim z

end Setup

theorem derivationsLiftAlongExtraction : DerivationsLiftAlongExtraction.{u} := by
  intro k _ _ Y _ pY _ S h hN hAmb θ
  haveI := S.emb_closedImmersion
  obtain ⟨θA, hθA⟩ := closedInAffineSpaceDerivationExtends k Y (ULift.{u} (Fin S.dim)) S.emb (withStructMap S.emb_comp θ)
  have hθA' : θ.IsLift S.emb θA := hθA
  have hker : θA.Preserves (Scheme.Hom.ker S.emb) := liftPreservesKer k _ _ _ _ S.emb θA θ hθA'
  obtain ⟨θa, ha0, hastep⟩ := hAmb θA hker
  have hcen : ∀ i, i < S.len → (θa i).Preserves (S.ambientCenter i) := fun i hi => (hastep i hi).1
  have hstep : ∀ i, i < S.len → (θa (i + 1)).IsLift (S.blowdown i) (θa i) := fun i hi => (hastep i hi).2
  have hθ0 : θ.IsLift (S.emb ≫ S.ambientSeq.isoZero.inv) (θa 0) := by
    refine isLift_cancel_of_isLocalIso (S.emb ≫ S.ambientSeq.isoZero.inv) S.ambientSeq.isoZero.hom
      (isLocalIso_of_isOpenImmersion _) θA (θa 0) θ ha0 ?_
    have e : (S.emb ≫ S.ambientSeq.isoZero.inv) ≫ S.ambientSeq.isoZero.hom = S.emb := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [e]
    exact hθA'
  have hP0 : (θa 0).Preserves (S.aliveIdeal 0) :=
    liftPreservesKer k _ _ _ _ (S.emb ≫ S.ambientSeq.isoZero.inv) (θa 0) θ hθ0
  have hP := preserves_aliveIdeal_of_preserves_ambientCenter S θa hcen hstep hP0
  let s := S.rawSeq h
  let q : ∀ i : ℕ, s.obj i ⟶ Spec (CommRingCat.of k) := fun i =>
    coprod.desc (S.aliveι i ≫ extractionLevelStructMap S i) (extractionFrozenTotalDerivation S θa i).1
  let Θ : ∀ i : ℕ, SchemeDerivation k (s.obj i) (q i) := fun i => extractionTotalDerivation S θa i
  have hΘstep : ∀ i, i < s.length → (Θ (i + 1)).IsLift (s.blowupMap i) (Θ i) := by
    intro i hi
    have hlt : i < S.len := hi
    haveI := hN i hlt.le
    have e : s.blowupMap i = S.transition i := by
      rw [BlowupSeq.blowupMap_eq_down, BlowupSeq.down_def]
      exact S.totalTower_map_succ i
    rw [e]
    exact extractionTotalDerivation_isLift_transition S θa hstep hlt (hP i hlt.le) (hP (i + 1) hlt)
  have hΘ0 : (Θ 0).IsLift s.isoZero.hom θ := extractionTotalDerivation_isLift_totalIsoZero S θa θ hθ0 hP0
  have hL : ∀ i, i ≤ S.len → (Θ i).IsLift (s.structMap i) θ := by
    intro i hi
    exact derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _ hΘ0 (isLift_blowupSeqDown hΘstep (Nat.zero_le i) hi)
  classical
  let θs : ∀ i : ℕ, SchemeDerivation k (s.obj i) (s.structMap i ≫ pY) := fun i =>
    if hi : i ≤ S.len then (existsLiftWithPullbackStructMap k Y (s.obj i) pY (q i) (s.structMap i) θ (Θ i) (hL i hi)).choose
    else SchemeDerivation.zero k _ _
  have hθs : ∀ i, i ≤ S.len → (θs i).der = (Θ i).der := by
    intro i hi
    show (if hi : i ≤ S.len then (existsLiftWithPullbackStructMap k Y (s.obj i) pY (q i) (s.structMap i) θ (Θ i) (hL i hi)).choose
      else SchemeDerivation.zero k _ _).der = _
    rw [dif_pos hi]
    exact (existsLiftWithPullbackStructMap k Y (s.obj i) pY (q i) (s.structMap i) θ (Θ i) (hL i hi)).choose_spec
  have hraw : LiftsAlongBlowupSeq s pY θ := by
    refine ⟨θs, isLift_congr_der' _ rfl (hθs 0 (Nat.zero_le _)) hΘ0, fun i hi => ⟨?_, ?_⟩⟩
    · have hlt : i < S.len := hi
      haveI := hN i hlt.le
      exact preserves_congr_der' (hθs i hlt.le) _ (extractionTotalDerivation_preserves_totalCenter S θa (hcen i hlt) (hP i hlt.le))
    · have hlt : i < S.len := hi
      exact isLift_congr_der' _ (hθs i hlt.le) (hθs (i + 1) hlt) (hΘstep i hi)
  exact liftsAlongPrune k Y s pY θ hraw

end Foliation.EquivariantResolution
