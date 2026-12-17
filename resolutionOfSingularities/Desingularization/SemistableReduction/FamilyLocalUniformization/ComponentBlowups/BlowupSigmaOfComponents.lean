import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.ComponentDecomposition
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
namespace SubschemeLifts

noncomputable def liftToSubscheme {X T : Scheme.{u}} (I : X.IdealSheafData) (f : T ⟶ X) (h : I ≤ f.ker) :
    T ⟶ I.subscheme :=
  f.toImage ≫ Scheme.IdealSheafData.inclusion h

theorem liftToSubscheme_comp_subschemeι {X T : Scheme.{u}} (I : X.IdealSheafData) (f : T ⟶ X) (h : I ≤ f.ker) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts.liftToSubscheme I f h ≫ I.subschemeι = f := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts.liftToSubscheme, Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
  exact f.toImage_imageι

theorem le_ker_comp_subschemeι {X T : Scheme.{u}} (I : X.IdealSheafData) (s : T ⟶ I.subscheme) :
    I ≤ (s ≫ I.subschemeι).ker := by
  have key := Scheme.Hom.le_ker_comp s I.subschemeι
  rwa [Scheme.IdealSheafData.ker_subschemeι] at key

theorem exists_mem_range_sigmaι_base {m : ℕ} (W : Fin m → Scheme.{u}) (x : ↥(∐ W)) :
    ∃ i, x ∈ Set.range ⇑(Sigma.ι W i).base :=
  ⟨_, (sigmaOpenCover W).covers x⟩

end SubschemeLifts

open Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts in
theorem blowupSigmaOfComponents_of_effectiveCartierPullbackSplits (hD : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.EffectiveCartierPullbackSplits.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupSigmaOfComponents.{u} := by
  intro X _ m q a W π hq ha hπ
  have hιP : ∀ i, Sigma.ι W i ≫ (Sigma.desc fun i => π i ≫ (q i).subschemeι) = π i ≫ (q i).subschemeι :=
    fun i => Sigma.ι_desc _ _
  constructor
  · refine Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.of_isOpenImmersion_cover _ W (fun i => Sigma.ι W i)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts.exists_mem_range_sigmaι_base W) (fun i => ?_)
    rw [← Scheme.IdealSheafData.comap_comp, hιP, Scheme.IdealSheafData.comap_comp]
    exact (hπ i).1
  · intro T g hg
    obtain ⟨V, hVc, hVd, hVq, hVmax⟩ := hD X m q a T g hq ha hg
    let l : ∀ i, (V i).toScheme ⟶ (q i).subscheme := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts.liftToSubscheme (q i) ((V i).ι ≫ g) (hVq i)
    have hl : ∀ i, l i ≫ (q i).subschemeι = (V i).ι ≫ g := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts.liftToSubscheme_comp_subschemeι _ _ _
    have hEC : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((a.comap (q i).subschemeι).comap (l i)) := by
      intro i
      rw [← Scheme.IdealSheafData.comap_comp, hl i, Scheme.IdealSheafData.comap_comp]
      exact hg.comap_of_isOpenImmersion _
    let h : ∀ i, (V i).toScheme ⟶ W i := fun i => (hπ i).lift (l i) (hEC i)
    have hh : ∀ i, h i ≫ π i = l i := fun i => (hπ i).lift_comp _ _
    have hV : IsOpenCover V := by
      refine eq_top_iff.2 fun t _ => ?_
      obtain ⟨i, hi⟩ := hVc t
      exact Opens.mem_iSup.2 ⟨i, hi⟩
    let 𝒰 := T.openCoverOfIsOpenCover V hV
    have compat : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (h i ≫ Sigma.ι W i)
        = pullback.snd (𝒰.f i) (𝒰.f j) ≫ (h j ≫ Sigma.ι W j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have : pullback.fst (𝒰.f i) (𝒰.f i) = pullback.snd (𝒰.f i) (𝒰.f i) :=
          (cancel_mono (𝒰.f i)).1 pullback.condition
        rw [this]
      · have : IsEmpty ↥(pullback (𝒰.f i) (𝒰.f j)) := ⟨fun z => by
          have h1 : ((pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i).base z) ∈ V i :=
            ((pullback.fst (𝒰.f i) (𝒰.f j)).base z).2
          have h2 : ((pullback.snd (𝒰.f i) (𝒰.f j) ≫ 𝒰.f j).base z) ∈ V j :=
            ((pullback.snd (𝒰.f i) (𝒰.f j)).base z).2
          rw [pullback.condition] at h1
          have h3 : ((pullback.snd (𝒰.f i) (𝒰.f j) ≫ 𝒰.f j).base z) ∈ V i ⊓ V j := ⟨h1, h2⟩
          rw [disjoint_iff.1 (hVd i j hij)] at h3
          exact h3⟩
        exact isInitialOfIsEmpty.hom_ext _ _
    let φ := 𝒰.glueMorphisms (fun i => h i ≫ Sigma.ι W i) compat
    have hφ : ∀ i, (V i).ι ≫ φ = h i ≫ Sigma.ι W i := fun i => 𝒰.ι_glueMorphisms _ compat i
    refine ⟨φ, ?_, ?_⟩
    · refine 𝒰.hom_ext _ _ fun (i : Fin m) => ?_
      show (V i).ι ≫ φ ≫ _ = (V i).ι ≫ g
      rw [← Category.assoc, hφ, Category.assoc, hιP, ← Category.assoc, hh, hl]
    · intro y hy
      have hy' : y ≫ (Sigma.desc fun i => π i ≫ (q i).subschemeι) = g := hy
      have hmax : ∀ j (t : T), y.base t ∈ Set.range ⇑(Sigma.ι W j).base → t ∈ V j := by
        intro j t ht
        let O : T.Opens := y ⁻¹ᵁ (Sigma.ι W j).opensRange
        have hr : Set.range ⇑(O.ι ≫ y).base ⊆ Set.range ⇑(Sigma.ι W j).base := by
          rintro _ ⟨o, rfl⟩
          exact o.2
        let z := IsOpenImmersion.lift (Sigma.ι W j) (O.ι ≫ y) hr
        have hz : z ≫ Sigma.ι W j = O.ι ≫ y := IsOpenImmersion.lift_fac _ _ _
        have hOg : O.ι ≫ g = (z ≫ π j) ≫ (q j).subschemeι := by
          rw [Category.assoc, ← hιP, ← Category.assoc, hz, Category.assoc, hy']
        have hle : q j ≤ (O.ι ≫ g).ker := by
          rw [hOg]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts.le_ker_comp_subschemeι _ _
        exact hVmax j O hle (show t ∈ O from ht)
      refine 𝒰.hom_ext _ _ fun (i : Fin m) => ?_
      show (V i).ι ≫ y = (V i).ι ≫ φ
      have hrange : Set.range ⇑((V i).ι ≫ y).base ⊆ Set.range ⇑(Sigma.ι W i).base := by
        rintro _ ⟨t, rfl⟩
        obtain ⟨j, hj⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts.exists_mem_range_sigmaι_base W (y.base t.1)
        have htj := hmax j t.1 hj
        by_cases hij : j = i
        · subst hij; exact hj
        · exfalso
          have h3 : t.1 ∈ V i ⊓ V j := ⟨t.2, htj⟩
          rw [disjoint_iff.1 (hVd i j (Ne.symm hij))] at h3
          exact h3
      let yi := IsOpenImmersion.lift (Sigma.ι W i) ((V i).ι ≫ y) hrange
      have hyi : yi ≫ Sigma.ι W i = (V i).ι ≫ y := IsOpenImmersion.lift_fac _ _ _
      have h1 : yi ≫ π i = l i := by
        rw [← cancel_mono (q i).subschemeι, Category.assoc, ← hιP, ← Category.assoc, hyi,
          Category.assoc, hy', hl]
      have h2 : yi = h i := (hπ i).hom_ext (hEC i) h1 (hh i)
      rw [hφ, ← hyi, h2]

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
