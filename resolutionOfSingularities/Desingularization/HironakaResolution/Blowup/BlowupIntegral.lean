import Mathlib
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProperties

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Desingularization.Blowup

private theorem isReduced_of_iso {A B : CommRingCat.{u}} (i : A ≅ B)
    [_root_.IsReduced ↑B] : _root_.IsReduced ↑A :=
  isReduced_of_injective (CommRingCat.Hom.hom i.hom) fun a b hab => by
    simpa using congrArg (fun t => (CommRingCat.Hom.hom i.inv) t) hab

private theorem isNilpotent_of_basicOpen_eq_bot {X : Scheme.{u}} {V : X.Opens}
    (hV : AlgebraicGeometry.IsAffineOpen V) (s : ↑Γ(X, V))
    (h : X.basicOpen s = ⊥) : IsNilpotent s := by
  rw [← PrimeSpectrum.basicOpen_eq_bot_iff, ← hV.fromSpec_preimage_basicOpen s, h]
  refine TopologicalSpace.Opens.ext ?_
  apply Set.eq_of_subset_of_subset
  · rintro y hy
    exact hy.elim
  · rintro y hy
    exact hy.elim

private theorem preimage_compl_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) :
    (π ⁻¹ᵁ Z.support.compl) = (Z.comap π).support.compl := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

private theorem isReduced_sections_of_le_preimage {X X₁ : Scheme.{u}} [AlgebraicGeometry.IsReduced X]
    (π : X₁ ⟶ X) (U : X.Opens) [CategoryTheory.IsIso (π ∣_ U)] (W : X₁.Opens)
    (hW : W ≤ π ⁻¹ᵁ U) : _root_.IsReduced ↑Γ(X₁, W) := by
  have h1 : _root_.IsReduced ↑Γ(X, (X₁.homOfLE hW ≫ (π ∣_ U) ≫ U.ι) ''ᵁ ⊤) :=
    AlgebraicGeometry.IsReduced.component_reduced _
  have h2 : _root_.IsReduced ↑Γ(W.toScheme, ⊤) :=
    isReduced_of_iso ((X₁.homOfLE hW ≫ (π ∣_ U) ≫ U.ι).appIso ⊤).symm
  exact isReduced_of_iso W.topIso.symm

theorem isIntegral_and_exists_dense_isIso_restrict :
    ∀ (X X₁ : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]
      [AlgebraicGeometry.IsLocallyNoetherian X] (π : X₁ ⟶ X) (Z : X.IdealSheafData),
      IsBlowupAlongIdealSheaf π Z → (Z.support : Set ↥X) ≠ Set.univ →
      AlgebraicGeometry.IsIntegral X₁ ∧
        ∃ U : X.Opens, Dense (U : Set ↥X) ∧ Dense ((π ⁻¹ᵁ U : X₁.Opens) : Set ↥X₁) ∧
          CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π U) := by
  intro X X₁ _ _ π Z hblow hZ
  have hiso : CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
    blowupIsIsoOffCenter X X₁ π Z hblow
  set U : X.Opens := Z.support.compl with hUdef
  have hpre : (π ⁻¹ᵁ U) = (Z.comap π).support.compl := by
    rw [hUdef]
    exact preimage_compl_support π Z
  have hbasic : ∀ (V : ↑X₁.affineOpens) (f : ↑Γ(X₁, (V : X₁.Opens))),
      (Z.comap π).ideal V = Ideal.span {f} → X₁.basicOpen f ≤ π ⁻¹ᵁ U := by
    intro V f hid y hy
    rw [hpre]
    show y ∉ (Z.comap π).support
    intro hmem
    have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := Z.comap π) (U := V)
      (X₁.basicOpen_le f hy)).mp hmem
    rw [hid, Scheme.mem_zeroLocus_iff] at h1
    exact h1 f (Ideal.mem_span_singleton_self f) hy
  have hGamma : ∀ (V : ↑X₁.affineOpens) (f : ↑Γ(X₁, (V : X₁.Opens))),
      f ∈ nonZeroDivisors ↑Γ(X₁, (V : X₁.Opens)) →
      (Z.comap π).ideal V = Ideal.span {f} →
      _root_.IsReduced ↑Γ(X₁, (V : X₁.Opens)) := by
    intro V f hf hid
    have : _root_.IsReduced ↑Γ(X₁, X₁.basicOpen f) :=
      isReduced_sections_of_le_preimage π U (X₁.basicOpen f) (hbasic V f hid)
    have := V.2.isLocalization_basicOpen f
    exact isReduced_of_injective (algebraMap ↑Γ(X₁, (V : X₁.Opens)) ↑Γ(X₁, X₁.basicOpen f))
      (IsLocalization.injective _ (Submonoid.powers_le.mpr hf))
  have hstalk : ∀ x : ↥X₁, _root_.IsReduced ↑(X₁.presheaf.stalk x) := by
    intro x
    obtain ⟨V, f, hxV, hf, hid⟩ := hblow.1 x
    have := hGamma V f hf hid
    have key : ∀ y : ↥(V : X₁.Opens), _root_.IsReduced ↑(X₁.presheaf.stalk (y : ↥X₁)) := by
      intro y
      have hl := V.2.isLocalization_stalk y
      exact @isReduced_localizationPreserves _ _ _ _ _ _ hl (hGamma V f hf hid)
    exact key ⟨x, hxV⟩
  have hX₁red : AlgebraicGeometry.IsReduced X₁ := isReduced_of_isReduced_stalk X₁
  have hUne : ((U : X.Opens) : Set ↥X).Nonempty := by
    by_contra hemp
    apply hZ
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h2 : ((Z.support : Set ↥X))ᶜ = ∅ := hemp
    exact Set.compl_empty_iff.mp h2
  have hUpre : IsPreirreducible ((U : X.Opens) : Set ↥X) :=
    (PreirreducibleSpace.isPreirreducible_univ (X := ↥X)).open_subset U.isOpen (Set.subset_univ _)
  have hdenseU : Dense ((U : X.Opens) : Set ↥X) := by
    rw [dense_iff_inter_open]
    intro V hV hVne
    have h := (PreirreducibleSpace.isPreirreducible_univ (X := ↥X)) V
      ((U : X.Opens) : Set ↥X) hV U.isOpen (by simpa using hVne) (by simpa using hUne)
    simpa using h
  have hdensePre : Dense (((π ⁻¹ᵁ U : X₁.Opens)) : Set ↥X₁) := by
    rw [dense_iff_inter_open]
    rintro W hW ⟨x, hxW⟩
    obtain ⟨V, f, hxV, hf, hid⟩ := hblow.1 x
    obtain ⟨g, hgle, hxg⟩ :=
      V.2.exists_basicOpen_le (⟨x, hxW⟩ : ↥(⟨W, hW⟩ : X₁.Opens)) hxV
    have hgf : X₁.basicOpen (g * f) = X₁.basicOpen g ⊓ X₁.basicOpen f := X₁.basicOpen_mul g f
    have hne : ((X₁.basicOpen (g * f) : X₁.Opens) : Set ↥X₁).Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      have hbot : X₁.basicOpen (g * f) = ⊥ :=
        TopologicalSpace.Opens.ext (by rw [hcon, TopologicalSpace.Opens.coe_bot])
      obtain ⟨n, hn⟩ := isNilpotent_of_basicOpen_eq_bot V.2 (g * f) hbot
      have hn1 : (g * f) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
      have hgn : g ^ (n + 1) = 0 := by
        have h3 : g ^ (n + 1) * f ^ (n + 1) = 0 := by rw [← mul_pow]; exact hn1
        exact (mem_nonZeroDivisors_iff.mp (pow_mem hf (n + 1))).2 _ h3
      have hpos : 0 < n + 1 := Nat.succ_pos n
      have h4 : X₁.basicOpen g = ⊥ := by
        rw [← X₁.basicOpen_pow g hpos, hgn, Scheme.basicOpen_zero]
      simp [h4] at hxg
    obtain ⟨y, hy⟩ := hne
    rw [hgf] at hy
    exact ⟨y, hgle hy.1, hbasic V f hid hy.2⟩
  have hUps : PreirreducibleSpace ((U : X.Opens) : Set ↥X) :=
    Subtype.preirreducibleSpace hUpre
  have hUps' : PreirreducibleSpace ↥(U.toScheme) := hUps
  set e := Scheme.homeoOfIso (asIso (π ∣_ U)) with hedef
  have hpre2 : IsPreirreducible (Set.univ : Set ↥((π ⁻¹ᵁ U).toScheme)) := by
    have h := (PreirreducibleSpace.isPreirreducible_univ (X := ↥(U.toScheme))).image
      (⇑e.symm) e.symm.continuous.continuousOn
    have himg : (⇑e.symm) '' (Set.univ : Set ↥(U.toScheme))
        = (Set.univ : Set ↥((π ⁻¹ᵁ U).toScheme)) := by
      ext y
      exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨e y, Set.mem_univ _, e.symm_apply_apply y⟩⟩
    rw [himg] at h
    exact h
  have huniv : (((π ⁻¹ᵁ U : X₁.Opens)) : Set ↥X₁)
      = Subtype.val '' (Set.univ : Set ↥((π ⁻¹ᵁ U).toScheme)) := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩
    · rintro ⟨z, -, rfl⟩
      exact z.2
  have hpre3 : IsPreirreducible (((π ⁻¹ᵁ U : X₁.Opens)) : Set ↥X₁) := by
    rw [huniv]
    exact hpre2.image Subtype.val (Continuous.continuousOn continuous_subtype_val)
  have hirr : IsPreirreducible (Set.univ : Set ↥X₁) := by
    have h := hpre3.closure
    rwa [hdensePre.closure_eq] at h
  obtain ⟨x0, hx0⟩ := hUne
  have : Nonempty ↥X₁ := ⟨(π ⁻¹ᵁ U).ι.base (e.symm ⟨x0, hx0⟩)⟩
  have : IrreducibleSpace ↥X₁ := by
    rw [irreducibleSpace_def]
    refine ⟨?_, ?_⟩
    · rw [Set.top_eq_univ]
      exact Set.univ_nonempty
    · rw [Set.top_eq_univ]
      exact hirr
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced X₁, U, hdenseU, hdensePre, hiso⟩

end Desingularization.Blowup
