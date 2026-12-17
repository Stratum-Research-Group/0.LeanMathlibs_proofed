import Mathlib
import Foliation.EquivariantResolution.MaxContactLemmaStatements
import Foliation.EquivariantResolution.TrivSqZeroExtDerivation
import Foliation.Compat.Blowups.IdealSheafData
import ResolutionCharZero.Blowup

universe u

open AlgebraicGeometry CategoryTheory Opposite TrivSqZeroExt

namespace Foliation.EquivariantResolution

section

open EquivariantResolution

theorem commRingCatIso_mem_nonZeroDivisors {A B : CommRingCat.{u}} (f : A ≅ B) {c : A}
    (hc : c ∈ nonZeroDivisors A) : f.hom.hom c ∈ nonZeroDivisors B := by
  have key : ∀ x : B, f.hom.hom c * x = 0 → x = 0 := by
    intro x hx
    have h1 : c * f.inv.hom x = 0 := by
      have := congrArg f.inv.hom hx
      rwa [map_mul, CommRingCat.inv_hom_apply, map_zero] at this
    have h2 := (mem_nonZeroDivisors_iff.mp hc).1 _ h1
    have := congrArg f.hom.hom h2
    rwa [CommRingCat.hom_inv_apply, map_zero] at this
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

theorem top_le_preimage_specMap_comp_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {C : CommRingCat.{u}} (χ : Γ(X, U) ⟶ C) :
    (⊤ : (Spec C).Opens) ≤ (Spec.map χ ≫ hU.fromSpec) ⁻¹ᵁ U := by
  rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]

theorem appLE_specMap_comp_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {C : CommRingCat.{u}} (χ : Γ(X, U) ⟶ C) (e : (⊤ : (Spec C).Opens) ≤ (Spec.map χ ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (Spec.map χ ≫ hU.fromSpec).appLE U ⊤ e = χ ≫ (Scheme.ΓSpecIso C).inv := by
  have e1 : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by rw [hU.fromSpec_preimage_self]
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map χ) hU.fromSpec U ⊤ ⊤ e1
    (le_of_eq (Scheme.Hom.preimage_top _).symm), Scheme.Hom.appLE_top_top]
  have h1 : hU.fromSpec.appLE U ⊤ e1 = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    have : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE e1).op = 𝟙 (op (⊤ : (Spec Γ(X, U)).Opens)) :=
      Subsingleton.elim _ _
    rw [this, CategoryTheory.Functor.map_id, Category.comp_id]
  have h2 : (Spec.map χ).appTop = (Scheme.ΓSpecIso _).hom ≫ χ ≫ (Scheme.ΓSpecIso C).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, Scheme.ΓSpecIso_naturality]
  rw [h1, h2, Iso.inv_hom_id_assoc]

theorem isEffectiveCartier_comap_specMap_comp_fromSpec {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {C : CommRingCat.{u}} (χ : Γ(X, U) ⟶ C) (c : C)
    (hc : c ∈ nonZeroDivisors C) (h : (I.ideal ⟨U, hU⟩).map χ.hom = Ideal.span {c}) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap (Spec.map χ ≫ hU.fromSpec)) := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩, (Scheme.ΓSpecIso C).inv.hom c, trivial,
    commRingCatIso_mem_nonZeroDivisors (Scheme.ΓSpecIso C).symm hc, ?_⟩
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I _ ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩
      (top_le_preimage_specMap_comp_fromSpec hU χ)]
  have key : ∀ e', Ideal.map (Scheme.Hom.appLE (Spec.map χ ≫ hU.fromSpec) U ⊤ e').hom (I.ideal ⟨U, hU⟩) =
      Ideal.span {(Scheme.ΓSpecIso C).inv.hom c} := by
    intro e'
    rw [appLE_specMap_comp_fromSpec, CommRingCat.hom_comp, ← Ideal.map_map, h, Ideal.map_span,
      Set.image_singleton]
  exact key _

end

section

open EquivariantResolution

abbrev dualNumberCommRingCat (A : CommRingCat.{u}) : CommRingCat.{u} := CommRingCat.of (TrivSqZeroExt A A)

section

variable {X X' : Scheme.{u}} (π : X' ⟶ X) {U : X.Opens} {V : X'.Opens} (h : V ≤ π ⁻¹ᵁ U)

noncomputable def dualNumberHomAppLE (δ : Γ(X, U) → Γ(X', V)) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = (π.appLE U V h).hom a * δ b + (π.appLE U V h).hom b * δ a) :
    Γ(X, U) ⟶ dualNumberCommRingCat Γ(X', V) :=
  CommRingCat.ofHom (toTrivSqZeroExtOfDer (π.appLE U V h).hom δ hadd hmul)

theorem isEffectiveCartier_comap_specMap_dualNumberHomAppLE (hU : IsAffineOpen U) (hV : IsAffineOpen V) (I : X.IdealSheafData)
    (hI1 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap π)) (δ : Γ(X, U) → Γ(X', V)) (hadd) (hmul)
    (hδI : ∀ a ∈ I.ideal ⟨U, hU⟩, δ a ∈ (I.comap π).ideal ⟨V, hV⟩) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap (Spec.map (dualNumberHomAppLE π h δ hadd hmul) ≫ hU.fromSpec)) := by
  let P : X'.affineOpens → Prop := fun W =>
    ∃ e : Γ(X', W.1), e ∈ nonZeroDivisors Γ(X', W.1) ∧ (I.comap π).ideal W = Ideal.span {e}
  let ι := {s : Γ(X', V) // P (X'.affineBasicOpen (U := ⟨V, hV⟩) s)}
  let B : ι → CommRingCat.{u} := fun s => Γ(X', X'.basicOpen s.1)
  let ρ : ∀ s : ι, Γ(X', V) →+* B s := fun s => algebraMap Γ(X', V) Γ(X', X'.basicOpen s.1)
  let f : ∀ s : ι, Spec (dualNumberCommRingCat (B s)) ⟶ Spec (dualNumberCommRingCat Γ(X', V)) :=
    fun s => Spec.map (CommRingCat.ofHom (trivSqZeroExtMap (ρ s)))
  haveI : ∀ s : ι, IsOpenImmersion (f s) := by
    intro s
    haveI := hV.isLocalization_basicOpen s.1
    letI := (trivSqZeroExtMap (ρ s)).toAlgebra
    haveI := isLocalization_trivSqZeroExtMap (B := B s) s.1
    exact IsOpenImmersion.of_isLocalization (S := TrivSqZeroExt (B s) (B s)) (inl s.1)
  refine Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.of_isOpenImmersion_cover _ (fun s => Spec (dualNumberCommRingCat (B s))) f ?_ ?_
  · intro t
    let y : Spec Γ(X', V) := Spec.map (CommRingCat.ofHom (inlHom Γ(X', V) Γ(X', V))) t
    let x := hV.fromSpec y
    have hxV : x ∈ V := by
      have : x ∈ Set.range hV.fromSpec := ⟨y, rfl⟩
      rwa [hV.range_fromSpec] at this
    obtain ⟨W, e, hxW, he, hWe⟩ := hI1 x
    obtain ⟨f0, g0, hfg, hx⟩ := exists_basicOpen_le_affine_inter W.2 hV x ⟨hxW, hxV⟩
    have hP : P (X'.affineBasicOpen (U := ⟨V, hV⟩) g0) := by
      have hPf : P (X'.affineBasicOpen (U := W) f0) := by
        refine ⟨(X'.presheaf.map (homOfLE (X'.basicOpen_le f0)).op).hom e, ?_, ?_⟩
        · haveI := W.2.isLocalization_basicOpen f0
          exact algebraMap_mem_nonZeroDivisors_of_isLocalization (B := Γ(X', X'.basicOpen f0))
            (Submonoid.powers f0) he
        · rw [← (I.comap π).map_ideal_basicOpen W f0, hWe, Ideal.map_span, Set.image_singleton]
          rfl
      have heq : X'.affineBasicOpen (U := W) f0 = X'.affineBasicOpen (U := ⟨V, hV⟩) g0 :=
        Subtype.ext hfg
      exact heq ▸ hPf
    refine ⟨⟨g0, hP⟩, ?_⟩
    have hy : y ∈ hV.fromSpec ⁻¹ᵁ X'.basicOpen g0 := by
      show x ∈ X'.basicOpen g0
      rw [← hfg]; exact hx
    rw [hV.fromSpec_preimage_basicOpen] at hy
    haveI := hV.isLocalization_basicOpen g0
    letI := (trivSqZeroExtMap (ρ ⟨g0, hP⟩)).toAlgebra
    haveI := isLocalization_trivSqZeroExtMap (B := B ⟨g0, hP⟩) g0
    have hr := PrimeSpectrum.localization_away_comap_range (TrivSqZeroExt (B ⟨g0, hP⟩) (B ⟨g0, hP⟩))
      (inl g0 : TrivSqZeroExt Γ(X', V) Γ(X', V))
    have : t ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (TrivSqZeroExt Γ(X', V) Γ(X', V)) (TrivSqZeroExt (B ⟨g0, hP⟩) (B ⟨g0, hP⟩)))) := by
      rw [hr]
      exact hy
    exact this
  · intro s
    obtain ⟨e, he, hWe⟩ := s.2
    rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc]
    show Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap ((Spec.map (CommRingCat.ofHom (trivSqZeroExtMap (ρ s))) ≫
      Spec.map (dualNumberHomAppLE π h δ hadd hmul)) ≫ hU.fromSpec))
    rw [← Spec.map_comp]
    have hcomp : dualNumberHomAppLE π h δ hadd hmul ≫ CommRingCat.ofHom (trivSqZeroExtMap (ρ s)) =
        CommRingCat.ofHom (toTrivSqZeroExtOfDer ((ρ s).comp (π.appLE U V h).hom) (fun a => ρ s (δ a))
          (fun a b => by simp [hadd a b]) (fun a b => by simp [hmul a b])) := by
      rw [dualNumberHomAppLE, ← CommRingCat.ofHom_comp, trivSqZeroExtMap_comp_toTrivSqZeroExtOfDer]
    rw [hcomp]
    have heq : Ideal.map (ρ s) ((I.comap π).ideal ⟨V, hV⟩) = Ideal.span {e} :=
      ((I.comap π).map_ideal_basicOpen ⟨V, hV⟩ s.1).trans hWe
    refine isEffectiveCartier_comap_specMap_comp_fromSpec I hU _ (inl e) (trivSqZeroExt_inl_mem_nonZeroDivisors he) ?_
    refine map_toTrivSqZeroExtOfDer_eq_span_inl _ _ (fun a b => by simp [hadd a b]) (fun a b => by simp [hmul a b]) _ _ ?_ ?_
    · rw [← Ideal.map_map, ← Scheme.IdealSheafData.comap_ideal_eq_map_appLE I π ⟨U, hU⟩ ⟨V, hV⟩ h]
      exact heq
    · intro a ha
      exact heq ▸ Ideal.mem_map_of_mem (ρ s) (hδI a ha)

end

end

section

open EquivariantResolution

section

variable {X X' : Scheme.{u}} (π : X' ⟶ X) {U : X.Opens} {V : X'.Opens} (h : V ≤ π ⁻¹ᵁ U)

theorem specMap_comp_fromSpec_comp (hU : IsAffineOpen U) (hV : IsAffineOpen V) {C : CommRingCat.{u}}
    (Θ : Γ(X', V) ⟶ C) :
    (Spec.map Θ ≫ hV.fromSpec) ≫ π = Spec.map (π.appLE U V h ≫ Θ) ≫ hU.fromSpec := by
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec π hU hV h, ← Category.assoc,
    ← Spec.map_comp]

noncomputable def dualNumberHomOfDer (D : Γ(X', V) → Γ(X', V)) (hadd : ∀ a b, D (a + b) = D a + D b)
    (hmul : ∀ a b, D (a * b) = a * D b + b * D a) : Γ(X', V) ⟶ dualNumberCommRingCat Γ(X', V) :=
  CommRingCat.ofHom (toTrivSqZeroExtOfDer (RingHom.id _) D hadd (fun a b => by simpa using hmul a b))

theorem appLE_comp_dualNumberHomOfDer (δ : Γ(X, U) → Γ(X', V)) (hδadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hδmul : ∀ a b, δ (a * b) = (π.appLE U V h).hom a * δ b + (π.appLE U V h).hom b * δ a)
    (D : Γ(X', V) → Γ(X', V)) (hadd : ∀ a b, D (a + b) = D a + D b)
    (hmul : ∀ a b, D (a * b) = a * D b + b * D a)
    (hD : ∀ a, D ((π.appLE U V h).hom a) = δ a) :
    π.appLE U V h ≫ dualNumberHomOfDer D hadd hmul = dualNumberHomAppLE π h δ hδadd hδmul := by
  ext a
  · simp [dualNumberHomOfDer, dualNumberHomAppLE]
  · simp [dualNumberHomOfDer, dualNumberHomAppLE, hD]

theorem blowupDerLift_unique (hU : IsAffineOpen U) (hV : IsAffineOpen V) (I : X.IdealSheafData)
    (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (δ : Γ(X, U) → Γ(X', V)) (hδadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hδmul : ∀ a b, δ (a * b) = (π.appLE U V h).hom a * δ b + (π.appLE U V h).hom b * δ a)
    (hδI : ∀ a ∈ I.ideal ⟨U, hU⟩, δ a ∈ (I.comap π).ideal ⟨V, hV⟩)
    (D₁ D₂ : Γ(X', V) → Γ(X', V)) (h1a : ∀ a b, D₁ (a + b) = D₁ a + D₁ b)
    (h1m : ∀ a b, D₁ (a * b) = a * D₁ b + b * D₁ a) (h2a : ∀ a b, D₂ (a + b) = D₂ a + D₂ b)
    (h2m : ∀ a b, D₂ (a * b) = a * D₂ b + b * D₂ a)
    (h1 : ∀ a, D₁ ((π.appLE U V h).hom a) = δ a) (h2 : ∀ a, D₂ ((π.appLE U V h).hom a) = δ a) :
    D₁ = D₂ := by
  have hg := isEffectiveCartier_comap_specMap_dualNumberHomAppLE π h hU hV I hπ.1 δ hδadd hδmul hδI
  have e1 := specMap_comp_fromSpec_comp π h hU hV (dualNumberHomOfDer D₁ h1a h1m)
  have e2 := specMap_comp_fromSpec_comp π h hU hV (dualNumberHomOfDer D₂ h2a h2m)
  rw [appLE_comp_dualNumberHomOfDer π h δ hδadd hδmul D₁ h1a h1m h1] at e1
  rw [appLE_comp_dualNumberHomOfDer π h δ hδadd hδmul D₂ h2a h2m h2] at e2
  have hl := hπ.hom_ext hg e1 e2
  have hΘ : dualNumberHomOfDer D₁ h1a h1m = dualNumberHomOfDer D₂ h2a h2m :=
    Spec.map_injective ((cancel_mono hV.fromSpec).mp hl)
  funext a
  have := congrArg (fun Θ : Γ(X', V) ⟶ dualNumberCommRingCat Γ(X', V) => (Θ.hom a).snd) hΘ
  simpa [dualNumberHomOfDer] using this

theorem trivSqZeroExt_inl_fst_mem_iff {A : Type u} [CommRing A] (t : PrimeSpectrum (TrivSqZeroExt A A))
    (x : TrivSqZeroExt A A) : (inl x.fst : TrivSqZeroExt A A) ∈ t.asIdeal ↔ x ∈ t.asIdeal := by
  have hr : (inr x.snd : TrivSqZeroExt A A) ∈ t.asIdeal := by
    apply t.isPrime.mem_of_pow_mem 2
    rw [pow_two, inr_mul_inr]
    exact t.asIdeal.zero_mem
  have hx : x = inl x.fst + inr x.snd := (inl_fst_add_inr_snd_eq x).symm
  constructor
  · intro h; rw [hx]; exact t.asIdeal.add_mem h hr
  · intro h
    have : (inl x.fst : TrivSqZeroExt A A) = x - inr x.snd := by rw [hx]; simp
    rw [this]; exact t.asIdeal.sub_mem h hr

theorem blowupDerLift_exists (hU : IsAffineOpen U) (hV : IsAffineOpen V) (I : X.IdealSheafData)
    (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (δ : Γ(X, U) → Γ(X', V)) (hδadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hδmul : ∀ a b, δ (a * b) = (π.appLE U V h).hom a * δ b + (π.appLE U V h).hom b * δ a)
    (hδI : ∀ a ∈ I.ideal ⟨U, hU⟩, δ a ∈ (I.comap π).ideal ⟨V, hV⟩) :
    ∃ Θ : Γ(X', V) ⟶ dualNumberCommRingCat Γ(X', V), (∀ a, (Θ.hom a).fst = a) ∧
      ∀ a, (Θ.hom ((π.appLE U V h).hom a)).snd = δ a := by
  have hg := isEffectiveCartier_comap_specMap_dualNumberHomAppLE π h hU hV I hπ.1 δ hδadd hδmul hδI
  obtain ⟨l, hl, -⟩ := hπ.2 _ _ hg
  let fstR : TrivSqZeroExt Γ(X', V) Γ(X', V) →+* Γ(X', V) :=
    (TrivSqZeroExt.fstHom Γ(X', V) Γ(X', V) Γ(X', V)).toRingHom
  let i : Spec Γ(X', V) ⟶ Spec (dualNumberCommRingCat Γ(X', V)) := Spec.map (CommRingCat.ofHom fstR)
  have hphi : dualNumberHomAppLE π h δ hδadd hδmul ≫ CommRingCat.ofHom fstR = π.appLE U V h := by
    ext a; simp [dualNumberHomAppLE, fstR]
  have hig : i ≫ Spec.map (dualNumberHomAppLE π h δ hδadd hδmul) ≫ hU.fromSpec = hV.fromSpec ≫ π := by
    rw [← Category.assoc, ← Spec.map_comp, hphi, IsAffineOpen.SpecMap_appLE_fromSpec π hU hV h]
  have hc : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap (hV.fromSpec ≫ π)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hπ.1 _
  have hil : i ≫ l = hV.fromSpec :=
    hπ.hom_ext hc (by rw [Category.assoc, hl, hig]) rfl
  have hrange : Set.range l ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨t, rfl⟩
    let t' : Spec Γ(X', V) := PrimeSpectrum.comap (inlHom Γ(X', V) Γ(X', V)) t
    have hit : i t' = t := by
      apply PrimeSpectrum.ext
      ext x
      exact trivSqZeroExt_inl_fst_mem_iff t x
    refine ⟨t', ?_⟩
    rw [← hit, ← hil]
    rfl
  let l' := IsOpenImmersion.lift hV.fromSpec l hrange
  have hl' : l' ≫ hV.fromSpec = l := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Spec.preimage l', ?_, ?_⟩
  · have h1 : i ≫ l' = 𝟙 _ := by
      rw [← cancel_mono hV.fromSpec, Category.assoc, hl', hil, Category.id_comp]
    have h2 : Spec.preimage l' ≫ CommRingCat.ofHom fstR = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
      exact h1
    intro a
    have := congrArg (fun φ : Γ(X', V) ⟶ Γ(X', V) => φ.hom a) h2
    simpa [fstR] using this
  · have h3 : π.appLE U V h ≫ Spec.preimage l' = dualNumberHomAppLE π h δ hδadd hδmul := by
      apply Spec.map_injective
      rw [← cancel_mono hU.fromSpec, ← specMap_comp_fromSpec_comp π h hU hV, Spec.map_preimage, hl', hl]
    intro a
    have := congrArg (fun φ : Γ(X, U) ⟶ dualNumberCommRingCat Γ(X', V) => (φ.hom a).snd) h3
    simpa [dualNumberHomAppLE] using this

end

theorem appLE_sectionsAlgebraMap_comp (k : Type u) [CommRing k] {Z W : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of k)) (f : W ⟶ Z) (U : Z.Opens) (V : W.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (a : k) :
    (f.appLE U V e).hom (Hironaka.sectionsAlgebraMap k q U a) =
      Hironaka.sectionsAlgebraMap k (f ≫ q) V a := by
  have key : (f.appLE U V e).hom.comp (Hironaka.sectionsAlgebraMap k q U)
      = Hironaka.sectionsAlgebraMap k (f ≫ q) V := by
    rw [Hironaka.sectionsAlgebraMap_eq, Hironaka.sectionsAlgebraMap_eq, ← CommRingCat.hom_comp,
      Category.assoc, Scheme.Hom.appLE_comp_appLE]
  exact DFunLike.congr_fun key a

end

open EquivariantResolution in

theorem existsUniqueRelativeLiftAlongBlowup : ExistsUniqueRelativeLiftAlongBlowup.{u} := by
  intro k _ X X' p π I hπ U V h δ hadd hmul hk hI
  have hU : IsAffineOpen U.1 := U.2
  have hV : IsAffineOpen V.1 := V.2
  have hI' : ∀ a ∈ I.ideal ⟨U.1, hU⟩, δ a ∈ (I.comap π).ideal ⟨V.1, hV⟩ := hI
  obtain ⟨Θ, hΘ1, hΘ2⟩ := blowupDerLift_exists π h hU hV I hπ δ hadd hmul hI'
  let D : Γ(X', V.1) → Γ(X', V.1) := fun a => (Θ.hom a).snd
  have hDadd : ∀ a b, D (a + b) = D a + D b := by intro a b; simp [D]
  have hDmul : ∀ a b, D (a * b) = a * D b + b * D a := by
    intro a b
    simp only [D, map_mul, snd_mul, hΘ1, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have hDψ : ∀ a, D ((π.appLE U.1 V.1 h).hom a) = δ a := hΘ2
  refine ⟨D, ⟨?_, hDψ⟩, ?_⟩
  · letI := Hironaka.sectionsAlgebra k (π ≫ p) V.1
    have hD0 : ∀ c : k, D (algebraMap k Γ(X', V.1) c) = 0 := by
      intro c
      rw [Hironaka.algebraMap_sectionsAlgebra, ← appLE_sectionsAlgebraMap_comp k p π U.1 V.1 h, hDψ, hk]
    let L : Γ(X', V.1) →ₗ[k] Γ(X', V.1) :=
      { toFun := D, map_add' := hDadd,
        map_smul' := fun c a => by
          simp only [RingHom.id_apply, Algebra.smul_def, hDmul, hD0, mul_zero, add_zero] }
    exact ⟨Derivation.mk' L (fun a b => by simpa [L] using hDmul a b), rfl⟩
  · rintro D₂ ⟨⟨D₂', hD₂'⟩, hD₂ψ⟩
    letI := Hironaka.sectionsAlgebra k (π ≫ p) V.1
    subst hD₂'
    exact blowupDerLift_unique π h hU hV I hπ δ hadd hmul hI' _ _ (map_add D₂')
      (fun a b => by simpa using D₂'.leibniz a b) hDadd hDmul hD₂ψ hDψ

end Foliation.EquivariantResolution
