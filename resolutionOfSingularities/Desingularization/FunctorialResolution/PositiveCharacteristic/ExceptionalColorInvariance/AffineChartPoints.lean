import Desingularization.FunctorialResolution.CanonicalBlowupTower.ChartAgreement
import Desingularization.FunctorialResolution.CanonicalBlowupTower.ChartStalks
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.AffineChartPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.asIdeal_eq_comap_maximalIdeal {R : CommRingCat.{u}} {C : Scheme.{u}} (h : C ⟶ Spec R) (c : C) :
    (h c).asIdeal = (IsLocalRing.maximalIdeal (C.presheaf.stalk c)).comap
      ((Scheme.ΓSpecIso R).inv ≫ h.appTop ≫ C.presheaf.germ ⊤ c trivial).hom := by
  have e1 : h.appTop ≫ C.presheaf.germ ⊤ c trivial =
      (Spec R).presheaf.germ ⊤ (h c) trivial ≫ h.stalkMap c :=
    (Scheme.Hom.germ_stalkMap h ⊤ c trivial).symm
  rw [e1, CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.comap_comap, ← Ideal.comap_comap,
    IsLocalRing.maximalIdeal_comap]
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap]
  have : (h c).asIdeal.IsPrime := (show PrimeSpectrum R from h c).isPrime
  let _ : Algebra R ((Spec R).presheaf.stalk (h c)) := StructureSheaf.stalkAlgebra R (h c)
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk (h c)) (h c).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R (h c)
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff ((Spec R).presheaf.stalk (h c))
    (h c).asIdeal x).symm

variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.mem_chart_iff {Z Za U : Scheme.{u}} [IsAffine U] (πZ : Z ⟶ Spec (CommRingCat.of A))
    {C₁ C₂ : Subalgebra A (FractionRing A)} (e₁ : Spec (CommRingCat.of C₁) ⟶ Z)
    (e₂ : Spec (CommRingCat.of C₂) ⟶ Z) [IsOpenImmersion e₁] [IsOpenImmersion e₂]
    (he₁ : e₁ ≫ πZ = Spec.map (CommRingCat.ofHom (algebraMap A C₁)))
    (he₂ : e₂ ≫ πZ = Spec.map (CommRingCat.ofHom (algebraMap A C₂)))
    (N₁ N₂ : Set (FractionRing A)) (hN₁ : N₁ ⊆ C₁) (hN₂ : N₂ ⊆ C₂)
    (βa βb : U ⟶ Spec (CommRingCat.of A)) (fa fb : Za ⟶ Z) (u : Za ⟶ U)
    (ha : fa ≫ πZ = u ≫ βa) (hb : fb ≫ πZ = u ≫ βb)
    (hnzd : ∀ z : Za, ∀ t ∈ nonZeroDivisors Γ(U, ⊤),
      (u.appTop ≫ Za.presheaf.germ ⊤ z trivial).hom t ∈ nonZeroDivisors (Za.presheaf.stalk z))
    (hβa : ∀ a ∈ nonZeroDivisors A,
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom a ∈ nonZeroDivisors Γ(U, ⊤))
    (hβb : ∀ a ∈ nonZeroDivisors A,
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom a ∈ nonZeroDivisors Γ(U, ⊤))
    (φ₁ φ₂ : FractionRing A →+* FractionRing Γ(U, ⊤))
    (hφ₁ : ∀ a, φ₁ (algebraMap A _ a) =
      algebraMap Γ(U, ⊤) _ (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom a))
    (hφ₂ : ∀ a, φ₂ (algebraMap A _ a) =
      algebraMap Γ(U, ⊤) _ (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom a))
    (P : Ideal Γ(U, ⊤)) (hunit : ∀ s ∉ P, ∀ z : Za, IsUnit ((u.appTop ≫ Za.presheaf.germ ⊤ z trivial).hom s))
    (hagree : _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P
      ((Submodule.span (Algebra.adjoin Γ(U, ⊤) ((φ₁ '' (C₁ : Set (FractionRing A))) ∪
        φ₂ '' (C₂ : Set (FractionRing A)))) (φ₁ '' N₁)).restrictScalars Γ(U, ⊤))
      ((Submodule.span (Algebra.adjoin Γ(U, ⊤) ((φ₁ '' (C₁ : Set (FractionRing A))) ∪
        φ₂ '' (C₂ : Set (FractionRing A)))) (φ₂ '' N₂)).restrictScalars Γ(U, ⊤)))
    (z : Za) (q₁ : Spec (CommRingCat.of C₁)) (q₂ : Spec (CommRingCat.of C₂)) (hq₁ : e₁ q₁ = fa z)
    (hq₂ : e₂ q₂ = fb z) :
    (Ideal.span (((↑) : C₁ → FractionRing A) ⁻¹' N₁) ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum q₁).asIdeal ↔
      Ideal.span (((↑) : C₂ → FractionRing A) ⁻¹' N₂) ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum q₂).asIdeal) := by
  classical
  obtain ⟨p₁, hp₁, hp₁'⟩ := Scheme.Pullback.exists_preimage_pullback (f := e₁) (g := fa) q₁ z hq₁
  obtain ⟨p₂, hp₂, hp₂'⟩ := Scheme.Pullback.exists_preimage_pullback (f := e₂) (g := fb) q₂ z hq₂
  set s₁ := pullback.snd e₁ fa
  set f₁ := pullback.fst e₁ fa
  set s₂ := pullback.snd e₂ fb
  set f₂ := pullback.fst e₂ fb
  obtain ⟨c, hc₁, hc₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := s₁) (g := s₂) p₁ p₂
    (by rw [hp₁', hp₂'])
  set F := pullback.fst s₁ s₂
  set S := pullback.snd s₁ s₂
  let CC := pullback s₁ s₂
  let ιC : CC ⟶ Za := F ≫ s₁
  have hιC : IsOpenImmersion ιC := by dsimp only [ιC]; infer_instance
  have hm₁ : ιC ≫ fa = (F ≫ f₁) ≫ e₁ := by
    simp only [ιC, Category.assoc, pullback.condition (f := e₁) (g := fa), s₁, f₁]
  have hm₂ : ιC ≫ fb = (S ≫ f₂) ≫ e₂ := by
    simp only [ιC, Category.assoc]
    rw [← Category.assoc F s₁, pullback.condition (f := s₁) (g := s₂), Category.assoc,
      pullback.condition (f := e₂) (g := fb)]
  set g : Γ(U, ⊤) →+* CC.presheaf.stalk c :=
    ((ιC ≫ u).appTop ≫ CC.presheaf.germ ⊤ c trivial).hom with hg_def
  set β₁ : A →+* Γ(U, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom
  set β₂ : A →+* Γ(U, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom
  have hg : Γ(U, ⊤)⁰ ≤ (CC.presheaf.stalk c)⁰.comap g := by
    intro t ht
    rw [Submonoid.mem_comap, hg_def, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.germ_comp_stalkMap]
    exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.mem_nonZeroDivisors_of_isIso _ (hnzd _ t ht)
  have hgu : ∀ s ∉ P, IsUnit (g s) := by
    intro s hs
    rw [hg_def, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.germ_comp_stalkMap]
    exact (hunit s hs _).map _
  let ψ₁ : C₁ →+* CC.presheaf.stalk c :=
    ((Scheme.ΓSpecIso (CommRingCat.of C₁)).inv ≫ (F ≫ f₁).appTop ≫ CC.presheaf.germ ⊤ c trivial).hom
  let ψ₂ : C₂ →+* CC.presheaf.stalk c :=
    ((Scheme.ΓSpecIso (CommRingCat.of C₂)).inv ≫ (S ≫ f₂).appTop ≫ CC.presheaf.germ ⊤ c trivial).hom
  have hψ₁ : ∀ a, ψ₁ (algebraMap A C₁ a) = g (β₁ a) := by
    have H : CommRingCat.ofHom (algebraMap A C₁) ≫ (Scheme.ΓSpecIso (CommRingCat.of C₁)).inv ≫
        (F ≫ f₁).appTop ≫ CC.presheaf.germ ⊤ c trivial =
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop) ≫
          ((ιC ≫ u).appTop ≫ CC.presheaf.germ ⊤ c trivial) := by
      have key : (Spec.map (CommRingCat.ofHom (algebraMap A C₁))).appTop ≫ (F ≫ f₁).appTop =
          βa.appTop ≫ (ιC ≫ u).appTop := by
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← he₁]
        congr 1
        rw [← Category.assoc, ← hm₁, Category.assoc, ha, ← Category.assoc]
      rw [Scheme.ΓSpecIso_inv_naturality_assoc, reassoc_of% key]
      simp only [Category.assoc]
    intro a
    exact congrArg (fun φ => φ.hom a) H
  have hψ₂ : ∀ a, ψ₂ (algebraMap A C₂ a) = g (β₂ a) := by
    have H : CommRingCat.ofHom (algebraMap A C₂) ≫ (Scheme.ΓSpecIso (CommRingCat.of C₂)).inv ≫
        (S ≫ f₂).appTop ≫ CC.presheaf.germ ⊤ c trivial =
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop) ≫
          ((ιC ≫ u).appTop ≫ CC.presheaf.germ ⊤ c trivial) := by
      have key : (Spec.map (CommRingCat.ofHom (algebraMap A C₂))).appTop ≫ (S ≫ f₂).appTop =
          βb.appTop ≫ (ιC ≫ u).appTop := by
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← he₂]
        congr 1
        rw [← Category.assoc, ← hm₂, Category.assoc, hb, ← Category.assoc]
      rw [Scheme.ΓSpecIso_inv_naturality_assoc, reassoc_of% key]
      simp only [Category.assoc]
    intro a
    exact congrArg (fun φ => φ.hom a) H
  obtain ⟨s, hsP, h12, h21⟩ := hagree
  have L₁ : Ideal.span (ψ₁ '' (((↑) : C₁ → FractionRing A) ⁻¹' N₁)) ≤
      Ideal.span (ψ₂ '' (((↑) : C₂ → FractionRing A) ⁻¹' N₂)) :=
    _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.span_le_of_agree β₁ β₂ φ₁ φ₂ hφ₁ hφ₂ C₁ C₂ N₁ N₂ hN₂ g hg
      (fun a ha' => hg (hβa a ha')) (fun a ha' => hg (hβb a ha')) ψ₁ ψ₂ hψ₁ hψ₂ s (hgu s hsP)
      (fun z hz => h12 z hz)
  have L₂ : Ideal.span (ψ₂ '' (((↑) : C₂ → FractionRing A) ⁻¹' N₂)) ≤
      Ideal.span (ψ₁ '' (((↑) : C₁ → FractionRing A) ⁻¹' N₁)) := by
    refine _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.span_le_of_agree β₂ β₁ φ₂ φ₁ hφ₂ hφ₁ C₂ C₁ N₂ N₁ hN₁ g hg
      (fun a ha' => hg (hβb a ha')) (fun a ha' => hg (hβa a ha')) ψ₂ ψ₁ hψ₂ hψ₁ s (hgu s hsP) ?_
    rw [Set.union_comm]
    exact fun z hz => h21 z hz
  have hQ₁ : (F ≫ f₁) c = q₁ := by rw [Scheme.Hom.comp_apply, hc₁, hp₁]
  have hQ₂ : (S ≫ f₂) c = q₂ := by rw [Scheme.Hom.comp_apply, hc₂, hp₂]
  have E₁ : (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum q₁).asIdeal =
      (IsLocalRing.maximalIdeal (CC.presheaf.stalk c)).comap ψ₁ := by
    rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.asIdeal_eq_comap_maximalIdeal (F ≫ f₁) c, hQ₁]; rfl
  have E₂ : (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum q₂).asIdeal =
      (IsLocalRing.maximalIdeal (CC.presheaf.stalk c)).comap ψ₂ := by
    rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.asIdeal_eq_comap_maximalIdeal (S ≫ f₂) c, hQ₂]; rfl
  rw [E₁, E₂, ← Ideal.map_le_iff_le_comap, ← Ideal.map_le_iff_le_comap, Ideal.map_span,
    Ideal.map_span]
  exact ⟨fun h => L₂.trans h, fun h => L₁.trans h⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.AffineChartPoints
