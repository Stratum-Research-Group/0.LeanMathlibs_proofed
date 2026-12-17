import Desingularization.FunctorialResolution.CanonicalBlowupTower.ChartAgreement
import Desingularization.FunctorialResolution.CanonicalBlowupTower.IdealSheafExtensionality
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

theorem mem_nonZeroDivisors_of_isIso {R S : CommRingCat.{u}} (f : R ⟶ S) [IsIso f] {x : R} (hx : x ∈ R⁰) : f.hom x ∈ S⁰ := by
  have hl : ∀ s : S, f.hom ((inv f).hom s) = s := fun s => by simp
  have hr : ∀ r : R, (inv f).hom (f.hom r) = r := fun r => by simp
  rw [mem_nonZeroDivisors_iff] at hx ⊢
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h0 : x * (inv f).hom y = 0 := by
      rw [← hr x, ← map_mul, hy, map_zero]
    rw [← hl y, hx.1 _ h0, map_zero]
  · have h0 : (inv f).hom y * x = 0 := by
      rw [← hr x, ← map_mul, hy, map_zero]
    rw [← hl y, hx.2 _ h0, map_zero]

theorem germ_comp_stalkMap {C Za U : Scheme.{u}} (ι : C ⟶ Za) (u : Za ⟶ U) (c : C) (t : Γ(U, ⊤)) :
    ((ι ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom t =
      (ι.stalkMap c).hom ((u.appTop ≫ Za.presheaf.germ ⊤ (ι c) trivial).hom t) := by
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact (Scheme.Hom.germ_stalkMap_apply ι ⊤ c trivial _).symm

theorem chart_agree {A : Type u} [CommRing A] {Z Za Zb U : Scheme.{u}} [IsAffine U]
    (πZ : Z ⟶ Spec (CommRingCat.of A)) {ι : Type*} (Xc : ι → Subalgebra A (FractionRing A))
    (e : ∀ k, Spec (CommRingCat.of (Xc k)) ⟶ Z) [∀ k, IsOpenImmersion (e k)]
    (hcov : ∀ z : Z, ∃ k q, e k q = z)
    (he : ∀ k, e k ≫ πZ = Spec.map (CommRingCat.ofHom (algebraMap A (Xc k))))
    (I : Z.IdealSheafData) (Ns : ι → Set (FractionRing A)) (hNs : ∀ k, Ns k ⊆ Xc k)
    (hI : ∀ k, I.comap (e k) = Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal (Ideal.span (((↑) : Xc k → FractionRing A) ⁻¹' Ns k)))
    (βa βb : U ⟶ Spec (CommRingCat.of A)) (fa : Za ⟶ Z) (fb : Zb ⟶ Z) (eZ : Za ≅ Zb) (u : Za ⟶ U)
    (ha : fa ≫ πZ = u ≫ βa) (hb : eZ.hom ≫ fb ≫ πZ = u ≫ βb)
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
    (hagree : ∀ k k', Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P
      ((Submodule.span (Algebra.adjoin Γ(U, ⊤) ((φ₁ '' (Xc k : Set (FractionRing A))) ∪
        φ₂ '' (Xc k' : Set (FractionRing A)))) (φ₁ '' Ns k)).restrictScalars Γ(U, ⊤))
      ((Submodule.span (Algebra.adjoin Γ(U, ⊤) ((φ₁ '' (Xc k : Set (FractionRing A))) ∪
        φ₂ '' (Xc k' : Set (FractionRing A)))) (φ₂ '' Ns k')).restrictScalars Γ(U, ⊤))) :
    I.comap fa = (I.comap fb).comap eZ.hom := by
  classical
  have key : ∀ (C : Scheme.{u}) (ι0 : C ⟶ Za) [IsOpenImmersion ι0] (k k' : ι)
      (m₁ : C ⟶ Spec (CommRingCat.of (Xc k))) (m₂ : C ⟶ Spec (CommRingCat.of (Xc k'))),
      ι0 ≫ fa = m₁ ≫ e k → ι0 ≫ eZ.hom ≫ fb = m₂ ≫ e k' →
      (I.comap fa).comap ι0 = ((I.comap fb).comap eZ.hom).comap ι0 := by
    intro C ι0 _ k k' m₁ m₂ h1 h2
    have hm₁ : m₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Xc k))) = ι0 ≫ u ≫ βa := by
      rw [← he k, ← Category.assoc, ← h1]
      simp only [Category.assoc]
      rw [ha]
    have hm₂ : m₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Xc k'))) = ι0 ≫ u ≫ βb := by
      rw [← he k', ← Category.assoc, ← h2]
      simp only [Category.assoc]
      rw [hb]
    rw [← Scheme.IdealSheafData.comap_comp I eZ.hom fb, ← Scheme.IdealSheafData.comap_comp I ι0 (eZ.hom ≫ fb),
      ← Scheme.IdealSheafData.comap_comp I ι0 fa, h1, h2, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, hI, hI]
    refine comap_ofIdeal_top_ext m₁ m₂
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (Xc k))).inv.hom
        (Ideal.span (((↑) : Xc k → FractionRing A) ⁻¹' Ns k)))
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (Xc k'))).inv.hom
        (Ideal.span (((↑) : Xc k' → FractionRing A) ⁻¹' Ns k'))) ?_
    intro c
    rw [Ideal.map_map, Ideal.map_map, Ideal.map_span, Ideal.map_span]
    have hgz : ∀ t, ((ι0 ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom t =
        (ι0.stalkMap c).hom ((u.appTop ≫ Za.presheaf.germ ⊤ (ι0 c) trivial).hom t) :=
      fun t => germ_comp_stalkMap ι0 u c t
    have hg : nonZeroDivisors Γ(U, ⊤) ≤ (nonZeroDivisors (C.presheaf.stalk c)).comap
        ((ι0 ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom := by
      intro t ht
      show ((ι0 ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom t ∈ nonZeroDivisors (C.presheaf.stalk c)
      rw [hgz]
      exact mem_nonZeroDivisors_of_isIso _ (hnzd (ι0 c) t ht)
    have hga : nonZeroDivisors A ≤ (nonZeroDivisors (C.presheaf.stalk c)).comap
        (((ι0 ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom.comp
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom) :=
      fun a ha => hg (hβa a ha)
    have hgb : nonZeroDivisors A ≤ (nonZeroDivisors (C.presheaf.stalk c)).comap
        (((ι0 ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom.comp
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom) :=
      fun a ha => hg (hβb a ha)
    have hcat₁ : CommRingCat.ofHom (algebraMap A (Xc k)) ≫ (Scheme.ΓSpecIso (CommRingCat.of (Xc k))).inv ≫
        m₁.appTop ≫ C.presheaf.germ ⊤ c trivial =
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop) ≫ (ι0 ≫ u).appTop ≫
          C.presheaf.germ ⊤ c trivial := by
      have h := congrArg Scheme.Hom.appTop hm₁
      simp only [Scheme.Hom.comp_appTop, Category.assoc] at h
      rw [← Category.assoc (CommRingCat.ofHom _), Scheme.ΓSpecIso_inv_naturality]
      simp only [Scheme.Hom.comp_appTop, Category.assoc]
      rw [reassoc_of% h]
    have hcat₂ : CommRingCat.ofHom (algebraMap A (Xc k')) ≫ (Scheme.ΓSpecIso (CommRingCat.of (Xc k'))).inv ≫
        m₂.appTop ≫ C.presheaf.germ ⊤ c trivial =
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop) ≫ (ι0 ≫ u).appTop ≫
          C.presheaf.germ ⊤ c trivial := by
      have h := congrArg Scheme.Hom.appTop hm₂
      simp only [Scheme.Hom.comp_appTop, Category.assoc] at h
      rw [← Category.assoc (CommRingCat.ofHom _), Scheme.ΓSpecIso_inv_naturality]
      simp only [Scheme.Hom.comp_appTop, Category.assoc]
      rw [reassoc_of% h]
    have hψ₁ : ∀ a, (((m₁.appTop ≫ C.presheaf.germ ⊤ c trivial).hom).comp
        (Scheme.ΓSpecIso (CommRingCat.of (Xc k))).inv.hom) (algebraMap A (Xc k) a) =
        ((ι0 ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom a) :=
      fun a => congrArg (fun f => f.hom a) hcat₁
    have hψ₂ : ∀ a, (((m₂.appTop ≫ C.presheaf.germ ⊤ c trivial).hom).comp
        (Scheme.ΓSpecIso (CommRingCat.of (Xc k'))).inv.hom) (algebraMap A (Xc k') a) =
        ((ι0 ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom
          (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom a) :=
      fun a => congrArg (fun f => f.hom a) hcat₂
    obtain ⟨s, hsP, h12, h21⟩ := hagree k k'
    have hsu : IsUnit (((ι0 ≫ u).appTop ≫ C.presheaf.germ ⊤ c trivial).hom s) := by
      rw [hgz]
      exact (hunit s hsP (ι0 c)).map _
    have h21' := h21
    rw [Set.union_comm (φ₁ '' _)] at h21'
    refine le_antisymm ?_ ?_
    · exact span_le_of_agree ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom φ₁ φ₂ hφ₁ hφ₂ (Xc k) (Xc k') (Ns k) (Ns k')
        (hNs k') _ hg hga hgb _ _ hψ₁ hψ₂ s hsu (fun z hz => h12 z hz)
    · exact span_le_of_agree ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom φ₂ φ₁ hφ₂ hφ₁ (Xc k') (Xc k) (Ns k') (Ns k)
        (hNs k) _ hg hgb hga _ _ hψ₂ hψ₁ s hsu (fun z hz => h21' z hz)
  have hopen : ∀ p : ι × ι, IsOpenImmersion
      (pullback.fst (pullback.fst fa (e p.1) ≫ eZ.hom ≫ fb) (e p.2) ≫ pullback.fst fa (e p.1)) :=
    fun p => inferInstance
  refine idealSheaf_ext_of_cover
    (fun p : ι × ι => pullback (pullback.fst fa (e p.1) ≫ eZ.hom ≫ fb) (e p.2))
    (fun p => pullback.fst (pullback.fst fa (e p.1) ≫ eZ.hom ≫ fb) (e p.2) ≫ pullback.fst fa (e p.1))
    ?_ ?_
  · intro z
    obtain ⟨k, q, hq⟩ := hcov (fa z)
    obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := fa) (g := e k) z q hq.symm
    obtain ⟨k', q', hq'⟩ := hcov (fb (eZ.hom z))
    obtain ⟨w', hw1', -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := pullback.fst fa (e k) ≫ eZ.hom ≫ fb) (g := e k') w q'
      (by rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw1, hq'])
    refine ⟨(k, k'), w', ?_⟩
    show (pullback.fst (pullback.fst fa (e k) ≫ eZ.hom ≫ fb) (e k') ≫ pullback.fst fa (e k)) w' = z
    rw [Scheme.Hom.comp_apply, hw1', hw1]
  · intro p
    refine key _ _ p.1 p.2 (pullback.fst (pullback.fst fa (e p.1) ≫ eZ.hom ≫ fb) (e p.2) ≫ pullback.snd fa (e p.1))
      (pullback.snd (pullback.fst fa (e p.1) ≫ eZ.hom ≫ fb) (e p.2)) ?_ ?_
    · rw [Category.assoc, pullback.condition, Category.assoc]
    · rw [Category.assoc]
      exact pullback.condition

end Desingularization.FunctorialResolution.CanonicalBlowupTower
