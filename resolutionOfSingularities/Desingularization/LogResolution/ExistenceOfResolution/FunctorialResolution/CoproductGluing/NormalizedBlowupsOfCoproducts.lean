import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.NormalizedBlowupsOfCoproducts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.dense_of_dense_preimages_coprod {A B : Scheme.{u}} (S : Set (A ⨿ B : Scheme.{u}))
    (h₁ : Dense ((coprod.inl : A ⟶ A ⨿ B) ⁻¹' S)) (h₂ : Dense ((coprod.inr : B ⟶ A ⨿ B) ⁻¹' S)) :
    Dense S := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hx⟩
  obtain ⟨(a | b), rfl⟩ := (coprodMk A B).surjective x
  · rw [coprodMk_inl] at hx
    obtain ⟨z, hzO, hzS⟩ := h₁.inter_open_nonempty _ (hO.preimage (coprod.inl : A ⟶ A ⨿ B).continuous) ⟨a, hx⟩
    exact ⟨_, hzO, hzS⟩
  · rw [coprodMk_inr] at hx
    obtain ⟨z, hzO, hzS⟩ := h₂.inter_open_nonempty _ (hO.preimage (coprod.inr : B ⟶ A ⨿ B).continuous) ⟨b, hx⟩
    exact ⟨_, hzO, hzS⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.coprod_point_cases {A B : Scheme.{u}} (x : (A ⨿ B : Scheme.{u})) :
    (∃ a : A, (coprod.inl : A ⟶ A ⨿ B) a = x) ∨ (∃ b : B, (coprod.inr : B ⟶ A ⨿ B) b = x) := by
  obtain ⟨(a | b), rfl⟩ := (coprodMk A B).surjective x
  · exact Or.inl ⟨a, (coprodMk_inl A B a).symm⟩
  · exact Or.inr ⟨b, (coprodMk_inr A B b).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.normal_stalk_iff_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)] :
    (IsDomain (B.presheaf.stalk (f a)) ∧ IsIntegrallyClosed (B.presheaf.stalk (f a))) ↔
      (IsDomain (A.presheaf.stalk a) ∧ IsIntegrallyClosed (A.presheaf.stalk a)) := by
  let e := (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨e.symm.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isNormal_coprod {A B : Scheme.{u}} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme A) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme (A ⨿ B : Scheme.{u}) := by
  intro x
  rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.coprod_point_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.normal_stalk_iff_of_isIso_stalkMap (coprod.inl : A ⟶ A ⨿ B) a).2 (hA a)
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.normal_stalk_iff_of_isIso_stalkMap (coprod.inr : B ⟶ A ⨿ B) b).2 (hB b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isNormalizedBlowup_comp_iso {X Y W : Scheme.{u}} {π : W ⟶ X} {I : X.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (e : X ≅ Y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (π ≫ e.hom) (I.comap e.inv) := by
  obtain ⟨B, b, ν, hb, hc, hf, hn, U, hd, hi, hp⟩ := h
  exact ⟨B, b ≫ e.hom, ν, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowupAlong_of_isBlowup ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong hb).comp_iso_hom e), by rw [← Category.assoc, hc],
    hf, hn, U, hd, hi, hp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isIso_restrict_sup {X Y : Scheme.{u}} (f : X ⟶ Y) (V₁ V₂ : Y.Opens) [IsIso (f ∣_ V₁)]
    [IsIso (f ∣_ V₂)] : IsIso (f ∣_ (V₁ ⊔ V₂)) := by
  have key : ∀ (W : Y.Opens), W ≤ V₁ ⊔ V₂ → IsIso (f ∣_ W) →
      IsIso ((f ∣_ (V₁ ⊔ V₂)) ∣_ ((V₁ ⊔ V₂).ι ⁻¹ᵁ W)) := by
    intro W hW hWi
    refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict f (V₁ ⊔ V₂) ((V₁ ⊔ V₂).ι ⁻¹ᵁ W))).mpr ?_
    have hW' : (V₁ ⊔ V₂).ι ''ᵁ ((V₁ ⊔ V₂).ι ⁻¹ᵁ W) = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr hW
    show IsIso (f ∣_ ((V₁ ⊔ V₂).ι ''ᵁ ((V₁ ⊔ V₂).ι ⁻¹ᵁ W)))
    rw [hW']
    exact hWi
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun i : Bool => (V₁ ⊔ V₂).ι ⁻¹ᵁ (if i then V₁ else V₂)) ?_ ?_
  · ext x
    simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe, Opens.coe_top, Set.mem_univ, iff_true]
    have hx : (V₁ ⊔ V₂).ι x ∈ V₁ ⊔ V₂ := by
      rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι (V₁ ⊔ V₂)]; exact ⟨x, rfl⟩
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  · intro i
    cases i
    · exact key V₂ le_sup_right inferInstance
    · exact key V₁ le_sup_left inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isIso_coprod_map_restrict_inl_range {W₁ W₂ B₁ B₂ : Scheme.{u}} (ν₁ : W₁ ⟶ B₁) (ν₂ : W₂ ⟶ B₂)
    (U₁ : B₁.Opens) [IsIso (ν₁ ∣_ U₁)] :
    IsIso (coprod.map ν₁ ν₂ ∣_ (U₁.ι ≫ (coprod.inl : B₁ ⟶ B₁ ⨿ B₂)).opensRange) := by
  have sq := (IsPullback.of_hasPullback ν₁ U₁.ι).paste_horiz (isPullback_inl_inl_coprodMap ν₁ ν₂).flip
  have h0 : IsIso (ν₁ ∣_ U₁.ι.opensRange) := by rw [Scheme.Opens.opensRange_ι]; infer_instance
  have h1 : IsIso (pullback.snd ν₁ U₁.ι) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictOpensRange ν₁ U₁.ι)).mp h0
  have e : pullback.snd (coprod.map ν₁ ν₂) (U₁.ι ≫ (coprod.inl : B₁ ⟶ B₁ ⨿ B₂)) =
      sq.isoPullback.inv ≫ pullback.snd ν₁ U₁.ι := by
    rw [Iso.eq_inv_comp, sq.isoPullback_hom_snd]
  have h2 : IsIso (pullback.snd (coprod.map ν₁ ν₂) (U₁.ι ≫ (coprod.inl : B₁ ⟶ B₁ ⨿ B₂))) := by
    rw [e]; infer_instance
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictOpensRange _ _)).mpr h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isIso_coprod_map_restrict_inr_range {W₁ W₂ B₁ B₂ : Scheme.{u}} (ν₁ : W₁ ⟶ B₁) (ν₂ : W₂ ⟶ B₂)
    (U₂ : B₂.Opens) [IsIso (ν₂ ∣_ U₂)] :
    IsIso (coprod.map ν₁ ν₂ ∣_ (U₂.ι ≫ (coprod.inr : B₂ ⟶ B₁ ⨿ B₂)).opensRange) := by
  have sq := (IsPullback.of_hasPullback ν₂ U₂.ι).paste_horiz (isPullback_inr_inr_coprodMap ν₁ ν₂).flip
  have h0 : IsIso (ν₂ ∣_ U₂.ι.opensRange) := by rw [Scheme.Opens.opensRange_ι]; infer_instance
  have h1 : IsIso (pullback.snd ν₂ U₂.ι) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictOpensRange ν₂ U₂.ι)).mp h0
  have e : pullback.snd (coprod.map ν₁ ν₂) (U₂.ι ≫ (coprod.inr : B₂ ⟶ B₁ ⨿ B₂)) =
      sq.isoPullback.inv ≫ pullback.snd ν₂ U₂.ι := by
    rw [Iso.eq_inv_comp, sq.isoPullback_hom_snd]
  have h2 : IsIso (pullback.snd (coprod.map ν₁ ν₂) (U₂.ι ≫ (coprod.inr : B₂ ⟶ B₁ ⨿ B₂))) := by
    rw [e]; infer_instance
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictOpensRange _ _)).mpr h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isNormalizedBlowup_coprod_map {X₁ X₂ W₁ W₂ : Scheme.{u}} {π₁ : W₁ ⟶ X₁} {π₂ : W₂ ⟶ X₂}
    {I : (X₁ ⨿ X₂ : Scheme.{u}).IdealSheafData}
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₁ (I.comap (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)))
    (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ (I.comap (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (coprod.map π₁ π₂) I := by
  obtain ⟨B₁, b₁, ν₁, hb₁, hc₁, hf₁, hn₁, U₁, hd₁, hi₁, hp₁⟩ := h₁
  obtain ⟨B₂, b₂, ν₂, hb₂, hc₂, hf₂, hn₂, U₂, hd₂, hi₂, hp₂⟩ := h₂
  let U : (B₁ ⨿ B₂ : Scheme.{u}).Opens := (U₁.ι ≫ (coprod.inl : B₁ ⟶ B₁ ⨿ B₂)).opensRange ⊔
    (U₂.ι ≫ (coprod.inr : B₂ ⟶ B₁ ⨿ B₂)).opensRange
  have hU₁ : ∀ y ∈ U₁, (coprod.inl : B₁ ⟶ B₁ ⨿ B₂) y ∈ U := fun y hy => Or.inl ⟨⟨y, hy⟩, rfl⟩
  have hU₂ : ∀ y ∈ U₂, (coprod.inr : B₂ ⟶ B₁ ⨿ B₂) y ∈ U := fun y hy => Or.inr ⟨⟨y, hy⟩, rfl⟩
  have hfin : IsFinite (coprod.map ν₁ ν₂) := by
    have e : coprod.map ν₁ ν₂ = coprod.desc (ν₁ ≫ coprod.inl) (ν₂ ≫ coprod.inr) := by ext <;> simp
    rw [e]; infer_instance
  refine ⟨B₁ ⨿ B₂, coprod.map b₁ b₂, coprod.map ν₁ ν₂,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowupAlong_of_isBlowup (_root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.coprod (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong hb₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong hb₂)),
    by rw [coprod.map_map, hc₁, hc₂], hfin,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isNormal_coprod hn₁ hn₂, U, ?_, ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.dense_of_dense_preimages_coprod _ (hd₁.mono fun y hy => hU₁ y hy) (hd₂.mono fun y hy => hU₂ y hy)
  · have := hi₁
    have := hi₂
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isIso_coprod_map_restrict_inl_range ν₁ ν₂ U₁
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isIso_coprod_map_restrict_inr_range ν₁ ν₂ U₂
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isIso_restrict_sup _ _ _
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.dense_of_dense_preimages_coprod _ (hp₁.mono fun w hw => ?_) (hp₂.mono fun w hw => ?_)
    · show (coprod.map ν₁ ν₂) ((coprod.inl : W₁ ⟶ W₁ ⨿ W₂) w) ∈ U
      rw [← Scheme.Hom.comp_apply, coprod.inl_map, Scheme.Hom.comp_apply]
      exact hU₁ _ hw
    · show (coprod.map ν₁ ν₂) ((coprod.inr : W₂ ⟶ W₁ ⨿ W₂) w) ∈ U
      rw [← Scheme.Hom.comp_apply, coprod.inr_map, Scheme.Hom.comp_apply]
      exact hU₂ _ hw

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.NormalizedBlowupsOfCoproducts
