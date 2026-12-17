import LargeCharacteristic.Resolution
import LargeCharacteristic.Foundations.Cohen

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic

theorem resolutionCorollaries_isRegularLocalRing_of_not_mem_support {X W : Scheme.{u}}
    {J : X.IdealSheafData} {π : W ⟶ X} (hπ : IsBlowUp J π) (hW : IsRegularScheme W) (x : X)
    (hx : x ∉ (J.support : Set X)) : IsRegularLocalRing (X.presheaf.stalk x) := by
  have hiso := BlowUp.isIso_restrict_compl_support hπ
  obtain ⟨w, hw⟩ := (π ∣_ J.support.compl).surjective ⟨x, hx⟩
  have hwx : π w.1 = x := by
    rw [← morphismRestrict_base_coe, hw]
  have : IsOpenImmersion (π ∣_ J.support.compl) := inferInstance
  have h1 : IsIso ((π ∣_ J.support.compl).stalkMap w) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp this).2 w
  have : IsIso (π.stalkMap w.1) :=
    ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (morphismRestrictStalkMap π _ w)).mp h1
  have := hW w.1
  subst hwx
  exact IsRegularLocalRing.of_ringEquiv (asIso (π.stalkMap w.1)).commRingCatIsoToRingEquiv.symm

theorem resolutionCorollaries_isReduced_of_isRegularScheme {W : Scheme.{u}}
    (hW : IsRegularScheme W) : IsReduced W := by
  have : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) := fun w => by
    have := hW w
    have := IsRegularLocalRing.isDomain (W.presheaf.stalk w)
    infer_instance
  exact isReduced_of_isReduced_stalk W

theorem resolutionCorollaries_dense_compl_support {T : Scheme.{u}} [IsReduced T]
    {I : T.IdealSheafData} (hI : IsEffectiveCartier I) : Dense (I.support : Set T)ᶜ := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hxO⟩
  obtain ⟨V, hxV, g, hIg, hg⟩ := hI x
  let O' : T.Opens := ⟨O, hO⟩
  obtain ⟨h, hhle, hxh⟩ := V.2.exists_basicOpen_le (V := O' ⊓ V.1) ⟨x, hxO, hxV⟩ hxV
  have hne : T.basicOpen (h * g) ≠ ⊥ := by
    rw [Ne, basicOpen_eq_bot_iff, mul_right_mem_nonZeroDivisors_eq_zero_iff hg]
    rintro rfl
    simp at hxh
  obtain ⟨y, hy⟩ : ∃ y, y ∈ T.basicOpen (h * g) := by
    by_contra hc
    push Not at hc
    exact hne (eq_bot_iff.2 fun y hy => (hc y hy).elim)
  rw [Scheme.basicOpen_mul] at hy
  refine ⟨y, (hhle hy.1).1, ?_⟩
  rw [Set.mem_compl_iff, SetLike.mem_coe,
    Scheme.IdealSheafData.mem_support_iff_of_mem (hhle hy.1).2, Scheme.mem_zeroLocus_iff, hIg]
  intro H
  exact (H g (Ideal.subset_span (Set.mem_singleton g))) hy.2

theorem resolutionAllFieldsLargeCharacteristic_dense_support_finiteType (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
        ResolutionHypotheses d f →
          ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
            ResolutionConclusion J π U ∧
            Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
            (J.support : Set X) = singularLocus X ∧
            (J.support : Set X) = (U : Set X)ᶜ ∧
            ∀ V : X.affineOpens, (J.ideal V).FG := by
  obtain ⟨p₀, hp₀⟩ := resolutionAllFieldsLargeCharacteristic.{u} d
  refine ⟨p₀, fun p hp hle k _ _ X f hX => ?_⟩
  obtain ⟨J, W, π, U, hC⟩ := hp₀ p hp hle hp k X f hX
  have hπ : IsBlowUp J π := hC.1
  have hsing : (J.support : Set X) ⊆ singularLocus X := hC.2.1
  have hW : IsRegularScheme W := hC.2.2.1
  have hU : ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) := hC.2.2.2.2.2.2.1
  have hsupp : (J.support : Set X) = singularLocus X := by
    refine Set.Subset.antisymm hsing fun x hx => ?_
    by_contra h
    exact hx (resolutionCorollaries_isRegularLocalRing_of_not_mem_support hπ hW x h)
  have hcompl : singularLocus X = (U : Set X)ᶜ := by
    ext x
    rw [mem_singularLocus_iff, Set.mem_compl_iff, SetLike.mem_coe, hU x]
  have : IsReduced W := resolutionCorollaries_isReduced_of_isRegularScheme hW
  refine ⟨J, W, π, U, hC, ?_, hsupp, hsupp.trans hcompl, fun V => ?_⟩
  · refine (resolutionCorollaries_dense_compl_support hπ.1).mono fun w hw => ?_
    by_contra hwU
    apply hw
    have h1 : π w ∈ (J.support : Set X) := by
      rw [hsupp.trans hcompl]
      exact hwU
    rw [SetLike.mem_coe, inverseImageIdeal, Scheme.IdealSheafData.support_comap]
    exact h1
  · have := BlowUp.isNoetherianRing_of_resolutionHypotheses f hX V
    exact IsNoetherian.noetherian _

theorem principalisationAllFieldsLargeCharacteristic_dense_support_finiteType (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
        ResolutionHypotheses d f → ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
          ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
            PrincipalisationConclusion I J π U ∧
            Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
            singularLocus X ⊆ (J.support : Set X) ∧
            ∀ V : X.affineOpens, (J.ideal V).FG := by
  obtain ⟨p₀, hp₀⟩ := principalisationAllFieldsLargeCharacteristic.{u} d
  refine ⟨p₀, fun p hp hle k _ _ X f hX I hI => ?_⟩
  obtain ⟨J, W, π, U, hC⟩ := hp₀ p hp hle hp k X f hX I hI
  have hπ : IsBlowUp J π := hC.1
  have hW : IsRegularScheme W := hC.2.2.2.1
  have hU : ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧
      x ∉ (I.support : Set X) := hC.2.2.2.2.2.1
  have hcart : IsEffectiveCartier (inverseImageIdeal I π) := hC.2.2.2.2.2.2.2
  have hsing : singularLocus X ⊆ (J.support : Set X) := fun x hx => by
    by_contra h
    exact hx (resolutionCorollaries_isRegularLocalRing_of_not_mem_support hπ hW x h)
  have : IsReduced W := resolutionCorollaries_isReduced_of_isRegularScheme hW
  refine ⟨J, W, π, U, hC, ?_, hsing, fun V => ?_⟩
  · have hJ := resolutionCorollaries_dense_compl_support hπ.1
    have hI' := resolutionCorollaries_dense_compl_support hcart
    refine (hJ.inter_of_isOpen_left hI' (inverseImageIdeal J π).support.isClosed.isOpen_compl).mono
      fun w hw => ?_
    obtain ⟨hwJ, hwI⟩ := hw
    rw [Set.mem_compl_iff, SetLike.mem_coe, inverseImageIdeal,
      Scheme.IdealSheafData.support_comap] at hwJ hwI
    exact (hU (π w)).2
      ⟨resolutionCorollaries_isRegularLocalRing_of_not_mem_support hπ hW _ hwJ, hwI⟩
  · have := BlowUp.isNoetherianRing_of_resolutionHypotheses f hX V
    exact IsNoetherian.noetherian _

end LargeCharacteristic
