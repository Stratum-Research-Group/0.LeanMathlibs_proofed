import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProjective
import Desingularization.FunctorialResolution.DivisibilityOnBlowups.DivisibilityOnBlowup
import Desingularization.FunctorialResolution.NormalizedBlowupOfIntegralClosurePowers
import Desingularization.FunctorialResolution.CanonicityOfNormalization
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.DivisibilityOnBlowups

private theorem mem_map_ideal_of_local {X W : Scheme.{u}} (π : W ⟶ X) [QuasiCompact π]
    (M : W.IdealSheafData) (U : X.affineOpens) (r : Γ(X, U.1))
    (h : ∀ x ∈ π ⁻¹ᵁ U.1, ∃ (V : W.Opens) (hVa : IsAffineOpen V) (hV : V ≤ π ⁻¹ᵁ U.1),
      x ∈ V ∧ π.appLE U.1 V hV r ∈ M.ideal ⟨V, hVa⟩) :
    r ∈ (M.map π).ideal U := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker]
  change M.subschemeι.app (π ⁻¹ᵁ U.1) (π.app U.1 r) = 0
  apply app_eq_zero_of_local M.subschemeι (π ⁻¹ᵁ U.1) (π.app U.1 r)
  intro y hy
  obtain ⟨V, hVa, hV, hyV, hmem⟩ := h _ hy
  refine ⟨M.subschemeι ⁻¹ᵁ V, fun z hz => hV hz, hyV, ?_⟩
  have hker : π.appLE U.1 V hV r ∈ RingHom.ker (M.subschemeι.app V).hom := by
    have h' : M.ideal ⟨V, hVa⟩ = M.subschemeι.ker.ideal ⟨V, hVa⟩ := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
    rw [h', Scheme.Hom.ker_apply] at hmem
    exact hmem
  rw [RingHom.mem_ker] at hker
  have e1 : M.subschemeι.appLE (π ⁻¹ᵁ U.1) (M.subschemeι ⁻¹ᵁ V) (fun z hz => hV hz) =
      W.presheaf.map (homOfLE hV).op ≫ M.subschemeι.app V := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
  rw [e1, CommRingCat.comp_apply]
  exact hker

theorem mem_map_ideal_of_forall_affine {X W : Scheme.{u}} (π : W ⟶ X) [QuasiCompact π] (M : W.IdealSheafData) (U : X.affineOpens)
    (r : Γ(X, U.1))
    (h : ∀ (V : W.Opens) (hVa : IsAffineOpen V) (hV : V ≤ π ⁻¹ᵁ U.1),
      π.appLE U.1 V hV r ∈ M.ideal ⟨V, hVa⟩) :
    r ∈ (M.map π).ideal U := by
  apply mem_map_ideal_of_local π M U r
  intro x hx
  obtain ⟨V, hVa, hxV, hVle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens) hx
  exact ⟨V, hVa, hVle, hxV, h V hVa hVle⟩

end Desingularization.FunctorialResolution.DivisibilityOnBlowups

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.DivisibilityOnBlowups

private theorem ideal_mul_apply {X : Scheme.{u}} (I J : X.IdealSheafData) (V : X.affineOpens) :
    (I * J).ideal V = I.ideal V * J.ideal V :=
  Submodule.toSubMulAction_inj.mp rfl

private theorem app_injective_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (hfg : f ≫ g = h) (U : Z.Opens) (hg : Function.Injective (g.app U))
    (hf : Function.Injective (f.app (g ⁻¹ᵁ U))) : Function.Injective (h.app U) := by
  subst hfg
  exact fun a b hab => hg (hf hab)

theorem projective_normalized_blowup : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupIsProjective.{u} := by
  intro S Y _ π K L M hS hK hπ hL
  have hπ' := hπ
  obtain ⟨B, b, ν, hb, hνb, hνfin, hYn, -⟩ := hπ'
  haveI : IsProper b := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  haveI : IsProper π := hνb ▸ inferInstance
  haveI : AlgebraicGeometry.IsReduced S :=
    Desingularization.FunctorialResolution.IntegralClosurePowers.isReduced_of_isNormalScheme hS
  
  have hLc : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      (L.comap π) := by
    apply Desingularization.FunctorialResolution.Composition.isEffectiveCartier_comap_of_dense_injective π hL
    · intro t; exact (hYn t).1
    · obtain ⟨V, hiso, -, hdense, -⟩ :=
        Desingularization.FunctorialResolution.Composition.exists_dense_isIso_open_of_isNormalizedBlowup hπ
          (Desingularization.FunctorialResolution.Composition.dense_compl_support_of_isNowhereDense K hK)
      refine hdense.mono ?_
      intro t ht
      have h1 : IsIso ((π ∣_ V).stalkMap ⟨t, ht⟩) := ((isIso_iff_isIso_stalkMap _).mp hiso).2 _
      have h2 : IsIso (π.stalkMap t) :=
        ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap π V ⟨t, ht⟩)).mp h1
      exact (ConcreteCategory.bijective_of_isIso (π.stalkMap t)).1
  apply le_antisymm
  · choose U f hxU hf hLU using hL
    refine Scheme.IdealSheafData.le_of_iSup_eq_top U ?_ ?_
    · exact eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩
    intro x r hr
    
    have hmem : ∀ (V : Y.Opens) (hVa : IsAffineOpen V) (hV : V ≤ π ⁻¹ᵁ (U x).1),
        π.appLE (U x).1 V hV r ∈ (L.comap π * M).ideal ⟨V, hVa⟩ := by
      intro V hVa hV
      have h1 := Scheme.IdealSheafData.appLE_mem_comap_ideal ((L.comap π * M).map π) π (U x) ⟨V, hVa⟩ hV hr
      exact Scheme.IdealSheafData.comap_map_le _ _ _ h1
    have hgen : ∀ (V : Y.Opens) (hVa : IsAffineOpen V) (hV : V ≤ π ⁻¹ᵁ (U x).1),
        (L.comap π).ideal ⟨V, hVa⟩ = Ideal.span {π.appLE (U x).1 V hV (f x)} := by
      intro V hVa hV
      rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE L π (U x) ⟨V, hVa⟩ hV, hLU x,
        Ideal.map_span, Set.image_singleton]
    rw [ideal_mul_apply]
    have hdiv : ∀ (V : Y.Opens), IsAffineOpen V → ∀ (hV : V ≤ π ⁻¹ᵁ (U x).1),
        ∃ m : Γ(Y, V), π.appLE (U x).1 V hV r = π.appLE (U x).1 V hV (f x) * m := by
      intro V hVa hV
      have h1 := hmem V hVa hV
      rw [ideal_mul_apply] at h1
      have h2 : π.appLE (U x).1 V hV r ∈ (L.comap π).ideal ⟨V, hVa⟩ :=
        (Ideal.mul_le_inf.trans inf_le_left) h1
      rw [hgen V hVa hV] at h2
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h2
      refine ⟨a, ?_⟩
      rw [← ha]
      exact mul_comm _ _
    obtain ⟨d₀, hd₀⟩ :=
      Desingularization.FunctorialResolution.normalizedBlowup_integralClosure_pow S Y π K hK hπ
    obtain ⟨J, -, hJ⟩ := hd₀ d₀ le_rfl
    obtain ⟨φ, hφ⟩ := Desingularization.FunctorialResolution.normalization_canonical S Y π K hK hπ (U x)
    have hloc :=
      Desingularization.FunctorialResolution.IntegralClosurePowers.isNormal_localization_maximal_sections
        hS (U x).2
    haveI : IsNoetherianRing Γ(S, (U x).1) := IsLocallyNoetherian.component_noetherian (U x)
    have hVN : IsAffineOpen (π.fromNormalization ⁻¹ᵁ (U x).1) := (U x).2.preimage _
    have hsurj : Function.Surjective (π.fromNormalization.app (U x).1) := by
      intro y
      obtain ⟨z, hz⟩ :=
        Desingularization.FunctorialResolution.DivisibilityOnBlowups.algebraMap_integralClosure_surjective
          hloc (φ y)
      exact ⟨z, φ.injective (by rw [hφ, hz])⟩
    have hinjF : Function.Injective (π.fromNormalization.app (U x).1) := by
      intro a c h
      have h' := congrArg φ h
      rw [hφ, hφ] at h'
      exact IsFractionRing.injective Γ(S, (U x).1) (FractionRing Γ(S, (U x).1)) (congrArg Subtype.val h')
    have hinjT : Function.Injective (π.toNormalization.app (π.fromNormalization ⁻¹ᵁ (U x).1)) := by
      have h0 := Scheme.Hom.ker_apply π.toNormalization ⟨_, hVN⟩
      rw [Scheme.Hom.ker_toNormalization] at h0
      rw [injective_iff_map_eq_zero]
      intro a ha
      have ha' : a ∈ RingHom.ker (π.toNormalization.app (π.fromNormalization ⁻¹ᵁ (U x).1)).hom := ha
      rw [← h0] at ha'
      exact ha'
    have hinj : Function.Injective (π.app (U x).1) :=
      app_injective_of_comp π.toNormalization π.fromNormalization π π.toNormalization_fromNormalization
        (U x).1 hinjF hinjT
    obtain ⟨s, hs⟩ := Desingularization.FunctorialResolution.DivisibilityOnBlowups.dvd_of_dvd_on_blowup
      π π.toNormalization π.fromNormalization π.toNormalization_fromNormalization J hJ (U x) hVN hsurj
      hinj hloc (f x) r (hf x) hdiv
    rw [← hs]
    refine Ideal.mul_mem_mul (by rw [hLU x]; exact Ideal.mem_span_singleton_self (f x)) ?_
    apply mem_map_ideal_of_local π M (U x) s
    intro w hw
    obtain ⟨V', g', hwV', hg', hV'⟩ := hLc w
    obtain ⟨e, heV, hwe⟩ := V'.2.exists_basicOpen_le ⟨w, hw⟩ hwV'
    have hVa : IsAffineOpen (Y.basicOpen e) := V'.2.basicOpen e
    obtain ⟨g, hg, hgV⟩ := Desingularization.FunctorialResolution.Composition.exists_generator_basicOpen_of_span
      (L.comap π) V' hg' hV' e ⟨Y.basicOpen e, hVa⟩ rfl
    refine ⟨Y.basicOpen e, hVa, heV, hwe, ?_⟩
    have hrV := hmem _ hVa heV
    rw [ideal_mul_apply] at hrV
    rw [hgV, Ideal.mem_span_singleton_mul] at hrV
    obtain ⟨m, hm, hgm⟩ := hrV
    have hgγ : g ∈ Ideal.span {π.appLE (U x).1 _ heV (f x)} := by
      rw [← hgen _ hVa heV, hgV]
      exact Ideal.mem_span_singleton_self g
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hgγ
    have hπr : π.appLE (U x).1 _ heV (f x * s) =
        π.appLE (U x).1 _ heV (f x) * π.appLE (U x).1 _ heV s := map_mul _ _ _
    have key : g * (π.appLE (U x).1 _ heV s - d * m) = 0 := by
      calc g * (π.appLE (U x).1 _ heV s - d * m)
          = d * (π.appLE (U x).1 _ heV (f x) * π.appLE (U x).1 _ heV s) - d * (g * m) := by
            rw [← hd]; ring
        _ = 0 := by rw [← hπr, hs, hgm, sub_self]
    have h0 := (mul_left_mem_nonZeroDivisors_eq_zero_iff hg).mp key
    rw [sub_eq_zero] at h0
    rw [h0]
    exact Ideal.mul_mem_left _ d hm
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.comap_mul]
    exact mul_le_mul' le_rfl (Scheme.IdealSheafData.comap_map_le _ _)

end Desingularization.FunctorialResolution
