import LargeCharacteristic.EquivariantExcellent.Chain
import LargeCharacteristic.Excellent.Principalisation
import LargeCharacteristic.Excellent.ResolutionExcellent
import LargeCharacteristic.CharZero.Excellent
import LargeCharacteristic.StatementExcellent
import LargeCharacteristic.StatementCharZero
import LargeCharacteristic.StatementEquivariant

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace LargeCharacteristic.EquivariantExcellent

open LargeCharacteristic.Excellent LargeCharacteristic.BlowUp

private theorem equivariantExcellent_exists_pow_eq {X : Scheme.{u}} [CompactSpace X]
    (st : Stage X) (hS1 : ∀ U, (st.affine U).S1) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => (U : X.Opens).isOpen)
    (fun x _ => by
      have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
        rw [iSup_affineOpens_eq_top]
        trivial
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)
  have hU : ∀ U : X.affineOpens, ∃ c, 1 ≤ c ∧ ∀ k, 1 ≤ k → ∀ n, 1 ≤ n →
      (st.J ((n * (k * c)) • st.lam)).ideal U = ((st.J ((k * c) • st.lam)).ideal U) ^ n :=
    fun U => filtrationRees_exists_pow_eq _ _ _ (stagePower_fg (st.affine U) (hS1 U))
  choose c hc1 hc using hU
  have hne : ∏ U ∈ t, c U ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun U _ => Nat.one_le_iff_ne_zero.mp (hc1 U)
  refine ⟨∏ U ∈ t, c U, Nat.one_le_iff_ne_zero.mpr hne, fun n hn => ?_⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : t => U.1) ?_ fun U => ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hUt⟩, hxU⟩
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c U.2
    have hk1 : 1 ≤ k := by
      refine Nat.one_le_iff_ne_zero.mpr fun hk0 => ?_
      rw [hk0, mul_zero] at hk
      exact hne hk
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hk, mul_comm (c U.1) k]
    exact hc U.1 k hk1 n hn

theorem exists_blowUp_of_isLast_centre {d : ℕ} {X : Scheme.{u}} (hX : ExcellentHypotheses d X)
    (I : X.IdealSheafData) (U₀ : X.Opens)
    (hU₀ : ∀ x, x ∈ U₀ ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support)
    (st : Stage X) (hst : st.IsLast (U₀ : Set X) I) :
    ∃ (c : ℕ) (W : Scheme.{u}) (π : W ⟶ X),
      IsBlowUp (st.J (c • st.lam)) π ∧ (∀ x ∈ U₀, x ∉ (st.J (c • st.lam)).support) ∧
      IsRegularScheme W ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
        ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
          Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
          ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
          ∀ (w' : W) (h : w' ⤳ w),
            (w' ∈ π ⁻¹ᵁ U₀ ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i)))) ∧
      IsEffectiveCartier (inverseImageIdeal I π) := by
  have : CompactSpace X := hX.1
  obtain ⟨c, hc1, hc⟩ := equivariantExcellent_exists_pow_eq st fun U => (hst.1 U).1
  obtain ⟨W, π, hπ⟩ := exists_isBlowUp (st.J (c • st.lam))
  have hc' : ∀ U : X.affineOpens, ∀ n : ℕ, 1 ≤ n →
      (st.affine U).J ((n * c) • (st.affine U).lam) =
        (st.affine U).J (c • (st.affine U).lam) ^ n := fun U n hn => by
    change (st.J ((n * c) • st.lam)).ideal U = (st.J (c • st.lam)).ideal U ^ n
    rw [hc n hn, Scheme.IdealSheafData.ideal_pow]
    rfl
  obtain ⟨hreg, hsnc⟩ := regular_snc_of_charts hπ U₀ fun U g P hP => by
    have := isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
    obtain ⟨h1, h2, h3, h4, h6, h7, -⟩ := hst.1 U
    exact AffineStage.chart_regular_snc (st.affine U) h1 h2 h3 _ h4 h6 (I.ideal U) h7 (hst.2 U)
      (fun x _ => mem_primesIn_iff I U₀ hU₀ U x) c hc1 (hc' U) g.2 P (hP := hP)
  refine ⟨c, W, π, hπ,
    Stage.not_mem_support_of_S4 st U₀ (fun U => (hst.1 U).2.2.2.1) _, hreg, hsnc,
    isEffectiveCartier_of_charts hπ I fun U g P hP => ?_⟩
  have := isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := hst.1 U
  exact AffineStage.chart_principal (st.affine U) h1 h2 h3 _ h4 h6 (I.ideal U) h7 h8 (hst.2 U)
    c hc1 (hc' U) g.2 P (hP := hP)

theorem equivariantPrincipalisation_of_excStageInvariant {k : Type u} [Field k] {d : ℕ}
    (SI : ExcStageInvariant k d) (hstab : ExcellentFiniteTypeStable k) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hX : ExcellentHypotheses d X) (I : X.IdealSheafData)
    (hI : IsNonzeroAtGenericPoints I) :
    ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      PrincipalisationConclusion I J π U ∧ EquivarianceConclusion f I J π := by
  have : Fact (ExcellentFiniteTypeStable k) := ⟨hstab⟩
  let U₀ : X.Opens := ⟨{x | IsRegularLocalRing (X.presheaf.stalk x)} ∩ (I.support : Set X)ᶜ,
    (isOpen_regularLocus_of_isExcellentScheme hX.2.2.1).inter I.support.isClosed.isOpen_compl⟩
  have hU₀ : ∀ x, x ∈ U₀ ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support :=
    fun x => Iff.rfl
  have hyp : StageHypotheses (U₀ : Set X) I :=
    ⟨fun x hx => hx.1, fun x hx => hx.2, fun x hx y hyx => hyx.mem_open U₀.isOpen hx,
      excellent_not_mem_support_of_isNonzeroAtGenericPoints hX I hI⟩
  obtain ⟨st, hst, hstable⟩ := exists_lastStage_stable f SI hX hyp
  obtain ⟨c, W, π, hπ, hJ, hreg, hsnc, hcart⟩ :=
    exists_blowUp_of_isLast_centre hX I U₀ hU₀ st hst
  have hfg : ∀ U : X.affineOpens, ((st.J (c • st.lam)).ideal U).FG := fun U => by
    have := isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
    exact IsNoetherian.noetherian _
  have hle : U₀ ≤ (st.J (c • st.lam)).support.compl := fun x hx => hJ x hx
  refine ⟨st.J (c • st.lam), W, π, U₀, ⟨hπ, fun x hx hxU => hJ x hxU hx,
    isProper_of_isBlowUp hπ hfg, hreg,
    isIso_morphismRestrict_of_le π hle (isIso_restrict_compl_support hπ), hU₀, hsnc, hcart⟩, ?_⟩
  exact (equivarianceConclusion_iff_of_isBlowUp hπ).2
    fun φ hφ hf hIφ => hstable φ hφ hf hIφ (c • st.lam)

theorem hom_toSpec_eq {K : Type u} [CommRing K]
    (hK : ∀ (R : Type u) [CommRing R], Subsingleton (K →+* R)) {X : Scheme.{u}}
    (g g' : X ⟶ Spec (CommRingCat.of K)) : g = g' := by
  apply ext_of_isAffine
  have e : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g'.appTop := by
    ext1
    exact @Subsingleton.elim _ (hK Γ(X, ⊤)) _ _
  exact (cancel_epi _).1 e

theorem subsingleton_ringHom_uLift {K : Type} [CommRing K]
    (hK : ∀ (R : Type u) [CommRing R], Subsingleton (K →+* R)) (R : Type u) [CommRing R] :
    Subsingleton (ULift.{u} K →+* R) := by
  refine ⟨fun a b => ?_⟩
  have h := @Subsingleton.elim _ (hK R) (a.comp (ULift.ringEquiv.symm : K ≃+* ULift.{u} K).toRingHom)
    (b.comp (ULift.ringEquiv.symm : K ≃+* ULift.{u} K).toRingHom)
  ext x
  exact RingHom.congr_fun h x.down

theorem excellentEquivarianceConclusion_of_subsingleton {K : Type u} [Field K]
    (hK : ∀ (R : Type u) [CommRing R], Subsingleton (K →+* R)) {X W : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) {I J : X.IdealSheafData} {π : W ⟶ X}
    (h : EquivarianceConclusion f I J π) : ExcellentEquivarianceConclusion I J π :=
  fun φ hφ hI => h φ hφ (hom_toSpec_eq hK _ _) hI

end LargeCharacteristic.EquivariantExcellent

namespace LargeCharacteristic

theorem equivariantPrincipalisationExcellentLargeCharacteristic :
    EquivariantPrincipalisationExcellentLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := Excellent.exists_excStageInvariant.{u} d
  refine ⟨p₀, fun p hp hle => ?_⟩
  intro _ X hX hpX I hI
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨SI⟩ := hp₀ p hp hle (ULift.{u} (ZMod p))
  obtain ⟨f⟩ := Excellent.baseField_exists_hom hpX
  obtain ⟨J, W, π, U, h, he⟩ :=
    EquivariantExcellent.equivariantPrincipalisation_of_excStageInvariant SI
      (Excellent.excellentFiniteTypeStable_of_charP (p := p) _) f hX I hI
  exact ⟨J, W, π, U, h, EquivariantExcellent.excellentEquivarianceConclusion_of_subsingleton
    (EquivariantExcellent.subsingleton_ringHom_uLift fun R _ => inferInstance) f he⟩

theorem equivariantPrincipalisationExcellentRational :
    EquivariantPrincipalisationExcellentRational.{u} := by
  intro d X hX hQ I hI
  have : CharP (ULift.{u} ℚ) 0 := inferInstance
  have : CharZero (ULift.{u} ℚ) := CharP.charP_to_charZero _
  obtain ⟨SI⟩ := CharZero.nonempty_excStageInvariant.{u} d (ULift.{u} ℚ)
  obtain ⟨f⟩ := CharZero.exists_toSpecRationals X hQ
  obtain ⟨J, W, π, U, h, he⟩ :=
    EquivariantExcellent.equivariantPrincipalisation_of_excStageInvariant SI
      CharZero.excellentFiniteTypeStable f hX I hI
  exact ⟨J, W, π, U, h, EquivariantExcellent.excellentEquivarianceConclusion_of_subsingleton
    (EquivariantExcellent.subsingleton_ringHom_uLift fun R _ => inferInstance) f he⟩

end LargeCharacteristic

end
