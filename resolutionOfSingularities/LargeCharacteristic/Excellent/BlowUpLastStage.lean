import LargeCharacteristic.Excellent.LocalOnSpec
import LargeCharacteristic.BlowUp.LastStage

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace LargeCharacteristic

namespace Excellent

open BlowUp

theorem excellent_not_mem_support_of_isNonzeroAtGenericPoints {d : ℕ} {X : Scheme.{u}}
    (hX : ExcellentHypotheses d X) (I : X.IdealSheafData) (hI : IsNonzeroAtGenericPoints I) :
    ∀ x : X, (∀ y : X, y ⤳ x → y = x) → x ∉ I.support := by
  intro x hx hsupp
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hZc : IsClosed (irreducibleComponent x) := isClosed_of_mem_irreducibleComponents _ hZ
  have hg := hZ.1.isGenericPoint_genericPoint_closure
  rw [hZc.closure_eq] at hg
  have hηx : hZ.1.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hg.def]
    exact mem_irreducibleComponent
  have heq := hx _ hηx
  have hcl : closure {x} ∈ irreducibleComponents X := by
    rw [← heq, hg.def]
    exact hZ
  obtain ⟨V, hxV, hne⟩ := hI x hcl
  have : IsReduced X := hX.2.1
  have hF := isField_stalk_of_closure_mem_irreducibleComponents (X := X) x hcl
  let := hF.toField
  have htop : Ideal.map (X.presheaf.germ V x hxV).hom (I.ideal V) = ⊤ :=
    (Ideal.eq_bot_or_top _).resolve_left hne
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxV, Scheme.mem_zeroLocus_iff] at hsupp
  have hle : Ideal.map (X.presheaf.germ V x hxV).hom (I.ideal V) ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hsupp s hs ((Scheme.mem_basicOpen X s x hxV).mpr hu)
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))

private theorem blowUpLastStage_exists_pow_eq {X : Scheme.{u}} [CompactSpace X] (st : Stage X)
    (hS1 : ∀ U, (st.affine U).S1) :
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

theorem exists_blowUp_of_isLast_excellent {d : ℕ} {X : Scheme.{u}}
    (hX : ExcellentHypotheses d X) (I : X.IdealSheafData) (U₀ : X.Opens)
    (hU₀ : ∀ x, x ∈ U₀ ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support)
    (st : Stage X) (hst : st.IsLast (U₀ : Set X) I) :
    ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
      IsBlowUp J π ∧ (∀ x ∈ U₀, x ∉ J.support) ∧ IsRegularScheme W ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
        ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
          Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
          ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
          ∀ (w' : W) (h : w' ⤳ w),
            (w' ∈ π ⁻¹ᵁ U₀ ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i)))) ∧
      IsEffectiveCartier (inverseImageIdeal I π) := by
  have : CompactSpace X := hX.1
  obtain ⟨c, hc1, hc⟩ := blowUpLastStage_exists_pow_eq st fun U => (hst.1 U).1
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
  refine ⟨st.J (c • st.lam), W, π, hπ,
    Stage.not_mem_support_of_S4 st U₀ (fun U => (hst.1 U).2.2.2.1) _, hreg, hsnc,
    isEffectiveCartier_of_charts hπ I fun U g P hP => ?_⟩
  have := isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := hst.1 U
  exact AffineStage.chart_principal (st.affine U) h1 h2 h3 _ h4 h6 (I.ideal U) h7 h8 (hst.2 U)
    c hc1 (hc' U) g.2 P (hP := hP)

end Excellent

end LargeCharacteristic

end
