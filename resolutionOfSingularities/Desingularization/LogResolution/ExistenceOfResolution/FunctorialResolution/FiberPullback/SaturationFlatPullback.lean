import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationExistence
import Mathlib.RingTheory.Flat.EquationalCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SaturationFlatPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.saturation_map_flat {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.Flat) (A : Ideal R) (t : R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal A t).map φ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal (A.map φ) (φ t) := by
  letI := φ.toAlgebra
  haveI : Module.Flat R S := hφ
  have hsm : ∀ (r : R) (s : S), r • s = φ r * s := fun r s => Algebra.smul_def r s
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    rintro g ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_pow, ← map_mul]
    exact Ideal.mem_map_of_mem _ hk
  · rintro b ⟨k, hk⟩
    obtain ⟨n, c, x, hsum⟩ := Submodule.mem_span_set'.1 (show φ t ^ k * b ∈ Ideal.span (φ '' A) from hk)
    choose a ha hax using fun i => (x i).2
    let f : Option (Fin n) → R := fun o => o.elim (t ^ k) (fun i => -a i)
    let xs : Option (Fin n) → S := fun o => o.elim b c
    have hrel : ∑ o, f o • xs o = 0 := by
      rw [Fintype.sum_option]
      simp only [f, xs, Option.elim, hsm, map_neg, map_pow, neg_mul]
      rw [Finset.sum_neg_distrib, ← hsum]
      simp only [smul_eq_mul, hax]
      rw [add_neg_eq_zero]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    obtain ⟨m, aa, y, hx, hz⟩ :=
      Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S) (f := f) (x := xs) hrel
    have hb : b = ∑ j, aa none j • y j := hx none
    rw [hb]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [hsm]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ⟨k, ?_⟩)
    have hzj := hz j
    rw [Fintype.sum_option] at hzj
    simp only [f, Option.elim, neg_mul, Finset.sum_neg_distrib] at hzj
    have : t ^ k * aa none j = ∑ i, a i * aa (some i) j := by linear_combination hzj
    rw [this]
    exact Ideal.sum_mem _ fun i _ => A.mul_mem_right _ (ha i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.saturation_commutes_with_flat_pullback : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SaturationCommutesWithFlatPullback.{u} := by
  intro X Y g hg A J t hJ
  obtain ⟨J', hJ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationSheafExists Y (A.comap g) (g.appTop t)
  suffices h : J.comap g = J' by
    intro W b
    rw [h]
    exact hJ' W b
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun W : {W : Y.affineOpens // ∃ U : X.affineOpens, (W : Y.Opens) ≤ g ⁻¹ᵁ (U : X.Opens)} => W.1) ?_ ?_
  · refine TopologicalSpace.Opens.ext ?_
    simp only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top,
      Set.eq_univ_iff_forall, Set.mem_iUnion]
    intro x
    obtain ⟨W, hxW⟩ := _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem (g.base x)
    obtain ⟨V, hxV, hVW⟩ :
        ∃ V : Y.affineOpens, x ∈ (V : Y.Opens) ∧ (V : Y.Opens) ≤ g ⁻¹ᵁ (W : X.Opens) :=
      _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem_le hxW
    exact ⟨⟨V, W, hVW⟩, hxV⟩
  · rintro ⟨V, U, hVU⟩
    have hsatU : J.ideal U = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal (A.ideal U) (X.presheaf.map (homOfLE le_top).op t) :=
      Ideal.ext fun a => hJ U a
    have hsatV : J'.ideal V =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal ((A.comap g).ideal V) (Y.presheaf.map (homOfLE le_top).op (g.appTop t)) :=
      Ideal.ext fun b => hJ' V b
    have hfl : (g.appLE U V hVU).hom.Flat := HasRingHomProperty.appLE (P := @Flat) g hg U V hVU
    have hnat : (g.appLE U V hVU).hom (X.presheaf.map (homOfLE le_top).op t) =
        Y.presheaf.map (homOfLE le_top).op (g.appTop t) := by
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      rfl
    show (J.comap g).ideal V = J'.ideal V
    rw [hsatV, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J g U V hVU, hsatU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.saturation_map_flat _ hfl,
      ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE A g U V hVU, hnat]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SaturationFlatPullback
