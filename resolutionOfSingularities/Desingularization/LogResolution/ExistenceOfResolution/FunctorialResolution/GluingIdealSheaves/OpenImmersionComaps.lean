import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OpenImmersionComaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

open Scheme.IdealSheafData in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.comap_ker_of_isOpenImmersion {X Y U : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (g : U ⟶ Y)
    [IsOpenImmersion g] : f.ker.comap g = (pullback.fst g f).ker := by
  refine Scheme.IdealSheafData.ext (funext fun W => ?_)
  rw [ideal_comap_of_isOpenImmersion,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f (pullback.fst g f) (pullback.snd g f) g
      (IsPullback.of_hasPullback g f) W]

open Scheme.IdealSheafData in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.le_comap_map_of_pullback_eq {X₁ X₂ Y : Scheme.{u}} (c₁ : X₁ ⟶ Y) [QuasiCompact c₁] (c₂ : X₂ ⟶ Y) [IsOpenImmersion c₂]
    (I₁ : X₁.IdealSheafData) (I₂ : X₂.IdealSheafData)
    (h : I₁.comap (pullback.fst c₁ c₂) = I₂.comap (pullback.snd c₁ c₂)) :
    I₂ ≤ (I₁.map c₁).comap c₂ := by
  have hm : I₁.map c₁ = (I₁.subschemeι ≫ c₁).ker := rfl
  rw [hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.comap_ker_of_isOpenImmersion]
  let f := I₁.subschemeι ≫ c₁
  let g : pullback c₂ f ⟶ pullback c₁ c₂ :=
    pullback.lift (pullback.snd c₂ f ≫ I₁.subschemeι) (pullback.fst c₂ f)
      (by rw [Category.assoc]; exact pullback.condition.symm)
  let e : pullback c₂ f ⟶ (I₁.comap (pullback.fst c₁ c₂)).subscheme :=
    pullback.lift g (pullback.snd c₂ f) (by simp only [g]; exact pullback.lift_fst _ _ _) ≫ (I₁.comapIso _).inv
  have he : e ≫ (I₁.comap (pullback.fst c₁ c₂)).subschemeι ≫ pullback.snd c₁ c₂ = pullback.fst c₂ f := by
    simp only [e, g, Category.assoc, comapIso_inv_subschemeι_assoc, pullback.lift_fst_assoc, pullback.lift_snd]
  change I₂ ≤ (pullback.fst c₂ f).ker
  rw [← he]
  refine le_trans ?_ (Scheme.Hom.le_ker_comp _ _)
  change I₂ ≤ (I₁.comap (pullback.fst c₁ c₂)).map (pullback.snd c₁ c₂)
  rw [h]
  exact le_map_comap _ _

open Scheme.IdealSheafData in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.comap_iInf_of_isOpenImmersion {Y U : Scheme.{u}} {ι : Type*} [Finite ι] (I : ι → Y.IdealSheafData)
    (g : U ⟶ Y) [IsOpenImmersion g] : (⨅ i, I i).comap g = ⨅ i, (I i).comap g := by
  refine Scheme.IdealSheafData.ext (funext fun W => ?_)
  simp only [ideal_comap_of_isOpenImmersion, ideal_iInf, iInf_apply, Ideal.comap_iInf]

open Scheme.IdealSheafData in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.le_of_le_locally {X : Scheme.{u}} {J J' : X.IdealSheafData}
    (H : ∀ x : X, ∃ (T : Scheme.{u}) (h : T ⟶ X), IsOpenImmersion h ∧ x ∈ Set.range h.base ∧
      J.comap h ≤ J'.comap h) : J ≤ J' := by
  choose T h hh hx hle using H
  have hW : ∀ x, ∃ W : (T x).affineOpens, x ∈ (h x).base '' (W.1 : Set (T x)) := by
    intro x
    obtain ⟨t, ht⟩ := hx x
    obtain ⟨_, ⟨W, hW, rfl⟩, htW, -⟩ :=
      (T x).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
    exact ⟨⟨W, hW⟩, t, htW, ht⟩
  choose W hxW using hW
  have : ∀ x, IsOpenImmersion (h x) := hh
  refine le_of_iSup_eq_top (fun x => ⟨(h x) ''ᵁ (W x).1, (W x).2.image_of_isOpenImmersion _⟩) ?_ ?_
  · refine top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, ?_⟩
    exact hxW x
  · intro x
    have key := hle x (W x)
    rw [ideal_comap_of_isOpenImmersion, ideal_comap_of_isOpenImmersion] at key
    exact (Ideal.comap_le_comap_iff_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((h x).appIso (W x)).inv).2 _ _).mp key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.integrallyClosedIdeal_comap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {I : Ideal S}
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (I.comap φ) := by
  rintro f ⟨n, c, hn, hc, he⟩
  refine Ideal.mem_comap.mpr (hI (φ f) ⟨n, fun i => φ (c i), hn, fun i => ?_, ?_⟩)
  · exact Ideal.le_comap_pow (f := φ) (K := I) i (hc i)
  · have := congrArg φ he
    simpa [map_add, map_sum, map_mul, map_pow] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.integrallyClosedIdeal_iInf {R : Type u} [CommRing R] {ι : Sort*} (I : ι → Ideal R)
    (hI : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (I i)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (⨅ i, I i) := by
  rintro f ⟨n, c, hn, hc, he⟩
  refine Ideal.mem_iInf.mpr fun i => hI i f ⟨n, c, hn, fun k => ?_, he⟩
  exact Ideal.pow_right_mono (iInf_le I i) k (hc k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.comap_eq_top_of_disjoint_support {X Y : Scheme.{u}} (I : Y.IdealSheafData) (h : X ⟶ Y)
    (H : ∀ x : X, h.base x ∉ (I.support : Set Y)) : I.comap h = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simpa [Scheme.IdealSheafData.support_comap] using H x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OpenImmersionComaps
