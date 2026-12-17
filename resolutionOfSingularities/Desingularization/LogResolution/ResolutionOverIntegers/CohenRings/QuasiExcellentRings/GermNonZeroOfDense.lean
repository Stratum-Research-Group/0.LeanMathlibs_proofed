import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.SigmaDescStalkInjective
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

theorem exists_mem_ideal_germ_ne_zero_of_dense {Y : Scheme.{u}} [IsNoetherian Y] (cc : Y.IdealSheafData) (V : Y.Opens)
    (hVd : Dense (V : Set Y)) (hcc : ∀ z ∈ V, z ∉ cc.support) (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1) :
    ∃ t₀ ∈ cc.ideal U, Y.presheaf.germ U.1 y hy t₀ ≠ 0 := by
  classical
  by_contra hall
  push_neg at hall
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hy⟩ : U.1)
  have hlocY := U.2.isLocalization_stalk ⟨y, hy⟩
  have key : ∀ g ∈ cc.ideal U, ∃ s ∉ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal, s * g = 0 := by
    intro g hg
    obtain ⟨⟨s, hs⟩, e⟩ := (IsLocalization.map_eq_zero_iff
      (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y) g).1 (hall g hg)
    exact ⟨s, hs, e⟩
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (cc.ideal U) : (cc.ideal U).FG)
  choose! sg hsg hsg0 using fun g (hg : g ∈ (S : Set Γ(Y, U.1))) =>
    key g (hS ▸ Ideal.subset_span hg)
  let s := ∏ g ∈ S, sg g
  have hs : s ∉ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro h
    obtain ⟨g, hgS, hg⟩ := (Ideal.IsPrime.prod_mem_iff (p := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal)).1 h
    exact hsg g hgS hg
  have hsI : ∀ g ∈ cc.ideal U, s * g = 0 := by
    intro g hg
    rw [← hS] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · intro g hgS
      show (∏ g ∈ S, sg g) * g = 0
      rw [← Finset.prod_erase_mul S sg hgS, mul_assoc, hsg0 g hgS, mul_zero]
    · exact mul_zero s
    · intro a b _ _ ha hb
      rw [mul_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [smul_eq_mul, mul_left_comm, ha, mul_zero]
  have hys : y ∈ Y.basicOpen s := (mem_basicOpen_iff_not_mem_primeIdealOf U y hy s).2 hs
  obtain ⟨z, hzs, hzV⟩ := hVd.inter_open_nonempty _ (Y.basicOpen s).isOpen ⟨y, hys⟩
  apply hcc z hzV
  have hzU : z ∈ U.1 := Y.basicOpen_le s hzs
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hzU, Scheme.mem_zeroLocus_iff]
  intro g hg hzg
  have h1 : z ∈ Y.basicOpen (s * g) := by
    rw [Scheme.basicOpen_mul]
    exact ⟨hzs, hzg⟩
  rw [hsI g hg, Scheme.basicOpen_zero] at h1
  simp at h1

theorem germ_eq_zero_of_mul_eq_zero {ι : Type u} {Y : Scheme.{u}} {X : ι → Scheme.{u}} [∀ i, IsIntegral (X i)]
    (ν : ∀ i, X i ⟶ Y) (V : Y.Opens) (hVpd : Dense (SetLike.coe (Sigma.desc ν ⁻¹ᵁ V)))
    (hVi : IsIso ((Sigma.desc ν) ∣_ V)) (U : Y.affineOpens) (x : ↑(∐ X : Scheme.{u}))
    (hx : x ∈ Sigma.desc ν ⁻¹ᵁ U.1) [IsDomain (Y.presheaf.stalk ((Sigma.desc ν).base x))]
    (t : Γ(Y, U.1)) (ht : Y.presheaf.germ U.1 _ hx t ≠ 0) (c : Γ(∐ X, Sigma.desc ν ⁻¹ᵁ U.1))
    (hc : ((Sigma.desc ν).app U.1).hom t * c = 0) :
    (∐ X).presheaf.germ _ x hx c = 0 := by
  have hinjx := stalkMap_sigmaDesc_injective ν V hVpd hVi U x hx
  obtain ⟨⟨j, x'⟩, hxe⟩ := (sigmaMk X).surjective x
  rw [sigmaMk_mk] at hxe
  have hdomN : IsDomain ((∐ X).presheaf.stalk x) := by
    subst hxe
    exact Function.Injective.isDomain ((Sigma.ι X j).stalkMap x').hom
      (ConcreteCategory.bijective_of_isIso ((Sigma.ι X j).stalkMap x')).1
  have h1 : (∐ X).presheaf.germ _ x hx (((Sigma.desc ν).app U.1).hom t) *
      (∐ X).presheaf.germ _ x hx c = 0 := by
    rw [← map_mul, hc, map_zero]
  have h2 : (∐ X).presheaf.germ _ x hx (((Sigma.desc ν).app U.1).hom t) ≠ 0 := by
    have e := Scheme.Hom.germ_stalkMap_apply (Sigma.desc ν) U.1 x hx t
    intro h
    exact ht (hinjx ((e.trans h).trans (map_zero _).symm))
  exact (mul_eq_zero.1 h1).resolve_left h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization
