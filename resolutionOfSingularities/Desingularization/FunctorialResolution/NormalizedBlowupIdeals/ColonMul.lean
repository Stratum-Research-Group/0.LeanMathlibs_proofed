import Desingularization.FunctorialResolution.NormalizedBlowupIdeals.IntegralClosurePowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupIdeals

private lemma germ_mem_nonZeroDivisors_of_mem {X : Scheme.{u}} (U : X.affineOpens) (x : X)
    (hx : x ∈ U.1) {f : Γ(X, U.1)} (hf : f ∈ nonZeroDivisors Γ(X, U.1)) :
    X.presheaf.germ U.1 x hx f ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  letI : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U.1)
  haveI := U.2.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.nonZeroDivisors_le_comap (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) hf

private lemma map_germ_ideal_eq {X : Scheme.{u}} (I : X.IdealSheafData) {U V : X.affineOpens}
    (x : X) (hU : x ∈ U.1) (hV : x ∈ V.1) :
    (I.ideal U).map (X.presheaf.germ U.1 x hU).hom =
      (I.ideal V).map (X.presheaf.germ V.1 x hV).hom := by
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hU, hV⟩
  let W : X.affineOpens := X.affineBasicOpen f
  have hWU : W ≤ U := X.basicOpen_le f
  have hWV : W ≤ V := by
    show X.basicOpen f ≤ V.1
    rw [hfg]
    exact X.basicOpen_le g
  have hxW : x ∈ W.1 := hxf
  rw [← X.presheaf.germ_res (homOfLE hWU) x hxW, ← X.presheaf.germ_res (homOfLE hWV) x hxW,
    CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.map_map, ← Ideal.map_map]
  exact (congrArg _ (I.map_ideal hWU)).trans (congrArg _ (I.map_ideal hWV)).symm

theorem colon_mul_eq {X : Scheme.{u}} {L KK : X.IdealSheafData} (hL : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L)
    (V : X.affineOpens) :
    (L.ideal V * KK.ideal V).colon (L.ideal V : Set Γ(X, V.1)) = KK.ideal V := by
  apply le_antisymm
  · intro a ha
    rw [Submodule.mem_colon] at ha
    rw [V.2.mem_ideal_iff]
    intro x hxV
    obtain ⟨U, f, hxU, hf, hLU⟩ := hL x
    have hLx : (L.ideal V).map (X.presheaf.germ V.1 x hxV).hom =
        Ideal.span {X.presheaf.germ U.1 x hxU f} := by
      rw [map_germ_ideal_eq L x hxV hxU, hLU, Ideal.map_span, Set.image_singleton]
    have hle : Ideal.span {a} * L.ideal V ≤ L.ideal V * KK.ideal V := by
      rw [Ideal.span_singleton_mul_le_iff]
      intro z hz
      exact ha z hz
    have hmem : X.presheaf.germ V.1 x hxV a * X.presheaf.germ U.1 x hxU f ∈
        (L.ideal V * KK.ideal V).map (X.presheaf.germ V.1 x hxV).hom := by
      have hmap := Ideal.map_mono (f := (X.presheaf.germ V.1 x hxV).hom) hle
      rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hLx] at hmap
      exact hmap (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mem_span_singleton_self _))
    rw [Ideal.map_mul, hLx, Ideal.mem_span_singleton_mul] at hmem
    obtain ⟨k, hk, hk'⟩ := hmem
    have hnzd := germ_mem_nonZeroDivisors_of_mem U x hxU hf
    have hak : X.presheaf.germ V.1 x hxV a = k := by
      rw [← mul_cancel_right_mem_nonZeroDivisors hnzd, ← hk', mul_comm]
    rw [hak]
    exact hk
  · intro a ha
    rw [Submodule.mem_colon]
    intro s hs
    rw [smul_eq_mul, mul_comm a s]
    exact Ideal.mul_mem_mul hs ha

end Desingularization.FunctorialResolution.NormalizedBlowupIdeals
