import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.germ_ne_zero_of_mem_nonZeroDivisors {X : Scheme.{u}} (V : X.affineOpens) {e : Γ(X, V.1)}
    (he : e ∈ nonZeroDivisors Γ(X, V.1)) (y : X) (hy : y ∈ V.1) :
    X.presheaf.germ V.1 y hy e ≠ 0 := by
  intro h0
  have hloc := V.2.isLocalization_stalk ⟨y, hy⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : V.1)
  have h' : algebraMap Γ(X, V.1) (X.presheaf.stalk y) e = 0 := h0
  obtain ⟨⟨m, hm⟩, hme⟩ := (IsLocalization.map_eq_zero_iff
    (V.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl _ e).1 h'
  exact hm (by rw [mem_nonZeroDivisors_iff_right.mp he m hme]; exact Ideal.zero_mem _)

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]
    (x : X) (hx : x ∈ f ⁻¹ᵁ U) : Function.Injective (f.stalkMap x).hom := by
  have h1 : IsIso ((f ∣_ U).stalkMap (⟨x, hx⟩ : (f ⁻¹ᵁ U : X.Opens))) := inferInstance
  have h2 : IsIso (f.stalkMap x) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap f U ⟨x, hx⟩)).1 h1
  exact (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.injective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense {S T : Scheme.{u}} (f : T ⟶ S) {E : S.IdealSheafData} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor E)
    (hdom : ∀ t : T, IsDomain (T.presheaf.stalk t))
    (hinj : Dense {t : T | Function.Injective (f.stalkMap t).hom}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (E.comap f) := by
  intro x
  obtain ⟨V, e, hxV, he, hEV⟩ := hE (f x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V.1 from hxV) (f ⁻¹ᵁ V.1).2
  replace hUV : U ≤ f ⁻¹ᵁ V.1 := hUV
  refine ⟨⟨U, hU⟩, f.appLE V.1 U hUV e, hxU, ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro g hg
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.eq_zero_of_germ_eq_zero U g (fun y hy => ?_)
    have hmul := congrArg (T.presheaf.germ U y hy) hg
    rw [map_mul, map_zero] at hmul
    rcases mul_eq_zero.1 hmul with h | h
    · exact h
    · exfalso
      obtain ⟨W, hyW, iU, iV, hW0⟩ := T.presheaf.germ_eq y hy hy (f.appLE V.1 U hUV e) 0 (by rw [h, map_zero])
      obtain ⟨t, htW, htinj⟩ := hinj.inter_open_nonempty (W : Set T) W.2 ⟨y, hyW⟩
      have htU : t ∈ U := iU.le htW
      have h1 : T.presheaf.germ U t htU (f.appLE V.1 U hUV e) = 0 := by
        rw [← TopCat.Presheaf.germ_res_apply T.presheaf iU t htW, hW0, map_zero, map_zero]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.germ_appLE] at h1
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.germ_ne_zero_of_mem_nonZeroDivisors V he (f t) (hUV htU) (htinj (by rw [h1, map_zero]))
  · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE E f V ⟨U, hU⟩ hUV, hEV, Ideal.map_span,
      Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap π) := by
  obtain ⟨B, b, ν, hb, rfl, -, hN, U, -, hiso, hpre⟩ := h
  rw [Scheme.IdealSheafData.comap_comp]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense ν hb.1 (fun t => (hN t).1)
    (hpre.mono fun t ht => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict ν U t ht)

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
