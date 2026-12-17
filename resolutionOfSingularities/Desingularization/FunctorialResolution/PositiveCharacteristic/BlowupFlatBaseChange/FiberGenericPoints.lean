import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.FlatPullbackGenericPoints.MinimalPrimes
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Mathlib.AlgebraicGeometry.Fiber
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.FiberGenericPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.isLocallyPrincipal_comap_of_flat {B T : Scheme.{u}} (I : B.IdealSheafData) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I)
    (t : T ⟶ B) [Flat t] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap t) := by
  have hb : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (𝟙 B) I := by
    refine ⟨by rw [Scheme.IdealSheafData.comap_id]; exact hI,
      fun W g _ => ⟨g, by simp, fun h hh => by simpa using hh⟩⟩
  have hflat := _root_.Desingularization.FunctorialResolution.isBlowup_pullback_of_flat B T B (𝟙 B) I t hb
  have hpb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((I.comap t).comap (pullback.snd (𝟙 B) t)) := hflat.1
  have hiso := _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_iso hpb (asIso (pullback.snd (𝟙 B) t)).symm
  have heq : ((I.comap t).comap (pullback.snd (𝟙 B) t)).comap
      (asIso (pullback.snd (𝟙 B) t)).symm.hom = I.comap t := by
    rw [← Scheme.IdealSheafData.comap_comp]
    simp [Scheme.IdealSheafData.comap_id]
  rw [← heq]
  exact hiso

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.exists_generic_point_in_fiber {X X' : Scheme.{u}} (f : X' ⟶ X) [Flat f] (ζ : X') :
    ∃ x : X', x ⤳ ζ ∧ f x = f ζ ∧ ∀ x' : X', f x' = f ζ → x' ⤳ x → x' = x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f ζ)) isOpen_univ
  replace hU : IsAffineOpen U := hU
  obtain ⟨_, ⟨V, hV, rfl⟩, hζV, hVU⟩ := X'.isBasis_affineOpens.exists_subset_of_mem_open
    (show ζ ∈ ((f ⁻¹ᵁ U : X'.Opens) : Set X') from hξU) (f ⁻¹ᵁ U).isOpen
  replace hV : IsAffineOpen V := hV
  replace hVU : V ≤ f ⁻¹ᵁ U := hVU
  have hζr : ζ ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hζV
  obtain ⟨Qζ, hQζ⟩ := hζr
  subst hQζ
  have hc : Qζ.asIdeal.comap (f.appLE U V hVU).hom =
      (hU.primeIdealOf ⟨f (hV.fromSpec Qζ), hξU⟩).asIdeal :=
    (_root_.Desingularization.FunctorialResolution.FlatPullbackGenericPoints.fromSpec_eq_iff hU hξU _).mp (_root_.Desingularization.FunctorialResolution.FlatPullbackGenericPoints.map_fromSpec f hU hV hVU Qζ).symm
  have hle : (hU.primeIdealOf ⟨f (hV.fromSpec Qζ), hξU⟩).asIdeal.map (f.appLE U V hVU).hom ≤
      Qζ.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr hc.ge
  have : Qζ.asIdeal.IsPrime := Qζ.isPrime
  obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le hle
  have : Q.IsPrime := hQ.1.1
  obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.FlatPullbackGenericPoints.generic_of_mem_minimalPrimes f hU hξU hV hVU Q hQ
  refine ⟨hV.fromSpec (PrimeSpectrum.mk Q inferInstance), ?_, h1, h2⟩
  have hsp : (PrimeSpectrum.mk Q inferInstance : PrimeSpectrum Γ(X', V)) ⤳ Qζ :=
    (PrimeSpectrum.le_iff_specializes _ _).mp hQle
  exact hsp.map hV.fromSpec.base.hom.continuous

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.exists_generization_lift_in_fiber {P A B S : Scheme.{u}} {q : P ⟶ B} {a : P ⟶ A} {f : B ⟶ S} {g : A ⟶ S}
    (h : IsPullback q a f g) (w : P) (x : B) (hx : x ⤳ q w) (hfx : f x = f (q w)) :
    ∃ w' : P, w' ⤳ w ∧ a w' = a w ∧ q w' = x := by
  have hP := isPullback_fiberToSpecResidueField_of_isPullback h (a w)
  let φ : a.fiber (a w) ⟶ f.fiber (g (a w)) := pullback.map a (A.fromSpecResidueField (a w)) f
    (S.fromSpecResidueField (g (a w))) q (Spec.map (g.residueFieldMap (a w))) g h.w.symm
    (g.SpecMap_residueFieldMap_fromSpecResidueField (a w)).symm
  have hφι : φ ≫ f.fiberι (g (a w)) = a.fiberι (a w) ≫ q := pullback.lift_fst _ _ _
  have : Flat (Spec.map (g.residueFieldMap (a w))) := by
    rw [Flat.SpecMap_iff]
    let := (g.residueFieldMap (a w)).hom.toAlgebra
    exact (inferInstance : Module.Flat (S.residueField (g (a w))) (A.residueField (a w)))
  have hφ : Flat φ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hP.flip this
  have hfw : f (q w) = g (a w) := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  let wf := a.asFiber w
  let xf : f.fiber (g (a w)) :=
    (f.fiberHomeo (g (a w))).symm ⟨x, by rw [Set.mem_preimage, hfx, hfw]; rfl⟩
  have hxf : f.fiberι _ xf = x := f.fiberι_fiberHomeo_symm _ _
  have hφwf : f.fiberι _ (φ wf) = q w := by
    rw [← Scheme.Hom.comp_apply, hφι, Scheme.Hom.comp_apply, Scheme.Hom.fiberι_asFiber]
  have hsp : xf ⤳ φ wf := by
    rw [← (f.fiberι (g (a w))).isEmbedding.isInducing.specializes_iff, hxf, hφwf]
    exact hx
  obtain ⟨wf', hsp', hφ'⟩ := Flat.generalizingMap φ hsp
  refine ⟨a.fiberι _ wf', ?_, ?_, ?_⟩
  · exact (hsp'.map (a.fiberι (a w)).base.hom.continuous).trans
      (specializes_of_eq (Scheme.Hom.fiberι_asFiber a w))
  · have hmem : a.fiberι (a w) wf' ∈ a ⁻¹' {a w} := by
      rw [← Scheme.Hom.range_fiberι]; exact ⟨_, rfl⟩
    exact hmem
  · rw [← Scheme.Hom.comp_apply, ← hφι, Scheme.Hom.comp_apply, hφ', hxf]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupFlatBaseChange.FiberGenericPoints
