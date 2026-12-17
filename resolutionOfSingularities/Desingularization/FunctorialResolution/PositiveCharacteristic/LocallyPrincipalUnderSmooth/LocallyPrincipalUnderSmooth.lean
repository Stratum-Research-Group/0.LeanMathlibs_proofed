import Desingularization.FunctorialResolution.FlatPrincipalDescent.PrincipalGenerators
import Desingularization.HironakaResolution.Schemes.IdealSheafData
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.LocallyPrincipalUnderSmooth
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.IsLocallyPrincipalAt (X : Scheme.{u}) (I : X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.mem_basicOpen_iff_not_mem_primeIdealOf {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) (y : X) (hy : y ∈ V)
    (c : Γ(X, V)) : y ∈ X.basicOpen c ↔ c ∉ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have h1 : hV.fromSpec (hV.primeIdealOf ⟨y, hy⟩) = y := hV.fromSpec_primeIdealOf ⟨y, hy⟩
  conv_lhs => rw [← h1]
  change _ ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen c ↔ _
  rw [hV.fromSpec_preimage_basicOpen]
  exact Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.algebraMap_mem_nonZeroDivisors_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] (g : R)
    (hg : g ∈ nonZeroDivisors R) : algebraMap R S g ∈ nonZeroDivisors S := by
  have hreg : IsSMulRegular S g := Module.Flat.isSMulRegular_of_nonZeroDivisors hg
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply (isSMulRegular_iff_right_eq_zero_of_smul.mp hreg) x
  rw [Algebra.smul_def, mul_comm]; exact hx

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.isLocallyPrincipalAt_comap_of_flat {X W : Scheme.{u}} (f : W ⟶ X) [Flat f] (I : X.IdealSheafData) (w : W) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.IsLocallyPrincipalAt X I (f w) → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.IsLocallyPrincipalAt W (I.comap f) w := by
  rintro ⟨U, g, hxU, hg, hIU⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, hVU⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ f ⁻¹ᵁ U.1 from hxU) (f ⁻¹ᵁ U.1).2
  have e : V ≤ f ⁻¹ᵁ U.1 := hVU
  have hfl : (f.appLE U.1 V e).hom.Flat := HasRingHomProperty.appLE (P := @Flat) f inferInstance U ⟨V, hV⟩ e
  let _ : Algebra Γ(X, U.1) Γ(W, V) := (f.appLE U.1 V e).hom.toAlgebra
  have : Module.Flat Γ(X, U.1) Γ(W, V) := hfl
  refine ⟨⟨V, hV⟩, f.appLE U.1 V e g, hwV, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.algebraMap_mem_nonZeroDivisors_of_flat g hg, ?_⟩
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f U ⟨V, hV⟩ e, hIU, Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.isLocallyPrincipalAt_of_comap_smooth {X W : Scheme.{u}} (f : W ⟶ X) [Smooth f] (I : X.IdealSheafData) (w : W) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.IsLocallyPrincipalAt W (I.comap f) w → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.IsLocallyPrincipalAt X I (f w) := by
  rintro ⟨V0, g0, hwV0, hg0, hIV0⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f w)) isOpen_univ
  obtain ⟨s, hsle, hws⟩ := V0.2.exists_basicOpen_le (V := V0.1 ⊓ f ⁻¹ᵁ U) ⟨w, ⟨hwV0, hxU⟩⟩ hwV0
  set V := W.basicOpen s with hVdef
  have hV : IsAffineOpen V := V0.2.basicOpen s
  have e : V ≤ f ⁻¹ᵁ U := hsle.trans inf_le_right
  let _ : Algebra Γ(W, V0.1) Γ(W, V) := (W.presheaf.map (homOfLE (W.basicOpen_le s)).op).hom.toAlgebra
  have := V0.2.isLocalization_basicOpen s
  set g : Γ(W, V) := algebraMap Γ(W, V0.1) Γ(W, V) g0 with hgdef
  have hIV : (I.comap f).ideal (W.affineBasicOpen s) = Ideal.span {g} := by
    rw [← (I.comap f).map_ideal_basicOpen V0 s, hIV0, Ideal.map_span, Set.image_singleton]
    rfl
  have hg : g ∈ nonZeroDivisors Γ(W, V) := by
    have hreg : IsSMulRegular Γ(W, V0.1) g0 := Module.Flat.isSMulRegular_of_nonZeroDivisors hg0
    have hregV := hreg.of_isLocalization Γ(W, V) (Submonoid.powers s)
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply (isSMulRegular_iff_right_eq_zero_of_smul.mp hregV) x
    rw [smul_eq_mul, mul_comm]; exact hx
  have hfl : (f.appLE U V e).hom.Flat := HasRingHomProperty.appLE (P := @Flat) f inferInstance ⟨U, hU⟩ ⟨V, hV⟩ e
  let _ : Algebra Γ(X, U) Γ(W, V) := (f.appLE U V e).hom.toAlgebra
  have : Module.Flat Γ(X, U) Γ(W, V) := hfl
  have hJ : (I.ideal ⟨U, hU⟩).map (algebraMap Γ(X, U) Γ(W, V)) = Ideal.span {g} := by
    rw [← hIV, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨U, hU⟩ (W.affineBasicOpen s) e]
    rfl
  have hwV : w ∈ V := hws
  obtain ⟨j, hj, c, hcQ, hjc⟩ := _root_.Desingularization.FunctorialResolution.FlatPrincipalDescent.exists_mem_eq_mul_generator (algebraMap Γ(X, U) Γ(W, V)) _ g hg hJ
    (hV.primeIdealOf ⟨w, hwV⟩).asIdeal
  have hopen : IsOpenMap f := isOpenMap_of_generalizingMap f (Flat.generalizingMap f)
  let O : X.Opens := ⟨f '' (W.basicOpen c : Set W), hopen _ (W.basicOpen c).2⟩
  have hwc : w ∈ W.basicOpen c := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.mem_basicOpen_iff_not_mem_primeIdealOf hV w hwV c).mpr hcQ
  obtain ⟨r, hrle, hxr⟩ := hU.exists_basicOpen_le (V := O ⊓ U) ⟨f w, ⟨⟨w, hwc, rfl⟩, hxU⟩⟩ hxU
  have hr : ∀ p : Ideal Γ(X, U), p.IsPrime → r ∉ p → ∃ Q : Ideal Γ(W, V), Q.IsPrime ∧ c ∉ Q ∧
      Q.comap (algebraMap Γ(X, U) Γ(W, V)) = p := by
    intro p hp hrp
    have hx'r : hU.fromSpec ⟨p, hp⟩ ∈ X.basicOpen r := by
      change _ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen r
      rw [hU.fromSpec_preimage_basicOpen]
      exact hrp
    obtain ⟨w', hw'c, hfw'⟩ := (hrle hx'r).1
    have hw'V : w' ∈ V := W.basicOpen_le c hw'c
    refine ⟨(hV.primeIdealOf ⟨w', hw'V⟩).asIdeal, inferInstance, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.mem_basicOpen_iff_not_mem_primeIdealOf hV w' hw'V c).mp hw'c, ?_⟩
    have h2 : hU.fromSpec ⟨(hV.primeIdealOf ⟨w', hw'V⟩).asIdeal.comap (algebraMap Γ(X, U) Γ(W, V)),
        inferInstance⟩ = f (hV.fromSpec (hV.primeIdealOf ⟨w', hw'V⟩)) :=
      congrArg (fun φ : Spec Γ(W, V) ⟶ X => φ (hV.primeIdealOf ⟨w', hw'V⟩))
        (IsAffineOpen.SpecMap_appLE_fromSpec f (show IsAffineOpen U from hU) hV e)
    have h2' : hV.fromSpec (hV.primeIdealOf ⟨w', hw'V⟩) = w' := hV.fromSpec_primeIdealOf ⟨w', hw'V⟩
    rw [h2', hfw'] at h2
    have := (show IsAffineOpen U from hU).isOpenImmersion_fromSpec
    have h3 := (show IsAffineOpen U from hU).fromSpec.isOpenEmbedding.injective h2
    exact congrArg PrimeSpectrum.asIdeal h3
  let _ : Algebra Γ(X, U) Γ(X, X.basicOpen r) := (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
  have := hU.isLocalization_basicOpen r
  obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.FlatPrincipalDescent.map_away_eq_span_singleton_of_flat (I.ideal ⟨U, hU⟩) g hg hJ j c hjc r hr Γ(X, X.basicOpen r)
  refine ⟨X.affineBasicOpen (U := ⟨U, hU⟩) r, algebraMap Γ(X, U) Γ(X, X.basicOpen r) j, hxr, h2, ?_⟩
  rw [← I.map_ideal_basicOpen ⟨U, hU⟩ r]
  exact h1

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.LocallyPrincipalUnderSmooth
