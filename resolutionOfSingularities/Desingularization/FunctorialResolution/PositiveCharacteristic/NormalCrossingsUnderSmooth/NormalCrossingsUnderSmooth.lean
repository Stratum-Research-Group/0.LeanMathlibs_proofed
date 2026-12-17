import Desingularization.FunctorialResolution.FlatRegularParameters.RegularSystems
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.LocallyPrincipalUnderSmooth
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Desingularization.FunctorialResolution.SmoothStalkMaps.ClosedFiberStalks
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.NormalCrossingsUnderSmooth
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

variable {X W : Scheme.{u}} (f : W ⟶ X) [Smooth f] {ι : Type} (B : ι → Set X) (I : X.IdealSheafData) (w : W)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.isUnit_stalkSpecializes_stalkMap_iff (w' : W) (hw' : w' ⤳ w) (y : X.presheaf.stalk (f w)) :
    IsUnit (W.presheaf.stalkSpecializes hw' (f.stalkMap w y)) ↔
      IsUnit (X.presheaf.stalkSpecializes (f.base.hom.map_specializes hw') y) := by
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply]
  exact isUnit_map_iff (f.stalkMap w').hom _

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.mem_support_comap_iff (w' : W) : w' ∈ ((I.comap f).support : Set W) ↔ f w' ∈ (I.support : Set X) := by
  rw [Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.isNormalCrossingsAt_comap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I (f w) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt W (fun n => f ⁻¹' B n) (I.comap f) w := by
  rintro ⟨hregA, m, z, hz, hdim, ⟨σ, hσ, hcol⟩, heff, hsupp⟩
  have hregB : IsRegularLocalRing (W.presheaf.stalk w) :=
    (_root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.regular_stalk_iff_of_smooth _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber f w).mp hregA
  let _ : Algebra (X.presheaf.stalk (f w)) (W.presheaf.stalk w) := (f.stalkMap w).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (f w)) (W.presheaf.stalk w) := Flat.stalkMap f w
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f w)) (W.presheaf.stalk w)) :=
    (inferInstance : IsLocalHom (f.stalkMap w).hom)
  obtain ⟨r, t, hspan, hdimB⟩ := _root_.Desingularization.FunctorialResolution.FlatRegularParameters.exists_regular_system_of_flat_regular_fiber
    (_root_.Desingularization.FunctorialResolution.SmoothStalkMaps.isRegularLocalRing_stalk_closed_fiber _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber f w) z hz hdim
  refine ⟨hregB, m + r, Fin.append (fun i => f.stalkMap w (z i)) t, hspan, hdimB,
    ⟨fun n => Fin.castAdd r (σ ⟨n.1, n.2⟩), ?_, ?_⟩, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.isLocallyPrincipalAt_comap_of_flat f I w heff, ?_⟩
  · intro n n' h
    have := hσ (Fin.castAdd_injective _ _ h)
    exact Subtype.ext (congrArg Subtype.val this)
  · intro n w' h
    simp only [Fin.append_left]
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.isUnit_stalkSpecializes_stalkMap_iff f w w' h]
    exact hcol ⟨n.1, n.2⟩ (f w') (f.base.hom.map_specializes h)
  · intro w' h hw'
    obtain ⟨n, hn⟩ := hsupp (f w') (f.base.hom.map_specializes h) ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.mem_support_comap_iff f I w').mp hw')
    exact ⟨n, hn⟩

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.isNormalCrossingsAt_of_comap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt W (fun n => f ⁻¹' B n) (I.comap f) w → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I (f w) := by
  rintro ⟨hregB, m', z', hz', hdim', ⟨σ', hσ', hcol'⟩, heff', hsupp'⟩
  have hregA : IsRegularLocalRing (X.presheaf.stalk (f w)) :=
    (_root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.regular_stalk_iff_of_smooth _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber f w).mpr hregB
  let _ : Algebra (X.presheaf.stalk (f w)) (W.presheaf.stalk w) := (f.stalkMap w).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (f w)) (W.presheaf.stalk w) := Flat.stalkMap f w
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f w)) (W.presheaf.stalk w)) :=
    (inferInstance : IsLocalHom (f.stalkMap w).hom)
  let σ'' : {n : ι // f w ∈ B n} → Fin m' := fun n => σ' ⟨n.1, n.2⟩
  have hσ'' : Function.Injective σ'' := by
    intro n n' h
    have := hσ' h
    exact Subtype.ext (congrArg Subtype.val this)
  have : Finite {n : ι // f w ∈ B n} := Finite.of_injective σ'' hσ''
  have hpt : ∀ (n : {n : ι // f w ∈ B n}) (q : Ideal (W.presheaf.stalk w)) (hq : q.IsPrime),
      z' (σ'' n) ∈ q ↔ X.fromSpecStalk (f w)
        (⟨q.comap (f.stalkMap w).hom, Ideal.IsPrime.comap _⟩ : PrimeSpectrum (X.presheaf.stalk (f w))) ∈ B n.1 := by
    intro n q hq
    let P : Spec (W.presheaf.stalk w) := (⟨q, hq⟩ : PrimeSpectrum (W.presheaf.stalk w))
    have hsp : W.fromSpecStalk w P ⤳ w := by
      have h1 : W.fromSpecStalk w P ∈ Set.range (W.fromSpecStalk w) := ⟨P, rfl⟩
      rw [Scheme.range_fromSpecStalk] at h1
      exact h1
    have e1 := _root_.Desingularization.FunctorialResolution.SmoothStalkMaps.isUnit_stalkSpecializes_iff W w P hsp (z' (σ'' n))
    have e2 := hcol' ⟨n.1, n.2⟩ (W.fromSpecStalk w P) hsp
    have e3 : f (W.fromSpecStalk w P) = X.fromSpecStalk (f w)
        (⟨q.comap (f.stalkMap w).hom, Ideal.IsPrime.comap _⟩ : PrimeSpectrum (X.presheaf.stalk (f w))) :=
      (congrArg (fun g : Spec (W.presheaf.stalk w) ⟶ X => g P) (Scheme.SpecMap_stalkMap_fromSpecStalk f (x := w))).symm
    rw [← e3]
    change z' (σ' ⟨n.1, n.2⟩) ∈ q ↔ W.fromSpecStalk w P ∈ f ⁻¹' B n.1
    rw [e2, e1, not_not]
  have hcolQ : ∀ (n : {n : ι // f w ∈ B n}) (q q' : Ideal (W.presheaf.stalk w)), q.IsPrime → q'.IsPrime →
      q.comap (algebraMap (X.presheaf.stalk (f w)) (W.presheaf.stalk w)) =
        q'.comap (algebraMap (X.presheaf.stalk (f w)) (W.presheaf.stalk w)) →
      z' (σ'' n) ∈ q → z' (σ'' n) ∈ q' := by
    intro n q q' hq hq' hqq' hz
    rw [hpt n q' hq']
    have h1 := (hpt n q hq).mp hz
    have h2 : (⟨q.comap (f.stalkMap w).hom, Ideal.IsPrime.comap _⟩ : PrimeSpectrum (X.presheaf.stalk (f w))) =
        ⟨q'.comap (f.stalkMap w).hom, Ideal.IsPrime.comap _⟩ := PrimeSpectrum.ext hqq'
    rw [h2] at h1
    exact h1
  obtain ⟨a, c, hac, m, z, σ, hz, hdim, hσ, hzσ⟩ := _root_.Desingularization.FunctorialResolution.FlatRegularParameters.exists_regular_system_descending
    (_root_.Desingularization.FunctorialResolution.SmoothStalkMaps.map_prime_stalk_isRadical f w) z' hz' hdim' σ'' hσ'' hcolQ
  refine ⟨hregA, m, z, hz, hdim, ⟨σ, hσ, ?_⟩, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocallyPrincipalUnderSmooth.isLocallyPrincipalAt_of_comap_smooth f I w heff', ?_⟩
  · intro n x' h
    obtain ⟨w', hw', rfl⟩ := Flat.generalizingMap f h
    rw [hzσ]
    have e1 := hcol' ⟨n.1, n.2⟩ w' hw'
    have e2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.isUnit_stalkSpecializes_stalkMap_iff f w w' hw' (a n)
    have e3 : IsUnit (W.presheaf.stalkSpecializes hw' (f.stalkMap w (a n))) ↔
        IsUnit (W.presheaf.stalkSpecializes hw' (z' (σ'' n))) := by
      have : f.stalkMap w (a n) = (c n : W.presheaf.stalk w) * z' (σ'' n) := hac n
      rw [this, map_mul]
      exact (c n).isUnit.map _ |>.mul_left_iff
    change f w' ∈ B n.1 ↔ _
    rw [← e2, e3]
    exact e1
  · intro x' h hx'
    obtain ⟨w', hw', rfl⟩ := Flat.generalizingMap f h
    obtain ⟨n, hn⟩ := hsupp' w' hw' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.mem_support_comap_iff f I w').mpr hx')
    exact ⟨n, hn⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsUnderSmooth.NormalCrossingsUnderSmooth
