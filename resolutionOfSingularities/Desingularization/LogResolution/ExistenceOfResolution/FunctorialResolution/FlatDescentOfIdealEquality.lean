import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.LocalizationMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEquality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatDescentOfIdealEquality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.map_basicOpen_le_of_mul_mem {X : Scheme.{u}} (U : X.affineOpens) (h t : Γ(X, U)) (ht : t ∣ h) (I J : Ideal Γ(X, U))
    (H : ∀ j ∈ J, t * j ∈ I) :
    J.map (X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom ≤
      I.map (X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom := by
  set ρ := (X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom
  have hu : IsUnit (ρ h) := X.toRingedSpace.isUnit_res_basicOpen h
  have hut : IsUnit (ρ t) := isUnit_of_dvd_unit (map_dvd ρ ht) hu
  rw [Ideal.map_le_iff_le_comap]
  intro j hj
  rw [Ideal.mem_comap]
  have e : ρ j = ↑hut.unit⁻¹ * ρ (t * j) := by
    rw [map_mul, ← mul_assoc, hut.val_inv_mul, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (H j hj))

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_eq_of_flat_descent (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityDescends.{u} p := by
  intro X Y sX hs g hg A B y ⟨W', hyW', he⟩
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) _ inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  obtain ⟨W, hxW, -⟩ := _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem_le (X := X) (x := g.base y) (U := ⊤) trivial
  have hyg : y ∈ g ⁻¹ᵁ (W : X.Opens) := hxW
  obtain ⟨f, hfle, hyf⟩ := W'.2.exists_basicOpen_le (V := (W' : Y.Opens) ⊓ g ⁻¹ᵁ (W : X.Opens))
    ⟨y, hyW', hyg⟩ hyW'
  set V : Y.affineOpens := Y.affineBasicOpen f
  have hV : (V : Y.Opens) ≤ g ⁻¹ᵁ (W : X.Opens) := hfle.trans inf_le_right
  have hyV : y ∈ (V : Y.Opens) := hyf
  have he' : (A.comap g).ideal V = (B.comap g).ideal V := by
    rw [← (A.comap g).map_ideal_basicOpen, ← (B.comap g).map_ideal_basicOpen, he]
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE A g W V hV,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE B g W V hV] at he'
  set φ := (g.appLE (W : X.Opens) (V : Y.Opens) hV).hom
  have hφ : φ.Flat := g.flat_appLE W.2 V.2 hV
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian W
  set Q : Ideal Γ(Y, V) := (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)).comap (Y.presheaf.germ V y hyV).hom
  have hP : ∀ s : Γ(X, W), s ∉ Q.comap φ → g.base y ∈ X.basicOpen s := by
    intro s hs
    have h1 : y ∈ Y.basicOpen (φ s) := by
      rw [Scheme.mem_basicOpen _ _ y hyV]
      by_contra hn
      exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hn)
    have h2 : y ∈ Y.basicOpen (g.appLE (W : X.Opens) (V : Y.Opens) hV s) := h1
    rw [Scheme.basicOpen_appLE] at h2
    exact h2.2
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.map_localization_eq_of_flat φ hφ Q _ _ he'
  obtain ⟨s1, hs1, H1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.exists_mul_mem_of_map_localization_le (Q.comap φ) (A.ideal W) (B.ideal W)
    (IsNoetherian.noetherian _) hloc.le
  obtain ⟨s2, hs2, H2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.exists_mul_mem_of_map_localization_le (Q.comap φ) (B.ideal W) (A.ideal W)
    (IsNoetherian.noetherian _) hloc.ge
  refine ⟨X.affineBasicOpen (s1 * s2), ?_, ?_⟩
  · show g.base y ∈ X.basicOpen (s1 * s2)
    rw [Scheme.basicOpen_mul]
    exact ⟨hP _ hs1, hP _ hs2⟩
  · rw [← A.map_ideal_basicOpen, ← B.map_ideal_basicOpen]
    exact le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.map_basicOpen_le_of_mul_mem W _ s1 (dvd_mul_right _ _) _ _ H1)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.map_basicOpen_le_of_mul_mem W _ s2 (dvd_mul_left _ _) _ _ H2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_eq_of_flat_localization (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.flatLocalEqualityIff_of_descent (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_eq_of_flat_descent p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatDescentOfIdealEquality
