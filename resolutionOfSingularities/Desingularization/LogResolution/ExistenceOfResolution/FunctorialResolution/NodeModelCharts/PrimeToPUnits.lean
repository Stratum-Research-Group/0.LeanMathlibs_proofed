import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.GenericPointsAndCodimension
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PrimeToPUnits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.finiteType_int_of_locallyOfFiniteType {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) [LocallyOfFiniteType s] (U : X.affineOpens) :
    Algebra.FiniteType ℤ Γ(X, U.1) := by
  have h := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) s ‹_› ⟨⊤, isAffineOpen_top _⟩ U le_top
  have hsurj : Function.Surjective (algebraMap ℤ Γ(Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}, ⊤)) := by
    intro y
    refine ⟨((Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).hom y).down, ?_⟩
    have hy : y = (Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv ((Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).hom y) := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    conv_rhs => rw [hy]
    generalize (Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).hom y = n
    rw [algebraMap_int_eq, eq_intCast]
    have : n = ((n.down : ℤ) : ULift.{u} ℤ) := by ext; simp
    conv_rhs => rw [this]
    rw [map_intCast]
  have h2 := RingHom.FiniteType.comp h (RingHom.FiniteType.of_surjective _ hsurj)
  have h3 : (s.appLE ⊤ U.1 le_top).hom.comp (algebraMap ℤ Γ(Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}, ⊤)) = algebraMap ℤ Γ(X, U.1) :=
    RingHom.ext_int _ _
  rw [h3] at h2
  exact RingHom.finiteType_algebraMap.1 h2

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (π : X.IdealSheafData) (U : X.affineOpens) (t : Γ(X, U.1))
  (hgen : π.ideal U = Ideal.span {t}) (hp : ((p : ℕ) : Γ(X, U.1)) ∈ Ideal.span {t})

include hgen hp in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isUnit_germ_intCast_of_not_dvd (x : X) (hxU : x ∈ U.1) (hxS : x ∈ (π.support : Set X)) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    IsUnit (X.presheaf.germ U.1 x hxU (n : Γ(X, U.1))) := by
  have ht : ¬ IsUnit (X.presheaf.germ U.1 x hxU t) := by
    intro hu
    have hxS' : x ∈ π.support := hxS
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, hgen, Scheme.mem_zeroLocus_iff] at hxS'
    exact hxS' t (Ideal.mem_span_singleton_self t) ((Scheme.mem_basicOpen _ _ _ hxU).2 hu)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
  have hpm : X.presheaf.germ U.1 x hxU ((p : ℕ) : Γ(X, U.1)) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← hc, map_mul]
    exact Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 ht)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  obtain ⟨a, b, hab⟩ := (hpp.coprime_iff_not_dvd.2 hn)
  by_contra hu
  have hnm : X.presheaf.germ U.1 x hxU (n : Γ(X, U.1)) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (IsLocalRing.mem_maximalIdeal _).2 hu
  have h1 : (1 : X.presheaf.stalk x) = (a : X.presheaf.stalk x) * X.presheaf.germ U.1 x hxU ((p : ℕ) : Γ(X, U.1)) +
      (b : X.presheaf.stalk x) * X.presheaf.germ U.1 x hxU (n : Γ(X, U.1)) := by
    rw [map_natCast, map_intCast, ← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, hab,
      Int.cast_one]
  exact (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).ne_top_iff_one.1 (Ideal.IsMaximal.ne_top inferInstance)
    (h1 ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hnm))

include hgen hp in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.disjoint_primeToP_asIdeal (y : PrimeSpectrum Γ(X, U.1)) (hyS : U.2.fromSpec y ∈ (π.support : Set X)) :
    Disjoint ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p Γ(X, U.1) : Submonoid _) : Set Γ(X, U.1)) y.asIdeal := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, hn, rfl⟩ hny
  have hxU : U.2.fromSpec y ∈ U.1 := by
    have h := U.2.range_fromSpec
    have h' : U.2.fromSpec y ∈ Set.range U.2.fromSpec := ⟨y, rfl⟩
    rw [h] at h'
    exact h'
  have hn' : ¬ (p : ℤ) ∣ n := fun h => hn (show n ∈ Ideal.span {(p : ℤ)} from Ideal.mem_span_singleton.2 h)
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isUnit_germ_intCast_of_not_dvd p π U t hgen hp _ hxU hyS n hn'
  have hb : U.2.fromSpec y ∈ X.basicOpen (algebraMap ℤ Γ(X, U.1) n) := by
    rw [Scheme.mem_basicOpen _ _ _ hxU, algebraMap_int_eq, eq_intCast]; exact hu
  have : y ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen (algebraMap ℤ Γ(X, U.1) n) := hb
  rw [U.2.fromSpec_preimage_basicOpen] at this
  exact this hny

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PrimeToPUnits
