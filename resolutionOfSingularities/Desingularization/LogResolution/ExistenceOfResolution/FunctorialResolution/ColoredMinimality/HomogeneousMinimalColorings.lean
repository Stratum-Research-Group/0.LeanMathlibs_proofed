import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColourHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredMinimality.HomogeneousMinimalColorings
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredMinimality.natCast_char_mem_nonZeroDivisors {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (U : X.V.affineOpens) :
    ((p : ℕ) : Γ(X.V, U.1)) ∈ nonZeroDivisors Γ(X.V, U.1) := by
  have hfl : Flat X.str := X.crs.2.2.2.1
  have e : U.1 ≤ X.str ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).Opens) := fun _ _ => trivial
  have h1 : (X.str.appLE ⊤ U.1 e).hom.Flat :=
    HasRingHomProperty.appLE (P := @Flat) X.str hfl ⟨⊤, isAffineOpen_top _⟩ U e
  let φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Γ(X.V, U.1) :=
    (X.str.appLE ⊤ U.1 e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom
  have hφ : φ.Flat :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)) h1
  have hp : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∈ nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.map_mem_nonZeroDivisors_of_flat φ hφ hp
  rwa [map_natCast] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredMinimality.coloring_minimal {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColourMeetsMinimalPrimes.{u} p := by
  intro s X m U x hx
  set y : X.V := U.2.fromSpec.base x with hy_def
  have hyU : y ∈ U.1 := U.2.range_fromSpec.subset ⟨x, rfl⟩
  have hunion : (⋃ n, X.B n) = (X.π.support : Set X.V) := X.crs.2.2.2.2.2.2.2.2.2.1
  have hsupp : y ∈ (X.π.support : Set X.V) := hunion ▸ Set.mem_iUnion.2 ⟨m, hx⟩
  obtain ⟨hreg, n, z, hz, -, ⟨σ, -, hcol⟩, -, -⟩ := X.crs.2.2.2.2.2.2.2.2.2.2 y hsupp
  haveI : IsRegularLocalRing (X.V.presheaf.stalk y) := hreg
  let z' : X.V.presheaf.stalk y := z (σ ⟨m, hx⟩)
  have hzm : z' ∈ IsLocalRing.maximalIdeal (X.V.presheaf.stalk y) := hz ▸ Ideal.subset_span ⟨_, rfl⟩
  letI : Algebra Γ(X.V, U.1) (X.V.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk X.V.presheaf ⟨y, hyU⟩
  haveI : IsLocalization.AtPrime (X.V.presheaf.stalk y) x.asIdeal := U.2.isLocalization_stalk' x hyU
  obtain ⟨⟨a, sv⟩, has⟩ := IsLocalization.surj x.asIdeal.primeCompl z'
  obtain ⟨Q, hQ, hQm⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {z'})
    (J := IsLocalRing.maximalIdeal (X.V.presheaf.stalk y)) ((Ideal.span_singleton_le_iff_mem _).2 hzm)
  haveI hQp : Q.IsPrime := hQ.1.1
  have hzQ : z' ∈ Q := hQ.1.2 (Ideal.mem_span_singleton_self _)
  set P := Q.comap (algebraMap Γ(X.V, U.1) (X.V.presheaf.stalk y)) with hP_def
  haveI hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hPx : P ≤ x.asIdeal := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal (X.V.presheaf.stalk y) x.asIdeal]
    exact Ideal.comap_mono hQm
  have haP : a ∈ P := by
    show algebraMap _ (X.V.presheaf.stalk y) a ∈ Q
    rw [← has]; exact Q.mul_mem_right _ hzQ
  have hsP : sv.1 ∉ P := fun h => sv.2 (hPx h)
  set w : X.V := U.2.fromSpec.base ⟨P, hPp⟩ with hw_def
  have hwU : w ∈ U.1 := U.2.range_fromSpec.subset ⟨_, rfl⟩
  have hwy : w ⤳ y :=
    U.2.fromSpec.base.hom.map_specializes ((PrimeSpectrum.le_iff_specializes ⟨P, hPp⟩ x).1 hPx)
  have hgerm : ∀ g : Γ(X.V, U.1), IsUnit (X.V.presheaf.germ U.1 w hwU g) ↔ g ∉ P := by
    intro g
    rw [← Scheme.mem_basicOpen X.V g w hwU]
    show (⟨P, hPp⟩ : PrimeSpectrum Γ(X.V, U.1)) ∈ U.2.fromSpec ⁻¹ᵁ X.V.basicOpen g ↔ _
    rw [U.2.fromSpec_preimage_basicOpen]
    exact PrimeSpectrum.mem_basicOpen _ _
  have hsp : ∀ g : Γ(X.V, U.1), X.V.presheaf.stalkSpecializes hwy (algebraMap _ (X.V.presheaf.stalk y) g) =
      X.V.presheaf.germ U.1 w hwU g := fun g =>
    TopCat.Presheaf.germ_stalkSpecializes_apply X.V.presheaf hyU hwy g
  have hwB : w ∈ X.B m := by
    rw [hcol ⟨m, hx⟩ w hwy]
    intro hu
    have e2 := congrArg (X.V.presheaf.stalkSpecializes hwy) has
    rw [map_mul, hsp, hsp] at e2
    exact (hgerm a).1 (e2 ▸ hu.mul ((hgerm sv.1).2 hsP)) haP
  have hπP : X.π.ideal U ≤ P := by
    have hws : w ∈ (X.π.support : Set X.V) := hunion ▸ Set.mem_iUnion.2 ⟨m, hwB⟩
    have hz0 := (Scheme.IdealSheafData.mem_support_iff_of_mem hwU).1 hws
    rw [Scheme.mem_zeroLocus_iff] at hz0
    intro g hg
    by_contra hgP
    exact hz0 g hg ((Scheme.mem_basicOpen X.V g w hwU).2 ((hgerm g).2 hgP))
  have hQh : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ
  have hPh : P.height ≤ 1 := (IsLocalization.height_under x.asIdeal.primeCompl Q).trans_le hQh
  refine ⟨P, ⟨⟨hPp, hπP⟩, fun Q' hQ' hQ'P => ?_⟩, hPp, hPx, hwB⟩
  obtain ⟨hQ'p, hπQ'⟩ := hQ'
  by_contra hPQ'
  have hlt : Q' < P := lt_of_le_of_ne hQ'P (fun h => hPQ' (h ▸ le_rfl))
  have hpQ' : ((p : ℕ) : Γ(X.V, U.1)) ∈ Q' := hπQ' (X.crs.2.2.2.2.2.1 U)
  obtain ⟨Q0, hQ0, hQ0le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal Γ(X.V, U.1))) (J := Q') bot_le
  have hne : Q0 ≠ Q' := by
    rintro rfl
    exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ0) hpQ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredMinimality.natCast_char_mem_nonZeroDivisors X U)
  haveI := hQ0.1.1
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hQ0le hne)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h3 : (2 : ℕ∞) ≤ 1 := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ Q0.height + 1 + 1 := by gcongr; exact zero_le
      _ ≤ Q'.height + 1 := by gcongr
      _ ≤ P.height := h2
      _ ≤ 1 := hPh
  exact absurd h3 (by norm_num)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredMinimality.coloring_homogeneous {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColoursAreHomogeneous.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.colours_homogeneous_of_minimal_primes _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredMinimality.coloring_minimal

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredMinimality.HomogeneousMinimalColorings
