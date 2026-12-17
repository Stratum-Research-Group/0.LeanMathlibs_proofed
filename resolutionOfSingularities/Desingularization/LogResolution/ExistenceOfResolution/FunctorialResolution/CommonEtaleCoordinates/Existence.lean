import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.BasicOpenCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.RingCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.CoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.Existence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.finiteType_int_of_isAffineOpen (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (V1 : V.X.Opens) (hV1 : IsAffineOpen V1) :
    Algebra.FiniteType ℤ Γ(V.X, V1) := by
  have := V.lft
  have h := HasRingHomProperty.appLE @LocallyOfFiniteType V.s V.lft ⟨⊤, isAffineOpen_top (Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u})⟩
    ⟨V1, hV1⟩ (by simp)
  let c : ℤ →+* Γ(Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}, ⊤) :=
    (Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv.hom.comp (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom
  have hc : Function.Surjective c := by
    intro x
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv).2 x
    exact ⟨z.down, by rw [← hz]; rfl⟩
  have h2 := RingHom.FiniteType.comp h (RingHom.FiniteType.of_surjective c hc)
  have e : ∀ g : ℤ →+* Γ(V.X, V1), g = algebraMap ℤ Γ(V.X, V1) := fun g => Subsingleton.elim _ _
  rw [e (RingHom.comp _ c)] at h2
  exact RingHom.finiteType_algebraMap.mp h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.mem_basicOpen_of_not_mem_primeIdealOf {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (s : Γ(X, U)) (hs : s ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ X.basicOpen s := by
  have hrx : hU.primeIdealOf ⟨x, hx⟩ ∈ PrimeSpectrum.basicOpen s := hs
  rw [← hU.fromSpec_preimage_basicOpen] at hrx
  have h1 : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen s := hrx
  rwa [IsAffineOpen.fromSpec_primeIdealOf] at h1

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.exists_common_etale_coordinates : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.ExistsCommonEtaleCoordinates.{u} := by
  intro V Y a b ha hb ξ y hay hby _ _
  subst hay
  obtain ⟨_, ⟨V1, hV1, rfl⟩, hξV1, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (a y)) isOpen_univ
  have hyW : y ∈ a ⁻¹ᵁ V1 ⊓ b ⁻¹ᵁ V1 := ⟨hξV1, by simpa [Scheme.Hom.mem_preimage, hby] using hξV1⟩
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hyU0, hU0le⟩ :=
    Y.X.isBasis_affineOpens.exists_subset_of_mem_open hyW (a ⁻¹ᵁ V1 ⊓ b ⁻¹ᵁ V1).isOpen
  have ha0 : U0 ≤ a ⁻¹ᵁ V1 := fun x hx => (hU0le hx).1
  have hb0 : U0 ≤ b ⁻¹ᵁ V1 := fun x hx => (hU0le hx).2
  have hsa : RingHom.Smooth (a.appLE V1 U0 ha0).hom :=
    HasRingHomProperty.appLE @Smooth a ha ⟨V1, hV1⟩ ⟨U0, hU0⟩ ha0
  have hsb : RingHom.Smooth (b.appLE V1 U0 hb0).hom :=
    HasRingHomProperty.appLE @Smooth b hb ⟨V1, hV1⟩ ⟨U0, hU0⟩ hb0
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.finiteType_int_of_isAffineOpen V V1 hV1
  have hqa := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE (f := a) V1 hV1 U0 hU0 ha0 hyU0)
  have hqb := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE (f := b) V1 hV1 U0 hU0 hb0 hyU0)
  have hq : (hU0.primeIdealOf ⟨y, hyU0⟩).asIdeal.comap (a.appLE V1 U0 ha0).hom =
      (hU0.primeIdealOf ⟨y, hyU0⟩).asIdeal.comap (b.appLE V1 U0 hb0).hom := by
    rw [PrimeSpectrum.comap_asIdeal] at hqa hqb
    rw [hqa, hqb]
    congr 2
    exact Subtype.ext hby.symm
  obtain ⟨n, β, s, hs, Ea, Eb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_common_etale_coordinates_ring _ _ hsa hsb _ hq
  exact ⟨Y.X.basicOpen s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.mem_basicOpen_of_not_mem_primeIdealOf hU0 hyU0 s hs, n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.basicOpenCoordinates s β,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.etale_basicOpen_homOfVector_of_ringHom_etale a V1 hV1 U0 hU0 ha0 s β Ea, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.etale_basicOpen_homOfVector_of_ringHom_etale b V1 hV1 U0 hU0 hb0 s β Eb⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.Existence
