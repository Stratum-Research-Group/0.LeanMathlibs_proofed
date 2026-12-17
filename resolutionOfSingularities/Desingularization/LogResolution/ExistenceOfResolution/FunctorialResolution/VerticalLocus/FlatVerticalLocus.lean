import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.FlatVerticalLocus

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.stalkMap_injective_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    Function.Injective (f.stalkMap x).hom := by
  letI := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom
    (A := Y.presheaf.stalk (f x)) (B := X.presheaf.stalk x)
  exact FaithfulSMul.algebraMap_injective _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_iff_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (p : ℕ) (x : X) :
    f x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime Y p ↔ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime X p := by
  show ((p : ℕ) : Y.presheaf.stalk (f x)) = 0 ↔ ((p : ℕ) : X.presheaf.stalk x) = 0
  rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.stalkMap_injective_of_flat f x).eq_iff, map_natCast, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.preimage_vertLocus_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (p : ℕ) :
    f ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime Y p = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime X p := by
  exact Set.ext fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_iff_of_flat f p x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.natCast_stalk_eq_germ (X : Scheme.{u}) (p : ℕ) (x : X) :
    ((p : ℕ) : X.presheaf.stalk x) = X.presheaf.germ ⊤ x trivial ((p : ℕ) : Γ(X, ⊤)) := by
  rw [map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isOpen_vertical_locus (X : Scheme.{u}) (p : ℕ) : IsOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime X p) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : X.presheaf.germ ⊤ x trivial ((p : ℕ) : Γ(X, ⊤)) = X.presheaf.germ ⊤ x trivial 0 := by
    rw [map_zero, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.natCast_stalk_eq_germ]
    exact hx
  obtain ⟨W, hxW, iU, iV, hW⟩ :=
    TopCat.Presheaf.germ_eq X.presheaf (U := ⊤) (V := ⊤) x trivial trivial _ _ hx'
  refine ⟨W, fun z hz => ?_, W.isOpen, hxW⟩
  have e1 := TopCat.Presheaf.germ_res_apply X.presheaf iU z hz ((p : ℕ) : Γ(X, ⊤))
  have e2 := TopCat.Presheaf.germ_res_apply X.presheaf iV z hz (0 : Γ(X, ⊤))
  rw [hW] at e1
  show ((p : ℕ) : X.presheaf.stalk z) = 0
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.natCast_stalk_eq_germ]
  exact e1.symm.trans (e2.trans (map_zero _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.stalkSpecializes_injective {X : Scheme.{u}} {x y : X} (h : x ⤳ y)
    [IsDomain (X.presheaf.stalk y)] : Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have hxU : x ∈ U := h.mem_open U.isOpen hyU
  let y' : U := ⟨y, hyU⟩
  let x' : U := ⟨x, hxU⟩
  letI : Algebra Γ(X, U) (X.presheaf.stalk (y' : X)) := (X.presheaf.germ U y hyU).hom.toAlgebra
  letI : Algebra Γ(X, U) (X.presheaf.stalk (x' : X)) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have Ly : IsLocalization.AtPrime (X.presheaf.stalk (y' : X)) (hU.primeIdealOf y').asIdeal :=
    hU.isLocalization_stalk y'
  have Lx : IsLocalization.AtPrime (X.presheaf.stalk (x' : X)) (hU.primeIdealOf x').asIdeal :=
    hU.isLocalization_stalk x'
  have ey : ∀ r, algebraMap Γ(X, U) (X.presheaf.stalk (y' : X)) r = X.presheaf.germ U y hyU r :=
    fun _ => rfl
  have ex : ∀ r, algebraMap Γ(X, U) (X.presheaf.stalk (x' : X)) r = X.presheaf.germ U x hxU r :=
    fun _ => rfl
  have hcomm : ∀ a : Γ(X, U), (X.presheaf.stalkSpecializes h).hom (X.presheaf.germ U y hyU a) =
      X.presheaf.germ U x hxU a := fun a => by
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective
    (S := X.presheaf.stalk (y' : X)) (hU.primeIdealOf y').asIdeal.primeCompl s
  have hspec : s * X.presheaf.germ U y hyU (b : Γ(X, U)) = X.presheaf.germ U y hyU a := by
    rw [← ey, ← ey, ← hab]
    exact IsLocalization.mk'_spec _ a b
  have hb : IsUnit (X.presheaf.germ U y hyU (b : Γ(X, U))) := by
    rw [← ey]
    exact IsLocalization.map_units _ b
  have hxa : algebraMap Γ(X, U) (X.presheaf.stalk (x' : X)) a = 0 := by
    rw [ex, ← hcomm, ← hspec, map_mul, hs, zero_mul]
  obtain ⟨c, hc⟩ :=
    (IsLocalization.map_eq_zero_iff (hU.primeIdealOf x').asIdeal.primeCompl _ a).mp hxa
  have hyc : X.presheaf.germ U y hyU (c : Γ(X, U)) * X.presheaf.germ U y hyU a = 0 := by
    rw [← map_mul, hc, map_zero]
  rcases mul_eq_zero.mp hyc with h0 | h0
  · have hcu : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk (x' : X)) (c : Γ(X, U))) :=
      IsLocalization.map_units _ c
    rw [ex, ← hcomm, h0, map_zero] at hcu
    exact absurd hcu not_isUnit_zero
  · rw [h0] at hspec
    exact (hb.mul_left_eq_zero).mp hspec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isClosed_of_isOpen_of_stable_under_specialization {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] {U : Set X} (hU : IsOpen U) (hs : ∀ x y : X, x ⤳ y → x ∈ U → y ∈ U) :
    IsClosed U := by
  obtain ⟨S, hSf, hScl, hSirr, hSU⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_univ (X := X))
  have key : U = ⋃ Z ∈ {Z ∈ S | (Z ∩ U).Nonempty}, Z := by
    apply Set.Subset.antisymm
    · intro u hu
      have hu' : u ∈ ⋃₀ S := by
        rw [← hSU]
        trivial
      obtain ⟨Z, hZ, huZ⟩ := hu'
      exact Set.mem_biUnion ⟨hZ, u, huZ, hu⟩ huZ
    · intro z hz
      obtain ⟨Z, ⟨hZ, v, hvZ, hvU⟩, hzZ⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨η, hη⟩ := QuasiSober.sober (hSirr Z hZ) (hScl Z hZ)
      exact hs η z (hη.specializes hzZ) ((hη.specializes hvZ).mem_open hU hvU)
  rw [key]
  exact (hSf.subset (Set.sep_subset _ _)).isClosed_biUnion (fun Z hZ => hScl Z hZ.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isClosed_vertical_locus (X : Scheme.{u}) [IsNoetherian X]
    (hd : ∀ x : X, IsDomain (X.presheaf.stalk x)) (p : ℕ) : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime X p) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isClosed_of_isOpen_of_stable_under_specialization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isOpen_vertical_locus X p) (fun x y h hx => ?_)
  have := hd y
  show ((p : ℕ) : X.presheaf.stalk y) = 0
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.stalkSpecializes_injective h
  rw [map_natCast, map_zero]
  exact hx

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.FlatVerticalLocus
