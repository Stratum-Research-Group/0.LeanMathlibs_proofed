import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.Generizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.PrimeCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.UnitCriterion
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalkAlgebra _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.asIdeal_isPrime _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.stalk_isLocalization

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.coordinate_unit_criterion (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateLocallyUnitMultiple.{u} p := by
  intro W sW πW s' BW hCRS χW hstr z l hl hzl
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hBcl, hBun, hgood⟩ := hCRS
  have hαz : ∀ z' : Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p})),
      Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) (χW.C.coord l) ∈ z'.asIdeal →
      χW.c.base z' ∈ (πW.support : Set W) := by
    intro z' hz'
    obtain ⟨r, hr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.coordinate_dvd_monomial χW.C hl
    have hm : Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) (∏ i, χW.C.coord i ^ χW.C.α i) ∈ z'.asIdeal := by
      rw [hr, map_mul]; exact Ideal.mul_mem_right _ _ hz'
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.mem_support_of_mem_asIdeal _ _ hstr.1 z' hm)
  obtain ⟨hreg, m, zz, hzz, hdim, ⟨σ, -, hcol⟩, -, -⟩ := hgood (χW.c.base z) (hαz z hzl)
  have := hreg
  have := χW.et
  obtain ⟨hregz, hdimz, hmaxz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_stalk_of_etale χW.c z
  have := hregz
  have hspan : Ideal.span (Set.range fun i => (χW.c.stalkMap z).hom (zz i)) = maximalIdeal _ := by
    show Ideal.span (Set.range ((χW.c.stalkMap z).hom ∘ zz)) = _
    rw [Set.range_comp, ← Ideal.map_span, hzz, hmaxz]
  set x := algebraMap _ ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.stalk z)
    (Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) (χW.C.coord l)) with hx
  have hxP : (Ideal.span {x}).IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.span_coordinate_isPrime p χW.C hl z.asIdeal hzl
  have hxm : x ∈ maximalIdeal _ := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ z.asIdeal _).mpr hzl
  have hz'z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint z (Ideal.span {x}) ⤳ z := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint_specializes z _
  have hxz' : Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) (χW.C.coord l) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint z (Ideal.span {x})).asIdeal := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint_asIdeal]; exact Ideal.mem_span_singleton_self _
  have hw' := hαz _ hxz'
  rw [← hBun] at hw'
  obtain ⟨nn, hnn⟩ := Set.mem_iUnion.mp hw'
  have hcw : χW.c.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint z (Ideal.span {x})) ⤳ χW.c.base z := χW.c.base.hom.map_specializes hz'z
  have hwn : χW.c.base z ∈ BW nn := hcw.mem_closed (hBcl nn) hnn
  have hnu := (hcol ⟨nn, hwn⟩ _ hcw).mp hnn
  have hyI : (χW.c.stalkMap z).hom (zz (σ ⟨nn, hwn⟩)) ∈ Ideal.span {x} := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.mem_of_not_isUnit_stalkSpecializes hz'z _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.generizationPoint_asIdeal z _) _ (fun hu => hnu ?_)
    have e := Scheme.Hom.stalkSpecializes_stalkMap_apply χW.c _ z hz'z (zz (σ ⟨nn, hwn⟩))
    erw [← e] at hu
    exact (isUnit_map_iff (χW.c.stalkMap _).hom _).mp hu
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hyI
  have hvu : IsUnit v := by
    by_contra hv'
    have hvm : v ∈ maximalIdeal _ := (mem_maximalIdeal _).mpr hv'
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.regular_parameter_not_mem_sq (fun i => (χW.c.stalkMap z).hom (zz i)) hspan (hdimz.trans hdim) (σ ⟨nn, hwn⟩)
    show (χW.c.stalkMap z).hom (zz (σ ⟨nn, hwn⟩)) ∈ _
    rw [← hv, pow_two]; exact Ideal.mul_mem_mul hvm hxm
  have h1 : v * ↑hvu.unit⁻¹ = 1 := hvu.mul_val_inv
  obtain ⟨⟨t0, s0⟩, hts⟩ := IsLocalization.surj z.asIdeal.primeCompl (↑hvu.unit⁻¹ :
    (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.stalk z)
  simp only at hts
  have ht0 : t0 ∉ z.asIdeal := by
    intro h
    have hu : IsUnit (algebraMap _ ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.stalk z) t0) := by
      rw [← hts]; exact (Units.isUnit _).mul (IsLocalization.map_units _ s0)
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ z.asIdeal t0).mp hu) h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t0
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (s0 : χW.S ⧸ Ideal.span {χW.C.equation p})
  have heq : x * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) b) =
      (χW.c.stalkMap z).hom (zz (σ ⟨nn, hwn⟩)) * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) a) := by
    rw [hb, ← hts, ← hv]
    linear_combination (-(x * algebraMap _ ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.stalk z)
      (s0 : χW.S ⧸ Ideal.span {χW.C.equation p}))) * h1
  obtain ⟨U, hwU, f, hf⟩ := W.presheaf.exists_germ_eq (zz (σ ⟨nn, hwn⟩))
  have hzU : z ∈ χW.c ⁻¹ᵁ U := hwU
  have heq2 : (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ (χW.c ⁻¹ᵁ U) z hzU
      ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE (le_top : χW.c ⁻¹ᵁ U ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).inv.hom
          (Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) (χW.C.coord l) * Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) b))) =
    (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ (χW.c ⁻¹ᵁ U) z hzU
      ((χW.c.app U).hom f *
      (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE (le_top : χW.c ⁻¹ᵁ U ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).inv.hom
          (Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) a))) := by
    have g1 : ∀ r, (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ (χW.c ⁻¹ᵁ U) z hzU
        ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE (le_top : χW.c ⁻¹ᵁ U ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).inv.hom r)) =
        algebraMap _ ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.stalk z) r := by
      intro r; exact (TopCat.Presheaf.germ_res_apply _ (homOfLE le_top) z hzU _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.germ_global_eq_algebraMap z r)
    have g3 : (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ (χW.c ⁻¹ᵁ U) z hzU ((χW.c.app U).hom f) =
        (χW.c.stalkMap z).hom (zz (σ ⟨nn, hwn⟩)) := by
      rw [← hf, Scheme.Hom.germ_stalkMap_apply]
    have g4 : (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ (χW.c ⁻¹ᵁ U) z hzU ((χW.c.app U).hom f *
        (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE (le_top : χW.c ⁻¹ᵁ U ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).inv.hom
            (Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) a))) =
        (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ (χW.c ⁻¹ᵁ U) z hzU ((χW.c.app U).hom f) *
        (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.germ (χW.c ⁻¹ᵁ U) z hzU ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE (le_top : χW.c ⁻¹ᵁ U ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).inv.hom
            (Ideal.Quotient.mk (Ideal.span {χW.C.equation p}) a))) := map_mul _ _ _
    rw [g1, g4, g1, g3, map_mul]
    exact heq
  obtain ⟨N, hzN, iU, iV, hN⟩ :=
    TopCat.Presheaf.germ_eq (U := χW.c ⁻¹ᵁ U) (V := χW.c ⁻¹ᵁ U) _ z hzU hzU _ _ heq2
  have hNU : N ≤ χW.c ⁻¹ᵁ U := leOfHom iV
  have hres : ∀ s, (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE hNU).op
      ((Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE (le_top : χW.c ⁻¹ᵁ U ≤ ⊤)).op s) =
      (Spec (CommRingCat.of (χW.S ⧸ Ideal.span {χW.C.equation p}))).presheaf.map (homOfLE (le_top : N ≤ ⊤)).op s := by
    intro s
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  refine ⟨U, f, N, hNU, a, b, hzN, ht0, ?_, ?_, ?_⟩
  · rw [hb]; exact s0.2
  · intro x' hx' hxb
    have hx'U : x' ∈ U := hx'.mem_open U.isOpen hwU
    rw [Scheme.mem_basicOpen W f x' hx'U] at hxb
    have hnu' : ¬ IsUnit ((W.presheaf.stalkSpecializes hx').hom (zz (σ ⟨nn, hwn⟩))) := by
      rw [← hf, TopCat.Presheaf.germ_stalkSpecializes_apply]; exact hxb
    rw [← hBun]; exact Set.mem_iUnion.mpr ⟨nn, (hcol ⟨nn, hwn⟩ x' hx').mpr hnu'⟩
  · have hiU : iU = homOfLE hNU := Subsingleton.elim _ _
    have hiV : iV = homOfLE hNU := Subsingleton.elim _ _
    rw [hiU, hiV] at hN
    simp only [map_mul, hres] at hN
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.chartSection
    rw [hN, mul_comm]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.UnitCriterion
