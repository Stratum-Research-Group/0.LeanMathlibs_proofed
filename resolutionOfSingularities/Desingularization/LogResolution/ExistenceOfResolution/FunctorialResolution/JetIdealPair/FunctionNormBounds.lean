import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.FunctionNormBounds
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.comap_span_singleton_le_span_image {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y) (g : Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap f ≤
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop g}) := by
  set K := Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop g}) with hK
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map, Scheme.Hom.ker,
    Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.span_le,
    Set.singleton_subset_iff]
  show ((K.subschemeι ≫ f).app U).hom ((Y.presheaf.map (homOfLE le_top).op).hom g) = 0
  have hmem : f.appTop g ∈ K.ideal ⟨⊤, isAffineOpen_top X⟩ := by
    rw [hK, Scheme.IdealSheafData.ofIdealTop_ideal]
    have e : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ := by
      rw [show homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤) = 𝟙 _ from Subsingleton.elim _ _]
      exact X.presheaf.map_id _
    change _ ∈ Ideal.map (X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op).hom _
    rw [e, Ideal.map_span, Set.image_singleton]
    exact Ideal.subset_span rfl
  have hker : (K.subschemeι.app ⊤).hom (f.appTop g) = 0 := by
    have := Scheme.Hom.ideal_ker_le K.subschemeι ⟨⊤, isAffineOpen_top X⟩
    rw [Scheme.IdealSheafData.ker_subschemeι] at this
    exact this hmem
  have nat := congrArg (fun φ => φ.hom g) ((K.subschemeι ≫ f).naturality (homOfLE (le_top : U.1 ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at nat
  have h2 : ((K.subschemeι ≫ f).appTop).hom g = 0 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact hker
  rw [nat]
  erw [h2]
  exact map_zero _

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_lift_le_functionNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (g : Γ(V, ⊤))
    {Tl : χ.S} (hT : χ.IsLiftOfSection g Tl) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j g :=
  le_csSup ⟨1, by rintro r ⟨T, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _⟩ ⟨Tl, hT, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltIdealNorm_span_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (g : Γ(V, ⊤)) {Tl : χ.S} (hT : χ.IsLiftOfSection g Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) : ℝ) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le Vp χ j _ (s₀ := 0) (by rw [map_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.zero_mem_idealOfSpec _) ?_
  intro s hs
  obtain ⟨y, hy, hys⟩ := hs
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.comap_span_singleton_le_span_image χ.c g
  have hy' := hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) hy
  have e : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.map
      (homOfLE (le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p})).1 ≤ ⊤)).op = 𝟙 _ := by
    rw [show homOfLE (le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p})).1 ≤ ⊤) = 𝟙 _ from Subsingleton.elim _ _]
    exact (Spec _).presheaf.map_id _
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, e, Ideal.map_span, Set.image_singleton] at hy'
  erw [CommRingCat.hom_id, RingHom.id_apply] at hy'
  obtain ⟨a0, ha0⟩ := Ideal.mem_span_singleton'.mp hy'
  have hs' : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) Tl} := by
    rw [← hys, ← ha0, ← hT]
    have hmul := map_mul (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom a0
      (χ.c.appTop g)
    have key := Ideal.mul_mem_left (Ideal.span {((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom
      (χ.c.appTop g))}) ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom a0)
      (Ideal.subset_span rfl)
    exact (congrArg (fun z => z ∈ Ideal.span {((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom
      (χ.c.appTop g))}) hmul).mpr key
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hs'
  obtain ⟨a1, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq] at ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  have hm : j s - j a1 * j Tl ∈ Ideal.span {j (χ.C.equation p)} := by
    rw [Ideal.mem_span_singleton']
    refine ⟨-(j c), ?_⟩
    have e := congrArg j hc
    rw [map_mul, map_sub, map_mul] at e
    linear_combination -e
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp _ hm]
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le Vp _ _ _

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_monomial_le_functionNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (hs : χ.IsStrictForRootedSetup E)
    (j : χ.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction := by
  obtain ⟨Tl, hTl⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop E.boundaryFunction))
  have hT : χ.IsLiftOfSection E.boundaryFunction Tl := hTl.symm
  have hmem : Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E.boundaryIdeal.comap χ.c) := by
    rw [hs.1]
    exact Ideal.subset_span rfl
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j E.boundaryIdeal hmem
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltIdealNorm_span_le Vp χ j E.boundaryFunction hT
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_lift_le_functionNorm Vp χ j E.boundaryFunction hT
  have h4 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) : ℝ) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction : ℝ) :=
    h1.trans (h2.trans (by exact_mod_cast h3))
  exact_mod_cast h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.notMem_basicOpen_of_mem_support {Y : Scheme.{u}} (g : Γ(Y, ⊤)) (y : Y)
    (hy : y ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).support) : y ∉ Y.basicOpen g := by
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hyU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let U : Y.affineOpens := ⟨U0, hU0⟩
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hyU, Scheme.IdealSheafData.ofIdealTop_ideal,
    Ideal.map_span, Set.image_singleton, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at hy
  have h1 := hy _ rfl
  rw [Scheme.basicOpen_res] at h1
  intro h
  exact h1 ⟨hyU, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.functionNorm_boundary_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (hs : χ.IsStrictForRootedSetup E)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction < 1 := by
  obtain ⟨x, -, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ E.boundaryIdeal E.colorDivisor hs j hj
  obtain ⟨Tl, hTl⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop E.boundaryFunction))
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.notMem_basicOpen_of_mem_support E.boundaryFunction _ hx
  have h2 : x ∉ (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).basicOpen
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).appTop E.boundaryFunction) := by
    rw [← Scheme.preimage_basicOpen_top]
    exact h1
  have hc : χ.c.appTop E.boundaryFunction =
      (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv (Ideal.Quotient.mk _ Tl) := by
    rw [hTl]
    exact (Iso.hom_inv_id_apply _ _).symm
  have nat := congrArg (fun φ => φ.hom (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) Tl))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at nat
  have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).appTop E.boundaryFunction =
      (Scheme.ΓSpecIso _).inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ Tl)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hc]
    exact nat.symm
  rw [e, basicOpen_eq_of_affine] at h2
  have ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ Tl) ∈ (show PrimeSpectrum _ from x).asIdeal := by
    by_contra hn
    exact h2 hn
  have hnu : ¬ IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ Tl)) := fun hu =>
    (show PrimeSpectrum _ from x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp _ hj.2] at hnu
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ Tl)) < 1 :=
    lt_of_le_of_ne (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _) hnu
  refine lt_of_le_of_lt (csSup_le' ?_) hlt
  rintro r ⟨Tl', hTl', rfl⟩
  have hq : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) Tl' = Ideal.Quotient.mk _ Tl := hTl'.symm.trans hTl.symm
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, hq]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.FunctionNormBounds
