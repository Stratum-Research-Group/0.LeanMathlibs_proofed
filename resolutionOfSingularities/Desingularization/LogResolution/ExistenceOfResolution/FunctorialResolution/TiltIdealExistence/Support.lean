import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.IntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal_idealSheafOfIdeal {R : Type u} [CommRing R] (I : Ideal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (_root_.Desingularization.Blowup.specIdealSheaf I) = I := by
  ext r
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
      have := _root_.Desingularization.Blowup.specIdealSheaf_ideal_top I
      have hx2 : x ∈ (_root_.Desingularization.Blowup.specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top _⟩ := hx
      rw [this] at hx2
      exact hx2
    have h1 := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom hx'
    rw [Ideal.map_map] at h1
    have hid : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom =
        RingHom.id R := by
      ext r; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing_inv R r
    rw [hid, Ideal.map_id] at h1
    exact h1
  · intro hr
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing_inv R r⟩
    have := _root_.Desingularization.Blowup.specIdealSheaf_ideal_top I
    show _ ∈ (_root_.Desingularization.Blowup.specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top _⟩
    rw [this]
    exact Ideal.mem_map_of_mem _ hr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_zeroLocus_spec_iff {R : Type u} [CommRing R] (r : R) (y : Spec (CommRingCat.of R)) :
    y ∈ (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv r} ↔
      r ∈ y.asIdeal := by
  rw [Scheme.zeroLocus_singleton]
  have h2 := basicOpen_eq_of_affine (R := CommRingCat.of R) r
  have key : (y ∉ PrimeSpectrum.basicOpen r) ↔ r ∈ y.asIdeal := not_not
  rw [← key, Set.mem_compl_iff]
  exact (SetLike.ext_iff.mp h2 y).not

end

section

open AlgebraicGeometry CategoryTheory NNReal

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_color_of_mem_tilt_monomial {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (h : χ.IsStrictWithColours X L γ)
    (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S)
    (hx : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈ x.asIdeal) :
    ∃ m, ∃ l ∈ L m, Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) (χ.C.coord l) ∈ x.asIdeal := by
  set P := x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)})) with hPdef
  have hpP : ((p : ℕ) : χ.S) ∈ P := by
    rw [hPdef, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact zero_mem _
  have hxa : (∏ i, χ.C.coord i ^ χ.C.α i) ∈ P := hx
  have hFF : χ.C.equation p ∈ P := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]
    exact sub_mem hpP (Ideal.mul_mem_right _ _ hxa)
  haveI hxp : x.asIdeal.IsPrime := x.isPrime
  haveI hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) ≤ P := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact hFF
  set Q := P.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) with hQdef
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hQP : Q.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) = P := by
    rw [hQdef, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hker]
  let y : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) := ⟨Q, hQ⟩
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} := by
    apply SetLike.coe_injective
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq]
    exact h.2.2.2.2.1
  have hy : y ∈ (X.π.comap χ.c).support := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le, hπ, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hxa
  rw [Scheme.IdealSheafData.support_comap] at hy
  have hcy : χ.c.base y ∈ (X.π.support : Set X.V) := hy
  rw [← X.crs.2.2.2.2.2.2.2.2.2.1, Set.mem_iUnion] at hcy
  obtain ⟨m, hm⟩ := hcy
  have hcol := (h.2.2.2.2.2.2.2 m).2
  have hym : y ∈ χ.c.base ⁻¹' X.B m := hm
  rw [hcol, Set.mem_iUnion₂] at hym
  obtain ⟨l, hl, hyl⟩ := hym
  refine ⟨m, l, hl, ?_⟩
  have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_zeroLocus_spec_iff _ y).1 hyl
  have h2 : χ.C.coord l ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) := h1
  rw [hQP] at h2
  exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.support_tiltIdealSheaf_subset {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (h : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (T' : Finset χ.S) (N : ℕ) (hN : (∏ i, χ.C.coord i ^ χ.C.α i) ^ N ∈ T') :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T').support : Set tb.Vb.X) ⊆ ⋃ m, tb.colour χ.C L m := by
  intro y hy
  have h1 : y ∈ ((_root_.Desingularization.Blowup.specIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T')).comap tb.e.hom).support :=
    Scheme.IdealSheafData.support_antitone (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.le_integralClosurePow_one _) hy
  rw [Scheme.IdealSheafData.support_comap] at h1
  have h1' : tb.e.hom.base y ∈ (_root_.Desingularization.Blowup.specIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T')).support := h1
  have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le _ _).1 h1'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal_idealSheafOfIdeal] at h2
  have h3 : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) ((∏ i, χ.C.coord i ^ χ.C.α i) ^ N) ∈
      (tb.e.hom.base y).asIdeal := h2 (Ideal.subset_span ⟨_, hN, rfl⟩)
  rw [map_pow] at h3
  have h4 := (tb.e.hom.base y).isPrime.mem_of_pow_mem N h3
  obtain ⟨m, l, hl, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_color_of_mem_tilt_monomial X χ L γ h _ h4
  refine Set.mem_iUnion.2 ⟨m, ?_⟩
  show tb.e.hom.base y ∈ ⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l
  exact Set.mem_iUnion₂.2 ⟨l, hl, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_zeroLocus_spec_iff _ _).2 ht⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
