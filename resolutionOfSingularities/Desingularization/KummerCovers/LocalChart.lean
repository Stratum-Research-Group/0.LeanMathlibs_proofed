import Desingularization.KummerCovers.MonomialUniformizerChart

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem isUnit_natCast_of_charZero_residueField {O : Type u} [CommRing O] [IsLocalRing O]
    (h0 : CharZero (ResidueField O)) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  by_contra h
  have hm : (n : O) ∈ maximalIdeal O := (mem_maximalIdeal _).2 h
  have : (n : ResidueField O) = 0 := by
    rw [← map_natCast (residue O), residue_eq_zero_iff]; exact hm
  exact hn (Nat.cast_eq_zero.1 this)

theorem presheaf_map_sectionOver {R : Type u} [CommRing R] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of R)) {U U' : V.Opens}
    (hUU' : U' ≤ U) (o : R) : (V.presheaf.map (homOfLE hUU').op).hom (sectionOver g U o) = sectionOver g U' o := by
  simp only [sectionOver, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem local_chart : ExistsLocalKummerChart.{u} := by
  intro O _ _ _ h0 X f hf B hB J W π hπ ϖ hϖ m hm w hw hmonoAt
  have hchar := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isUnit_natCast_of_charZero_residueField h0
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hwU0, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  letI : Algebra O Γ(W, U0) := (sectionOver (π ≫ f) U0).toAlgebra
  have hft : Algebra.FiniteType O Γ(W, U0) := by
    have : IsProper π := hπ.2.2.1
    have : LocallyOfFiniteType f := hf.2.1
    have hLE := HasRingHomProperty.appLE @LocallyOfFiniteType (π ≫ f) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U0, hU0⟩ (by simp)
    have hinv : RingHom.FiniteType (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom :=
      RingHom.FiniteType.of_surjective _ fun r => ⟨(Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom r, by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]⟩
    have h2 := RingHom.FiniteType.comp hLE hinv
    exact h2
  letI := W.presheaf.algebra_section_stalk ⟨w, hwU0⟩
  have hloc0 := hU0.isLocalization_stalk ⟨w, hwU0⟩
  obtain ⟨n, xs, a, es, hreg, ha, hgerm⟩ := hmonoAt
  have hgerm0 : algebraMap Γ(W, U0) (W.presheaf.stalk w) (algebraMap O Γ(W, U0) ϖ) =
      (W.presheaf.germ ⊤ w trivial).hom (globalSection (π ≫ f) ϖ) := by
    show (W.presheaf.germ U0 w hwU0).hom ((W.presheaf.map (homOfLE le_top).op).hom (globalSection (π ≫ f) ϖ)) = _
    exact TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE le_top) w hwU0 _
  have hmono : algebraMap Γ(W, U0) (W.presheaf.stalk w) (algebraMap O Γ(W, U0) ϖ) = es * ∏ i, xs i ^ a i := by
    rw [hgerm0, hgerm]
  have h𝔪 : algebraMap O Γ(W, U0) ϖ ∈ (hU0.primeIdealOf ⟨w, hwU0⟩).asIdeal := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (W.presheaf.stalk w) (hU0.primeIdealOf ⟨w, hwU0⟩).asIdeal,
      hgerm0, mem_maximalIdeal]
    intro hu
    have hwb : w ∈ W.basicOpen (globalSection (π ≫ f) ϖ) := (Scheme.mem_basicOpen W (U := ⊤) _ w trivial).2 hu
    have e1 := Scheme.preimage_basicOpen (π ≫ f) (U := ⊤) ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom ϖ)
    have hwb' : w ∈ (π ≫ f) ⁻¹ᵁ (Spec (CommRingCat.of O)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom ϖ) := by
      rw [e1]; exact hwb
    rw [basicOpen_eq_of_affine] at hwb'
    have h1 : (π ≫ f) w ∈ PrimeSpectrum.basicOpen ϖ := hwb'
    have h2 : ϖ ∉ ((π ≫ f) w).asIdeal := h1
    rw [hw] at h2
    exact h2 ((mem_maximalIdeal _).2 hϖ.not_isUnit)
  obtain ⟨h, hh, H⟩ := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.exists_chartData_of_monomial_uniformizer hchar hϖ (ChartRing := Γ(W, U0)) (S := W.presheaf.stalk w)
    (hU0.primeIdealOf ⟨w, hwU0⟩).asIdeal n xs a es hreg.1 hreg.2 ha hmono h𝔪
  have hwU1 : w ∈ W.basicOpen h := (Scheme.mem_basicOpen W h w hwU0).2
    ((IsLocalization.AtPrime.isUnit_to_map_iff (W.presheaf.stalk w) (hU0.primeIdealOf ⟨w, hwU0⟩).asIdeal h).2 hh)
  have hU1 : IsAffineOpen (W.basicOpen h) := hU0.basicOpen h
  letI : Algebra O Γ(W, W.basicOpen h) := (sectionOver (π ≫ f) (W.basicOpen h)).toAlgebra
  have : IsLocalization.Away h Γ(W, W.basicOpen h) := hU0.isLocalization_basicOpen h
  have : IsScalarTower O Γ(W, U0) Γ(W, W.basicOpen h) := IsScalarTower.of_algebraMap_eq fun o => by
    show (sectionOver (π ≫ f) (W.basicOpen h)) o =
      (W.presheaf.map (homOfLE (W.basicOpen_le h)).op).hom (sectionOver (π ≫ f) U0 o)
    exact (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.presheaf_map_sectionOver _ _ o).symm
  letI := W.presheaf.algebra_section_stalk ⟨w, hwU1⟩
  have : IsScalarTower Γ(W, U0) Γ(W, W.basicOpen h) (W.presheaf.stalk w) :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE (W.basicOpen_le h)) w hwU1 z).symm
  have hloc1 := hU1.isLocalization_stalk ⟨w, hwU1⟩
  obtain ⟨g, hg, H'⟩ := H Γ(W, W.basicOpen h) (hU1.primeIdealOf ⟨w, hwU1⟩).asIdeal
  have hwU : w ∈ W.basicOpen g := (Scheme.mem_basicOpen W g w hwU1).2
    ((IsLocalization.AtPrime.isUnit_to_map_iff (W.presheaf.stalk w) (hU1.primeIdealOf ⟨w, hwU1⟩).asIdeal g).2 hg)
  have hU : IsAffineOpen (W.basicOpen g) := hU1.basicOpen g
  letI : Algebra O Γ(W, W.basicOpen g) := (sectionOver (π ≫ f) (W.basicOpen g)).toAlgebra
  have : IsLocalization.Away g Γ(W, W.basicOpen g) := hU1.isLocalization_basicOpen g
  have : IsScalarTower O Γ(W, W.basicOpen h) Γ(W, W.basicOpen g) := IsScalarTower.of_algebraMap_eq fun o => by
    show (sectionOver (π ≫ f) (W.basicOpen g)) o =
      (W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom (sectionOver (π ≫ f) (W.basicOpen h) o)
    exact (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.presheaf_map_sectionOver _ _ o).symm
  obtain ⟨r, s, d, a', u, x, y, v, hcd⟩ := H' Γ(W, W.basicOpen g)
  exact ⟨⟨W.basicOpen g, hU⟩, hwU, r, s, d, a', u, x, y, v, hcd⟩

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
