import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.CenteredResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NonRegularLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.SpecIdealSheaf

variable {B : Type u} [CommRing B]

theorem specIdealSheaf_mul (I J : Ideal B) : Desingularization.Blowup.specIdealSheaf (I * J) = Desingularization.Blowup.specIdealSheaf I * Desingularization.Blowup.specIdealSheaf J := by
  rw [Desingularization.Blowup.specIdealSheaf_eq_ofIdealTop, Desingularization.Blowup.specIdealSheaf_eq_ofIdealTop, Desingularization.Blowup.specIdealSheaf_eq_ofIdealTop, Ideal.map_mul, Scheme.IdealSheafData.ofIdealTop_mul]

theorem exists_specIdealSheaf_eq (K : (Spec (CommRingCat.of B)).IdealSheafData) : ∃ I : Ideal B, Desingularization.Blowup.specIdealSheaf I = K := by
  refine ⟨(K.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom, ?_⟩
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem mem_support_specIdealSheaf_iff (I : Ideal B) (x : Spec (CommRingCat.of B)) :
    x ∈ (Desingularization.Blowup.specIdealSheaf I).support ↔ I ≤ PrimeSpectrum.asIdeal x := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) (by trivial),
    Desingularization.Blowup.specIdealSheaf_ideal_top, Scheme.mem_zeroLocus_iff]
  have key : ∀ f : B, x ∈ (Spec (CommRingCat.of B)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom f) ↔
      f ∉ PrimeSpectrum.asIdeal x := by
    intro f
    have := basicOpen_eq_of_affine (R := CommRingCat.of B) f
    rw [this]; rfl
  constructor
  · intro h f hf
    have := h _ (Ideal.mem_map_of_mem _ hf)
    rw [key] at this
    exact not_not.mp this
  · intro h g hg
    have hs : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom := fun g => ⟨_, by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]; rfl⟩
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 hg
    rw [key]
    exact not_not.mpr (h hf)

theorem exists_pow_mem_of_support_subset_zeroLocus (I : Ideal B) (π : B) (h : ((Desingularization.Blowup.specIdealSheaf I).support : Set _) ⊆ zeroLocus π) :
    ∃ M, π ^ M ∈ I := by
  have : π ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ⟩
    exact h ((mem_support_specIdealSheaf_iff I (⟨Q, hQ⟩ : PrimeSpectrum B)).2 hIQ)
  exact this

theorem isRegularLocalRing_localization_of_not_mem_nonRegularLocus {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U) (Q : PrimeSpectrum Γ(Y, U))
    (h : hU.fromSpec Q ∉ nonRegularLocus Y) : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) := by
  have hr : IsRegularLocalRing (Y.presheaf.stalk (hU.fromSpec Q)) := not_not.mp h
  have hy : hU.fromSpec Q ∈ U := by
    have : hU.fromSpec Q ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rwa [hU.range_fromSpec] at this
  let A : Algebra Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec Q)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨hU.fromSpec Q, hy⟩ : U)
  have hl : @IsLocalization _ _ Q.asIdeal.primeCompl (Y.presheaf.stalk (hU.fromSpec Q)) _ A :=
    hU.isLocalization_stalk' Q hy
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.asIdeal.primeCompl (Y.presheaf.stalk (hU.fromSpec Q)) (Localization.AtPrime Q.asIdeal)).toRingEquiv

theorem preimage_support_eq_zeroLocus_of_ideal_eq_span {Y : Scheme.{u}} (E : Y.IdealSheafData) (U : Y.affineOpens) (π : Γ(Y, U.1))
    (h : E.ideal U = Ideal.span {π}) : U.2.fromSpec.base ⁻¹' (E.support : Set Y) = zeroLocus (B := Γ(Y, U.1)) π := by
  ext Q
  have hy : U.2.fromSpec Q ∈ U.1 := by
    have : U.2.fromSpec Q ∈ Set.range U.2.fromSpec := ⟨_, rfl⟩
    rwa [U.2.range_fromSpec] at this
  show U.2.fromSpec Q ∈ E.support ↔ π ∈ PrimeSpectrum.asIdeal Q
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hy, h]
  show Q ∈ U.2.fromSpec ⁻¹' Y.zeroLocus (U := U.1) ((Ideal.span {π} : Ideal Γ(Y, U.1)) : Set Γ(Y, U.1)) ↔ _
  rw [U.2.fromSpec_preimage_zeroLocus]
  exact (Ideal.span_singleton_le_iff_mem (I := PrimeSpectrum.asIdeal Q))

theorem exists_surjective_map_tVarOverPowerSeries_mem_ideal (κ : Type u) [Field κ] (m : ℕ) {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of (FormalPowerSeriesRing κ m)))
    [LocallyOfFiniteType f] (U : Y.affineOpens) :
    ∃ (N : ℕ) (φ : MvPolynomialOverPowerSeries κ m N →+* Γ(Y, U.1)), Function.Surjective φ ∧ ∀ (i : Fin m) (E : Y.IdealSheafData),
      (Desingularization.Blowup.specIdealSheaf (Ideal.span {(MvPowerSeries.X i : FormalPowerSeriesRing κ m)})).comap f ≤ E → φ (tVarOverPowerSeries κ N i) ∈ E.ideal U := by
  have e : U.1 ≤ f ⁻¹ᵁ ⊤ := le_top
  have h1 : (f.appLE ⊤ U.1 e).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨⊤, isAffineOpen_top _⟩ U e
  have hs : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of (FormalPowerSeriesRing κ m))).inv.hom := fun g => ⟨_, by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]; rfl⟩
  let ψ : FormalPowerSeriesRing κ m →+* Γ(Y, U.1) := (f.appLE ⊤ U.1 e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (FormalPowerSeriesRing κ m))).inv.hom
  have h2 : ψ.FiniteType := h1.comp (RingHom.FiniteType.of_surjective _ hs)
  let _ := ψ.toAlgebra
  have h3 : Algebra.FiniteType (FormalPowerSeriesRing κ m) Γ(Y, U.1) := h2
  obtain ⟨N, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h3
  refine ⟨N, φ.toRingHom, hφ, fun i E hE => ?_⟩
  have h4 : φ.toRingHom (tVarOverPowerSeries κ N i) = ψ (MvPowerSeries.X i) := φ.commutes _
  rw [h4]
  refine hE U ?_
  refine Scheme.IdealSheafData.appLE_mem_comap_ideal _ f ⟨⊤, isAffineOpen_top _⟩ U e ?_
  rw [Desingularization.Blowup.specIdealSheaf_ideal_top]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

theorem isLocallyResolvableAt_of_isOpenImmersion {V Y : Scheme.{u}} (h : V ⟶ Y) [IsOpenImmersion h] (Z : Set Y) (v : V)
    (hv : IsLocallyResolvableAt V (h.base ⁻¹' Z) v) : IsLocallyResolvableAt Y Z (h v) := by
  obtain ⟨B, _, j, _, π, ⟨x, hx⟩, hZ, hL⟩ := hv
  refine ⟨B, inferInstance, j ≫ h, inferInstance, π, ⟨x, ?_⟩, ?_, hL⟩
  · rw [← hx]; exact Scheme.Hom.comp_apply _ _ _
  · rw [← hZ]; ext y
    show (j ≫ h) y ∈ Z ↔ h (j y) ∈ Z
    rw [Scheme.Hom.comp_apply]

theorem isNoetherian_of_isBlowupAlongIdealSheaf {X X' : Scheme.{u}} [IsNoetherian X] {π : X' ⟶ X} {J : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) :
    IsNoetherian X' := by
  have := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf h
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

theorem nonRegularLocus_subset_preimage_of_isBlowupAlongIdealSheaf {X X' : Scheme.{u}} {π : X' ⟶ X} {J : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) {Z : Set X}
    (hJ : (J.support : Set X) ⊆ Z) (hs : nonRegularLocus X ⊆ Z) : nonRegularLocus X' ⊆ π.base ⁻¹' Z := by
  intro y hy
  by_cases hc : π y ∈ J.support
  · exact hJ hc
  · have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center h y hc
    exact hs ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.mem_nonRegularLocus_iff_of_isIso π y).mp hy)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.SpecIdealSheaf
