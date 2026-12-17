import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.RegularBlowupOfLocallyGood
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution

universe u

namespace Desingularization.LogResolution.JacobianResolution.NonRegularLocusBlowup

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

theorem exists_presentation_of_affineOpen (κ : Type u) [Field κ] (m : ℕ) {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of (PowerSeriesRing κ m)))
    [LocallyOfFiniteType f] (U : Y.affineOpens) :
    ∃ (N : ℕ) (φ : PolynomialRingOverPowerSeries κ m N →+* Γ(Y, U.1)), Function.Surjective φ ∧ ∀ (i : Fin m) (E : Y.IdealSheafData),
      (Desingularization.Blowup.specIdealSheaf (Ideal.span {(MvPowerSeries.X i : PowerSeriesRing κ m)})).comap f ≤ E → φ (parameter κ N i) ∈ E.ideal U := by
  have e : U.1 ≤ f ⁻¹ᵁ ⊤ := le_top
  have h1 : (f.appLE ⊤ U.1 e).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨⊤, isAffineOpen_top _⟩ U e
  have hs : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of (PowerSeriesRing κ m))).inv.hom := fun g => ⟨_, by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]; rfl⟩
  let ψ : PowerSeriesRing κ m →+* Γ(Y, U.1) := (f.appLE ⊤ U.1 e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (PowerSeriesRing κ m))).inv.hom
  have h2 : ψ.FiniteType := h1.comp (RingHom.FiniteType.of_surjective _ hs)
  let _ := ψ.toAlgebra
  have h3 : Algebra.FiniteType (PowerSeriesRing κ m) Γ(Y, U.1) := h2
  obtain ⟨N, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h3
  refine ⟨N, φ.toRingHom, hφ, fun i E hE => ?_⟩
  have h4 : φ.toRingHom (parameter κ N i) = ψ (MvPowerSeries.X i) := φ.commutes _
  rw [h4]
  refine hE U ?_
  refine Scheme.IdealSheafData.appLE_mem_comap_ideal _ f ⟨⊤, isAffineOpen_top _⟩ U e ?_
  rw [Desingularization.Blowup.specIdealSheaf_ideal_top]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

theorem isNoetherian_of_isBlowupAlongIdealSheaf {X X' : Scheme.{u}} [IsNoetherian X] {π : X' ⟶ X} {J : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) :
    IsNoetherian X' := by
  have := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf h
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

end Desingularization.LogResolution.JacobianResolution.NonRegularLocusBlowup
