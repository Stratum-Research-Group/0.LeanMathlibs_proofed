import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TranscendenceDegreeDelta
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.WeightInvariantSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

namespace DimensionFormula

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension in
theorem exists_trdeg_eq_dimAddPDegreeEq (hB : FrobeniusLiftBase Λ p κ red s t φ) (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (A : Subalgebra Λ K) (hAfg : A.FG) (hAfr : IsFractionField A) (R : Subalgebra Λ K) (hRA : R ∈ spec A)
    (hm : ∀ c ∈ maximalIdeal Λ, ¬ IsUnitIn R (algebraMap Λ K c)) :
    ∃ n : ℕ, Algebra.trdeg Λ K = n ∧ ChartDistance.DimAddPDegreeEq p R (m + 1 + n + e) := by
  have := hB.isRegularLocalRing
  have := hB.isDomain
  have hb := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  let _ := FractionRing.liftAlgebra Λ K
  have htr : Algebra.trdeg Λ K = Algebra.trdeg (FractionRing Λ) K := by
    have : Algebra.IsAlgebraic Λ (FractionRing Λ) := IsLocalization.isAlgebraic _ (nonZeroDivisors Λ)
    rw [← trdeg_add_eq Λ (FractionRing Λ) (A := K), trdeg_eq_zero, zero_add]
  obtain ⟨hl, hAR, hloc⟩ := hb.spec_iff.1 hRA
  have : IsLocalRing R := hb.loc_iff.1 hl
  have : IsLocalHom (algebraMap Λ R) := ⟨fun c hc => by
    by_contra hn
    exact hm c hn ((hb.isU_iff (algebraMap Λ R c)).2 hc)⟩
  obtain ⟨σ, hσ⟩ := hAfg
  let g : Fin σ.card → R := fun i => ⟨σ.equivFin.symm i, hAR (hσ ▸ Algebra.subset_adjoin (σ.equivFin.symm i).2)⟩
  let ψ : MvPolynomial (Fin σ.card) Λ →ₐ[Λ] R := MvPolynomial.aeval g
  have hψA : ∀ a ∈ A, ∃ q, (ψ q : K) = a := fun a ha => by
    have : A ≤ (R.val.comp ψ).range := by
      rw [← hσ]
      exact Algebra.adjoin_le fun x hx => ⟨MvPolynomial.X (σ.equivFin ⟨x, hx⟩), by simp [ψ, g]⟩
    exact this ha
  have hψ : ∀ r : R, ∃ a b, IsUnit (ψ b) ∧ r * ψ b = ψ a := fun r => by
    obtain ⟨a, ha, b, hb', hu, er⟩ := hloc r r.2
    obtain ⟨qa, rfl⟩ := hψA a ha
    obtain ⟨qb, rfl⟩ := hψA b hb'
    exact ⟨qa, qb, (hb.isU_iff _).1 hu, Subtype.ext (by push_cast; rw [er, div_mul_cancel₀ _ hu.2.1])⟩
  obtain ⟨d, gg, hd, hg, hdim⟩ := ringKrullDim_add_trdeg_residueField_eq (L := FractionRing Λ) R.val.toRingHom Subtype.val_injective
    (fun c => IsScalarTower.algebraMap_apply Λ (FractionRing Λ) K c) (fun x => by
      obtain ⟨a, ha, b, hb', h0, rfl⟩ := hAfr x
      exact ⟨⟨a, hAR ha⟩, ⟨b, hAR hb'⟩, h0, div_mul_cancel₀ _ h0⟩) ψ hψ
  let E : κ ≃+* ResidueField Λ :=
    ((Ideal.quotEquivOfEq hB.red_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hB.red_surj)).symm
  have : CharP (ResidueField Λ) p := charP_of_injective_ringHom (f := E.toRingHom) E.injective p
  have : CharP (ResidueField R) p := charP_of_injective_algebraMap (algebraMap (ResidueField Λ) _).injective p
  have : Algebra.EssFiniteType Λ R := by
    classical
    refine (Algebra.essFiniteType_iff _ _).2 ⟨Finset.univ.image g, fun r => ?_⟩
    obtain ⟨a, b, hu, er⟩ := hψ r
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨ψ b, ⟨b, rfl⟩, hu, ⟨a, er.symm⟩⟩
  have : Algebra.EssFiniteType Λ (ResidueField R) :=
    .of_surjective (IsScalarTower.toAlgHom Λ R (ResidueField R)) residue_surjective
  have : Algebra.EssFiniteType (ResidueField Λ) (ResidueField R) := .of_comp Λ _ _
  have h0 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p κ e := ⟨_, (Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_iff p _).2
    ⟨(Desingularization.LogResolution.PBasisDegree.PDegree.top_le_span_pMonomial_iff p _).1 hB.pbasis.2.ge, (Desingularization.LogResolution.PBasisDegree.PDegree.linearIndependent_pMonomial_iff p _).1 hB.pbasis.1⟩⟩
  obtain ⟨b, hbb⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ (ResidueField R) e d (hasPDegree_of_ringEquiv E h0) hd
  refine ⟨gg, htr.trans hg, inferInstance, inferInstance, e + d, b, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DefiningEquationQuotient.isPBasis_field_of_base_isPBasis hbb, ?_⟩
  rw [Nat.cast_add, add_comm (e : WithBot ℕ∞), ← add_assoc, hdim, hB.dim]
  push_cast; rfl

theorem not_isUnitIn_of_mem_maximalIdeal (hB : FrobeniusLiftBase Λ p κ red s t φ) {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {A R : Subalgebra Λ K} (hRA : R ∈ spec A) (hp : (p : K) ∈ nonUnitsIn R)
    (ht : ∀ i, algebraMap Λ K (t i) ∈ nonUnitsIn R) : ∀ c ∈ maximalIdeal Λ, ¬ IsUnitIn R (algebraMap Λ K c) := by
  have := hB.isDomain
  have hb := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  obtain ⟨hl, -, -⟩ := hb.spec_iff.1 hRA
  have : IsLocalRing R := hb.loc_iff.1 hl
  have hle : maximalIdeal Λ ≤ (maximalIdeal R).comap (algebraMap Λ R) := by
    rw [hB.maxl, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · show algebraMap Λ R p ∈ maximalIdeal R
      rw [map_natCast]
      refine fun hu => hp.2 ?_
      have := (hb.isU_iff (p : R)).2 hu
      simpa using this
    · show algebraMap Λ R (t i) ∈ maximalIdeal R
      exact fun hu => (ht i).2 ((hb.isU_iff _).2 hu)
  exact fun c hc hu => hle hc ((hb.isU_iff (algebraMap Λ R c)).1 hu)

end DimensionFormula

theorem deltaAtEqTrdegFormula (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : DeltaAtEqTrdegFormula Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A hAfg hAfr R hRA hp ht
  obtain ⟨n, hn, h⟩ := DimensionFormula.exists_trdeg_eq_dimAddPDegreeEq hB K A hAfg hAfr R hRA (DimensionFormula.not_isUnitIn_of_mem_maximalIdeal hB hRA hp ht)
  exact ⟨n, hn, by convert h using 1; omega⟩

theorem deltaAtConstantOverParameterLocus (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : DeltaAtConstantOverParameterLocus Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A B hA1 hA2 hB1 hB2 R hR R' hR' hp ht hp' ht' n hn
  obtain ⟨k, hk, h⟩ := deltaAtEqTrdegFormula Λ p κ red ee m sb t ph hB K A hA1 hA2 R hR hp ht
  obtain ⟨k', hk', h'⟩ := deltaAtEqTrdegFormula Λ p κ red ee m sb t ph hB K B hB1 hB2 R' hR' hp' ht'
  obtain rfl : k = k' := by exact_mod_cast hk.symm.trans hk'
  rwa [LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique hn h]

theorem deltaSuccOverSimpleTranscendental (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : DeltaSuccOverSimpleTranscendental Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K' K'' _ _ _ _ _ _ _ _ T hT htop A B hA1 hA2 hB1 hB2 R hR R' hR' hp ht hp' ht' n hn
  have := hB.isDomain
  obtain ⟨k, hk, h⟩ := deltaAtEqTrdegFormula Λ p κ red ee m sb t ph hB K' A hA1 hA2 R hR hp ht
  obtain ⟨k', hk', h'⟩ := deltaAtEqTrdegFormula Λ p κ red ee m sb t ph hB K'' B hB1 hB2 R' hR' hp' ht'
  have hs := WeightZeroDescent.trdeg_eq_trdeg_add_one_of_transcendental (k := Λ) hT htop
  rw [hk, hk'] at hs
  have hkk : k' = k + 1 := by exact_mod_cast hs
  have := LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique hn h'
  convert h using 1
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
