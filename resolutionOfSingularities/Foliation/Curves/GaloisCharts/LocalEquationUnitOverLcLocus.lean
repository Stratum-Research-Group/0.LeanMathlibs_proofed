import Foliation.Curves.GaloisCharts.LocalEquationRatioUnit
import Foliation.Curves.GaloisCharts.NormalModelChartsValuation
import Foliation.Curves.GlobalStep.LcLocusClosed

namespace Foliation.Curves.GaloisCharts

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem inLogCanonicalLocus_of_le [CharZero k] {D : Derivation k K K} (hD : D ≠ 0) {sX : ℕ} {AX : Fin sX → Subalgebra k K}
    (hX : IsCompleteModel k AX) (hsm : IsSmoothModel k AX) {OX R : Subalgebra k K}
    (hOX : IsLocalRingOfModel k AX OX) (hlc : InLogCanonicalLocus k D OX) (hR : IsLocalRingOfModel k AX R) (hle : OX ≤ R) :
    InLogCanonicalLocus k D R := by
  obtain ⟨-, -, h3, -⟩ := singularLocusClosedByIdeal k K D hD sX AX hX hsm
  by_contra hn
  have h1 : (1 : K) ∈ nonGoodLocusIdeal D (spaceOfAffineCharts AX) OX := by
    by_contra h
    exact ((h3 OX hOX).2 h) hlc
  exact (h1.2 R hR hle hn).2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isChart_of_fg_of_isIntegrallyClosed {A : Subalgebra k K} (hfg : A.FG) (hfr : HasFractionField k A) (hic : IsIntegrallyClosed A) :
    IsAffineChart A := by
  have : IsFractionRing A K := Localizations.isFractionRing_of_spansFractionField hfr
  refine ⟨hfg, hfr, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  rw [← hy]; exact y.2

theorem pieceEquation_isUnit_of_lcLocus [CharZero k] {D : Derivation k K K} (hD : D ≠ 0)
    {sX sW : ℕ} {AX : Fin sX → Subalgebra k K} {AW : Fin sW → Subalgebra k K} {m : ℕ}
    (hW : IsPartialResolutionSetup k D AW AX m) {A : Subalgebra k K} {G l : K} (hA : IsDeltaEquationPiece k D AW AX m A G l)
    {OX : Subalgebra k K} (hOX : IsLocalRingOfModel k AX OX) (hlc : InLogCanonicalLocus k D OX)
    (hOA : IsLocalRingOfPiece k A OX) : G ∈ OX ∧ G⁻¹ ∈ OX := by
  have hΔ := hA.2.2.2.2.1 OX hOA
  have hchart : IsAffineChart A := isChart_of_fg_of_isIntegrallyClosed hA.1 hA.2.1 hA.2.2.1
  have hRA : OX ∈ spec A := (isLocalRingOfPiece_iff_mem_spec' A OX).1 hOA
  obtain ⟨j, hOXj⟩ := (isLocalRingOfModel_iff_mem_spec AX OX).1 hOX
  have hb := subalgebraSpectrumProperties k
  have key : ∀ E : Subalgebra k K, E ∈ spec A → ringKrullDim E = 1 → OX ≤ E →
      ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) → ν G = 0 := by
    intro E hE hdim hle ν hν
    have hEW : IsLocalRingOfModel k AW E := hA.2.2.2.1 E ((isLocalRingOfPiece_iff_mem_spec' A E).2 hE)
    have hPD : IsPrimeDivisorOf k AW E := ⟨hEW, hdim⟩
    have hEloc : IsLocalSubalgebra E := (hb.val (mem_or_inv_mem_of_isNormalizedValuationOf hν)).1
    obtain ⟨R, ⟨hRs, hd⟩, -⟩ := hb.centre hEloc hle
    have hRj : R ∈ spec (AX j) := hb.trans hOXj hRs
    have hRX : IsLocalRingOfModel k AX R := (isLocalRingOfModel_iff_mem_spec AX R).2 ⟨j, hRj⟩
    have hle' : OX ≤ R := Localizations.le_of_mem_spec hRs
    have hlcR : InLogCanonicalLocus k D R := inLogCanonicalLocus_of_le hD hW.1 hW.2.1 hOX hlc hRX hle'
    have hvd : ValuationDominates ν (R : Set K) := valuationDominates_of_isNormalizedValuationOf hν (ringDominates_iff_dominates.2 hd)
    exact (hΔ.2 E hPD (fun x hx => hle hx) ν hν R hRX hvd).1 hlcR
  refine ⟨mem_of_forall_dimOne_localRing_val_nonneg hchart hRA G fun E hE hd hle ν hν => ?_,
    mem_of_forall_dimOne_localRing_val_nonneg hchart hRA G⁻¹ fun E hE hd hle ν hν => ?_⟩
  · rw [key E hE hd hle ν hν]
  · rw [← one_div]
    exact addValuation_div_nonneg_of_eq ν hΔ.1 (by rw [ν.map_one, key E hE hd hle ν hν])

end Foliation.Curves.GaloisCharts
