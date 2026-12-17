import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.PowDivisibleLocus
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.ExistenceOfCenter
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.SncBlowupLocalConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.InvertibleBoundaryReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem isCentredInPowDivisibleLocusOfNormLt_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.IsCentredInPowDivisibleLocusOfNormLt Λ p κ red s t φ := by
  intro hB KY _ _ _ FY FN hX hsub M J₂ hM hJ₂ hpr w hw hlt
  have hvar := FY.var
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hWW : IsOpenSubspace FY.X FY.X := ⟨le_rfl, fun R hR => LiftedSeminorms.exists_isNormalAffineChart_of_mem hvar hR⟩
  obtain ⟨hwR, -, R0, hR0, hc0⟩ := hw
  have hJ₂i : IsCoherentIdeal FY.X J₂ := hX ▸ hJ₂.1
  have hni : IsCoherentIdeal FY.X FN.π := hX ▸ FN.idl
  have hpowi : IsCoherentIdeal FY.X (idealPow FY.π M) := (hI.ops FY.idl FY.idl).2.2.1 M
  have hin0 : 0 ≤ idealNorm FY.X (idealPow FY.π M) w := by
    apply Real.sSup_nonneg
    rintro t ⟨R, -, -, f, -, rfl⟩
    exact w.nonneg f
  have hc : 0 < idealNorm FY.X FN.π w := lt_of_le_of_lt hin0 hlt
  obtain ⟨⟨f1, hf1, ef1⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.CenterIdealNorm.exists_eq_idealNorm_and_le_idealNorm_of_isCentredAt hP hI hvar hWW hni hR0 hc0
  have hf1R : f1 ∈ w.R := hc0.1 ((hI.at_pt hWW hni hR0).1 hf1)
  have hf1U : IsUnitIn w.R f1 := LiftedSeminorms.isUnitIn_point_of_toFun_ne_zero hf1R (by rw [← ef1]; exact hc.ne')
  have hf1n : f1 ∈ FN.π w.R := by
    rw [hI.gen hvar hni hR0 hwR hc0.1]; exact Submodule.subset_span hf1
  have hcos := hJ₂.2.2 w.R (hX ▸ hwR)
  rw [hI.pull_self FN.var FN.idl (hX ▸ hwR)] at hcos
  obtain ⟨-, n, hn⟩ := hcos hf1n
  have h1J : (1 : KY) ∈ J₂ w.R := by
    rw [← (hI.at_pt hWW hJ₂i hwR).2.1]
    have hinv : (f1⁻¹) ^ n ∈ w.R := pow_mem hf1U.2.2 n
    have e : (1 : KY) = ((⟨_, hinv⟩ : w.R) : KY) * f1 ^ n := by
      rw [← mul_pow, inv_mul_cancel₀ hf1U.2.1, one_pow]
    rw [e, ← smul_eq_mul, ← Subalgebra.smul_def]
    exact Submodule.smul_mem _ _ hn
  have hnv := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hB hFN).isVariety_normalizedBlowup KY 0 FY FY.X J₂ hvar FY.inv hJ₂i (isHomogeneousIdeal_zero _ hJ₂i)
  obtain ⟨R', ⟨hR'W, hc'⟩, -⟩ := hnv.2.2.2.2 w ⟨R0, hR0, hc0⟩ ⟨w.R, hwR, rfl, h1J⟩
  have hR'W' := hR'W
  obtain ⟨R00, hR00, -, -, -, -, -, -, hdom⟩ := hR'W'
  have hc00 : w.IsCentredAt R00 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isCentredAt_of_dominates hc' hdom
  have hloc : IsLocalSubalgebra R' := hP.cen_loc hc'
  have hpa := hI.pull_at (J := idealAdd (idealPow FY.π M) FN.π) hvar hR00 hloc hdom
  have hpm := hI.pull_at (J := idealPow FY.π M) hvar hR00 hloc hdom
  have hpn := hI.pull_at (J := FN.π) hvar hR00 hloc hdom
  obtain ⟨⟨h, hh⟩, ⟨g, hg⟩⟩ := hpr R' hR'W
  obtain ⟨⟨t, ht, et⟩, hnle⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.CenterIdealNorm.exists_eq_idealNorm_and_le_idealNorm_of_isCentredAt hP hI hvar hWW hni hR00 hc00
  have hmle := (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.CenterIdealNorm.exists_eq_idealNorm_and_le_idealNorm_of_isCentredAt hP hI hvar hWW hpowi hR00 hc00).2
  have hgen : ∀ x ∈ idealPow FY.π M R00 ∪ FN.π R00, x ∈ w.R ∧ w.v x ≤ idealNorm FY.X FN.π w := by
    rintro x (hx | hx)
    · exact ⟨hc00.1 ((hI.at_pt hWW hpowi hR00).1 hx), (hmle x hx).trans hlt.le⟩
    · exact ⟨hc00.1 ((hI.at_pt hWW hni hR00).1 hx), hnle x hx⟩
  have hall : ∀ x ∈ spanIn R' (idealAdd (idealPow FY.π M) FN.π R00), x ∈ w.R ∧ w.v x ≤ idealNorm FY.X FN.π w :=
    mem_point_and_toFun_le_of_mem_spanIn w (mem_point_and_toFun_le_one_of_isCentredAt hc') hc.le (mem_point_and_toFun_le_of_mem_spanIn w (mem_point_and_toFun_le_one_of_isCentredAt hc00) hc.le hgen)
  have hgmem : g ∈ spanIn R' (idealAdd (idealPow FY.π M) FN.π R00) := by
    rw [← hpa, hg]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨hgR, hgv⟩ := hall g hgmem
  have hhmem : h ∈ spanIn R' (FN.π R00) := by
    rw [← hpn, hh]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨hhR, -⟩ := mem_point_and_toFun_le_of_mem_spanIn w (mem_point_and_toFun_le_one_of_isCentredAt hc') hc.le
    (fun x hx => ⟨hc00.1 ((hI.at_pt hWW hni hR00).1 hx), hnle x hx⟩) h hhmem
  have htmem : t ∈ spanIn R' {h} := by
    rw [← hh, hpn]; exact Submodule.subset_span ht
  obtain ⟨s0, hs0⟩ := Submodule.mem_span_singleton.mp htmem
  rw [Subalgebra.smul_def, smul_eq_mul] at hs0
  have hs0R : (s0 : KY) ∈ w.R := hc'.1 s0.2
  have hvt : w.v t = w.v s0 * w.v h := by rw [← hs0, w.mul _ hs0R _ hhR]
  have hch : idealNorm FY.X FN.π w ≤ w.v h := by
    rw [et, hvt]
    calc w.v s0 * w.v h ≤ 1 * w.v h := mul_le_mul_of_nonneg_right (hc'.2 s0 s0.2).1 (w.nonneg _)
      _ = w.v h := one_mul _
  have hhg : h ∈ spanIn R' {g} := by
    rw [← hg, hpa]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span (Or.inr hx)) hhmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hhg
  rw [Subalgebra.smul_def, smul_eq_mul] at hr
  have hrR : (r : KY) ∈ w.R := hc'.1 r.2
  have hvr : w.v h = w.v r * w.v g := by rw [← hr, w.mul _ hrR _ hgR]
  have hrU : IsUnitIn R' (r : KY) := by
    by_contra hnU
    have hlt1 := (hc'.2 r r.2).2.mpr hnU
    have hg0 : 0 < w.v g := by
      rcases (w.nonneg g).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at hvr; linarith
    have : w.v r * w.v g < 1 * w.v g := mul_lt_mul_of_pos_right hlt1 hg0
    linarith
  refine ⟨R', ⟨hR'W, fun f hf => ?_⟩, hc'⟩
  rw [hpm] at hf
  have hf' : f ∈ spanIn R' {g} := by
    rw [← hg, hpa]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span (Or.inl hx)) hf
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hf'
  rw [hh]
  have hgh : g = (r : KY)⁻¹ * h := by
    rw [← hr, ← mul_assoc, inv_mul_cancel₀ hrU.2.1, one_mul]
  refine Submodule.mem_span_singleton.mpr ⟨⟨(s : KY) * (r : KY)⁻¹, R'.mul_mem s.2 hrU.2.2⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul, hgh, mul_assoc]

theorem existsAdmissibleIdealSncAndPrincipal_of_logPrincipalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.ExistsAdmissibleIdealSncAndPrincipal Λ p κ red s t φ := by
  intro hB KY _ _ _ FY FN hQP hX hπ hAN M hM
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hFNQuasiProjective : IsQuasiProjective FN.X := by rw [hX]; exact hQP
  have hYi : IsCoherentIdeal FN.X FY.π := hX ▸ FY.idl
  have hpow := ((hI.ops hYi hYi).2.2.1 M)
  have hadd := (hI.ops hpow FN.idl).2.1
  have hIz : IdealsCosupportedInBoundary FN.toEquivariantBoundaryVariety ![FY.π, idealAdd (idealPow FY.π M) FN.π] := by
    intro i
    fin_cases i
    · refine ⟨hYi, fun R hR f hf => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BoundaryIdealRadical.mem_radicalIn_of_mem (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BoundaryIdealRadical.boundaryIdeal_subset FN.toEquivariantBoundaryVariety hR hf)
        (hπ R (hX ▸ hR) hf)⟩
    · refine ⟨hadd, fun R hR f hf => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BoundaryIdealRadical.mem_radicalIn_of_mem (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BoundaryIdealRadical.boundaryIdeal_subset FN.toEquivariantBoundaryVariety hR hf) ?_⟩
      exact Submodule.subset_span (Or.inr hf)
  obtain ⟨J, hJ, hR⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationOfInvertibleBoundary.logPrincipalizationNearBoundary_of_structures Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN) hE hB KY
    FN.toEquivariantBoundaryVariety FN.pe FN.boundaryContainsParameters hFNQuasiProjective hAN 2 _ hIz
  refine ⟨J, hJ, fun R hR' => ?_⟩
  rw [← hX] at hR' ⊢
  refine ⟨?_, (hR R hR').2 0, (hR R hR').2 1⟩
  by_cases h1 : (1 : KY) ∈ pullback FN.X FN.π R
  · exact LogCoordinates.isStrictNormalCrossingsPrincipal_of_one_mem_pullback FN.toEquivariantBoundaryVariety hJ.1 hJ.2.2 hR' h1
  · exact (hR R hR').1 h1

theorem hasStructureNearPointsWithIdealNormPos_of_logPrincipalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.HasStructureNearPointsWithIdealNormPos Λ p κ red s t φ := by
  intro hB KY _ _ _ FY FN hQP _hFp hX hπ hsnc w hw hn
  have hAllN : HasStructureNearEveryPoint FN.toEquivariantBoundaryVariety :=
    hasStructureNearOfNormalizedBlowupSnc_of_finiteNormalization Λ p κ red s t φ hFN hB KY FN.toEquivariantBoundaryVariety (by rw [hX]; exact hsnc)
  obtain ⟨M, hM, U, hU, hwU, hUL⟩ := existsOpenNormPowLtIdealNorm Λ p κ red s t φ hB KY FY FN.toEquivariantBoundaryVariety hX hπ w hw hn
  obtain ⟨J₂, hJ₂, h₂⟩ := existsAdmissibleIdealSncAndPrincipal_of_logPrincipalization Λ p κ red s t φ hFN hE hB KY FY FN hQP hX hπ hAllN M hM
  obtain ⟨M₀, hM₀⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).piPow KY 0 FN.toEquivariantBoundaryVariety J₂ hJ₂
  have ha : 0 < M₀ + 1 := Nat.succ_pos _
  have hpa : ∀ R ∈ FY.X, idealPow FN.π (M₀ + 1) R ⊆ J₂ R :=
    fun R hR => hM₀ (M₀ + 1) (Nat.le_succ _) R (hX ▸ hR)
  obtain ⟨hVo, hVs⟩ := powDivisibleLocusIsOpenAndSnc_of_finiteNormalization Λ p κ red s t φ hFN hB KY FY FN.toEquivariantBoundaryVariety hX hπ M J₂ hM hJ₂
    (fun R hR => ⟨(h₂ R hR).1, (h₂ R hR).2.1⟩)
  obtain ⟨hJ₃, hsub⟩ := isAdmissibleAddPowAndContainsPowDivisibleLocus Λ p κ red s t φ hB KY FY FN.toEquivariantBoundaryVariety hX hπ M (M₀ + 1) J₂ hM ha hJ₂ hpa
  have hcen := isCentredInPowDivisibleLocusOfNormLt_of_finiteNormalization Λ p κ red s t φ hFN hB KY FY FN.toEquivariantBoundaryVariety hX hπ M J₂ hM hJ₂
    (fun R hR => ⟨(h₂ R hR).1.2, (h₂ R hR).2.2⟩)
  obtain ⟨R0, hR0, -⟩ := hcen w hw.1 (hUL w ⟨hwU, hw⟩)
  refine ⟨⟨normalizedBlowup FY.X (idealAdd J₂ (idealPow FY.π (M * (M₀ + 1)))), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.powDivisibleLocus M FY.π FN.π (normalizedBlowup FY.X J₂) FY.X,
    ⟨_, hJ₃, rfl⟩, ⟨hsub, hVo.2⟩, ⟨R0, hR0⟩, NormalizationAtCenters.isCoveredByHomogeneousCharts_zero _ hVo.2, hVs⟩, ?_⟩
  refine ⟨Set.singleton_subset_iff.mpr hw, U, hU, Set.singleton_subset_iff.mpr hwU, ?_⟩
  rintro w' ⟨hw'U, hw'L⟩
  obtain ⟨R, hR, hc⟩ := hcen w' hw'L.1 (hUL w' ⟨hw'U, hw'L⟩)
  exact ⟨hw'L.1.1, hw'L.1.2.1, R, hR, hc⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
