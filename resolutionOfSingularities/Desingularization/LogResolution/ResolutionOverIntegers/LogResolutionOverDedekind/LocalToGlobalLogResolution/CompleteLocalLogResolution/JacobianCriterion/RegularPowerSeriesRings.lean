import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.JacobianCriterionNecessary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.ResolutionByBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.RegularOfFiniteProjectiveDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.MvPowerSeriesSurjection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness AlgebraicGeometry Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
universe u
namespace Desingularization.LogResolution.JacobianResolution.JacobianCriterion

theorem isRegularLocalRing_powerSeries (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsRegularLocalRing (PowerSeries R) := by
  have hk : RingHom.ker (PowerSeries.constantCoeff (R := R)) = Ideal.span {PowerSeries.X} := by
    ext x; rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  let e : (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)}) ≃+* R :=
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective fun r => ⟨PowerSeries.C r, by simp⟩)
  have hq : IsRegularLocalRing (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)}) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  have hX : (PowerSeries.X : PowerSeries R) ∈ maximalIdeal _ := fun h => by
    simpa using h.map (PowerSeries.constantCoeff (R := R))
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.RegularityOfFiniteProjectiveDimension.spanFinrank_le_quotient_add_one _ hX
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (le_trans ?_ ringKrullDim_succ_le_ringKrullDim_powerseries)
  rw [← ringKrullDim_eq_of_ringEquiv e, ← hq.spanFinrank_maximalIdeal]
  exact_mod_cast h1

theorem isRegularLocalRing_powerSeriesRing (κ : Type u) [Field κ] : ∀ m : ℕ, IsRegularLocalRing (PowerSeriesRing κ m)
  | 0 => IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) κ).toRingEquiv.symm
  | m + 1 => by
    have := isRegularLocalRing_powerSeriesRing κ m
    have := isRegularLocalRing_powerSeries (PowerSeriesRing κ m)
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv κ m).toRingEquiv.symm

theorem isRegularRing_polynomialRingOverPowerSeries (κ : Type u) [Field κ] (m N : ℕ) : IsRegularRing (PolynomialRingOverPowerSeries κ m N) := by
  have := isRegularLocalRing_powerSeriesRing κ m
  have := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing (PowerSeriesRing κ m)
  infer_instance

theorem isRegularRing_polynomialRingOverPolynomial (κ : Type u) [Field κ] (m N : ℕ) : IsRegularRing (PolynomialRingOverPolynomial κ m N) := inferInstance

variable {p : ℕ} [hp : Fact p.Prime]

theorem charP_powerSeriesRing (κ : Type u) [Field κ] [CharP κ p] (m : ℕ) : CharP (PowerSeriesRing κ m) p :=
  charP_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective p

theorem ambientRingsRegularWithPBasis : AmbientRingsRegularWithPBasis.{u} p := by
  intro κ _ _ hF m N
  have h1 := isRegularRing_polynomialRingOverPowerSeries κ m N
  have h2 := isRegularRing_polynomialRingOverPolynomial κ m N
  have := charP_powerSeriesRing (p := p) κ m
  refine ⟨inferInstance, fun q _ _ => inferInstance, fun q _ _ => inferInstance, ?_⟩
  obtain ⟨⟨e, s, hs⟩, -⟩ := PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hF
  have ha := isPBasis_mvPolynomial (σ := Fin N) (isPBasis_mvPolynomial (σ := Fin m) hs)
  have hb := isPBasis_mvPolynomial (σ := Fin N) (isPBasis_mvPowerSeries (σ := Fin m) hs)
  let E := (Fintype.equivFin ((Fin e ⊕ Fin m) ⊕ Fin N)).symm
  refine ⟨_, _, isPBasis_comp_equiv ha E, ?_⟩
  convert isPBasis_comp_equiv hb E using 1
  rw [← Function.comp_assoc]
  congr 1
  funext x
  rcases x with (x | x) | x <;> simp [mapCoeToPowerSeries]

theorem cohenStructureTheoremCharP : CohenStructureTheoremCharP.{u} p := by
  intro A _ _ _ hc hp0 _ hF
  have : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  obtain ⟨⟨e, s, hs⟩, -⟩ := PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p _ hF
  choose v hv using fun i => residue_surjective (s i)
  obtain ⟨φ, ⟨hφ, -⟩, -⟩ := PBasisProperties.pBasisLiftUniqueOfAdicComplete p (ResidueField A) A s hs (maximalIdeal A) hc (RingHom.id _) v hv
  obtain ⟨m, Φ, hΦ⟩ := CohenStructureTheorem.exists_surjective_mvPowerSeries φ (by
    rw [show (residue A).comp φ = RingHom.id _ from hφ]; exact Function.surjective_id)
  refine ⟨m, Φ, hΦ, fun i => ?_⟩
  have := IsLocalHom.of_surjective Φ hΦ
  intro h
  have h2 := (isUnit_of_map_unit Φ _ h).map (MvPowerSeries.constantCoeff (σ := Fin m) (R := ResidueField A))
  simp at h2

end Desingularization.LogResolution.JacobianResolution.JacobianCriterion
