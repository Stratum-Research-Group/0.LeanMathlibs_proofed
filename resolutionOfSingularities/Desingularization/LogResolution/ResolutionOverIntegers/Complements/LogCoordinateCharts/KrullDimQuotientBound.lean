import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousUnitMultiple
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem ringKrullDim_add_ringKrullDim_quotient_le {B : Subalgebra k K} {q q0 : Ideal B} [hq : q.IsPrime] [hq0 : q0.IsPrime] (hle : q0 ≤ q) :
    ringKrullDim (localizationAt B q0) + ringKrullDim (localizationAt B q ⧸ q0.map (toLocalization B q)) ≤ ringKrullDim (localizationAt B q) := by
  have hdim0 : ringKrullDim (localizationAt B q0) = q0.height := by
    letI := (toLocalization B q0).toAlgebra
    have := isLocalization_localizationAt B q0
    exact IsLocalization.AtPrime.ringKrullDim_eq_height q0 (localizationAt B q0)
  letI := (toLocalization B q).toAlgebra
  have := isLocalization_localizationAt B q
  have hdisj : Disjoint (q.primeCompl : Set B) (q0 : Set B) :=
    Set.disjoint_left.2 fun b hb hb0 => hb (hle hb0)
  have hprime : (q0.map (algebraMap B (localizationAt B q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl _ q0 hq0 hdisj
  have hheight : (q0.map (algebraMap B (localizationAt B q))).height = q0.height :=
    IsLocalization.height_map_of_disjoint q.primeCompl q0 hdisj
  let p : PrimeSpectrum (localizationAt B q) := ⟨q0.map (algebraMap B (localizationAt B q)), hprime⟩
  have hcoh : ringKrullDim (localizationAt B q ⧸ q0.map (toLocalization B q)) = Order.coheight p := by
    rw [Order.coheight_eq_krullDim_Ici, ringKrullDim_quotient]
    have hz : PrimeSpectrum.zeroLocus ((q0.map (toLocalization B q) : Ideal (localizationAt B q)) : Set (localizationAt B q)) = Set.Ici p := by
      ext x
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_Ici]
      rfl
    rw [hz]
  have hht : (Order.height p : WithBot ℕ∞) = ringKrullDim (localizationAt B q0) := by
    rw [hdim0, ← hheight, ← PrimeSpectrum.height_eq_orderHeight]
  rw [hcoh, ← hht]
  calc (Order.height p : WithBot ℕ∞) + Order.coheight p
        = ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) := by
        push_cast; rfl
    _ ≤ ringKrullDim (localizationAt B q) := by
        unfold ringKrullDim
        rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
        exact WithBot.coe_le_coe.2 (le_iSup (fun a => Order.height a + Order.coheight a) p)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
