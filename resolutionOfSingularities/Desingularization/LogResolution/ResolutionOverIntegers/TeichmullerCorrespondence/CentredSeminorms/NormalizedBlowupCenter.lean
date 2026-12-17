import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.Modifications
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayIntegrality
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace NormalizedBlowupCenter
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isNormal_away {R : Subalgebra k K} {g : K} (hRn : IsNormal R) (hgR : g ∈ R) (hg0 : g ≠ 0) :
    IsNormal (away R g) := by
  intro x hx
  obtain ⟨N, hN⟩ := AwayLocalization.exists_pow_mul_isIntegral_of_isIntegral_away hgR hg0 hx
  exact (AwayLocalization.mem_away_iff hgR hg0).2 ⟨N, hRn _ hN⟩

end NormalizedBlowupCenter

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizedBlowupCenter in
theorem normalizedBlowupValuativeCriterion_of_properties (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) :
    NormalizedBlowupValuativeCriterion k := by
  intro K _ _ _ O' J w hO hJ hc hpos
  obtain ⟨R, hR, hwR⟩ := hc
  obtain ⟨A, hA, hRA, hAO⟩ := hV.pt hO hR
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, -⟩, hJS⟩ := hJ A hA hAO
  have hAR : A ≤ R := NormalizedBlowupCalculus.le_of_mem_spec hB hRA
  have hSR : S ⊆ R := fun x hx => hAR (hSA hx)
  have hJR : J R = spanIn R S := hJS R hRA
  obtain ⟨⟨g, hgS, hg⟩, hle⟩ := hP.norm hO hR hwR hSf ⟨f0, hf0S⟩ hSR hJR
  have hvg : 0 < w.v g := hg ▸ hpos
  have hgR : g ∈ R := hSR hgS
  have hgw : g ∈ w.R := hwR.1 hgR
  have hgU : IsUnitIn w.R g := by
    by_contra h
    exact hvg.ne' ((w.supp g hgw).2 h)
  have hg0 : g ≠ 0 := hgU.2.1
  have hRn : IsNormal R := NormalizedBlowupCalculus.isNormal_of_mem hB hV hO hR
  have hblc_away : normalizedBlowupChart R S g ≤ away R g :=
    NormalizedBlowupProperties.normalizedBlowupChart_le hB (AwayLocalization.le_away R g) (isNormal_away hRn hgR hg0) (fun x hx => by
      rw [div_eq_mul_inv]; exact mul_mem (AwayLocalization.le_away R g (hSR hx)) (AwayLocalization.inv_mem_away R g))
  have haw : away R g ≤ w.R := AwayLocalization.away_le hwR.1 hgU.2.2
  have hC0 : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / g) '' S) ≤ NormalizedBlowupCalculus.closedUnitBall w := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact ⟨hwR.1 hx, (hwR.2 x hx).1⟩
    · have htR : t ∈ w.R := hwR.1 (hSR ht)
      have hq : t / g ∈ w.R := by rw [div_eq_mul_inv]; exact mul_mem htR hgU.2.2
      refine ⟨hq, ?_⟩
      have e : w.v t = w.v (t / g) * w.v g := by
        rw [← w.mul _ hq _ hgU.1, div_mul_cancel₀ _ hg0]
      have ht' : w.v t ≤ w.v g := by
        have := hle t (by rw [hJR]; exact NormalizedBlowupProperties.subset_spanIn R S ht)
        rwa [hg] at this
      nlinarith [w.nonneg (t / g)]
  have hsub : ∀ x, IsIntegral (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / g) '' S)) x → x ∈ w.R :=
    fun x hx => haw (hblc_away (Algebra.subset_adjoin hx))
  have hball : normalizedBlowupChart R S g ≤ NormalizedBlowupCalculus.closedUnitBall w := by
    unfold normalizedBlowupChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    exact ⟨hsub x hx, NormalizedBlowupCalculus.localSeminorm_le_one_of_isIntegral w hC0 (hsub x hx) hx⟩
  obtain ⟨R', hR'sp, hwR'⟩ := hP.cen_ex (A := normalizedBlowupChart R S g) (fun x hx => (hball hx).1) (fun f hf => (hball hf).2)
  have h := (hN.at_pt hO hJ hR hJR).2 ⟨g, hgS, hg0, hR'sp⟩
  exact ⟨R', h.1, hwR'⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
