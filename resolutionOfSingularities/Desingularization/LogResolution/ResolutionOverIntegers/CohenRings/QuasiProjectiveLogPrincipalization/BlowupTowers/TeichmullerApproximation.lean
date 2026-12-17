import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ConstantNormOfPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
universe u

namespace MonomialNormOnUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {Vp : PerfectCompleteValuation p O}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.norm_sum_lt_of_forall_lt (hCy : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {ι : Type*} (T : Finset ι)
    (f : ι → UntiltField Vp ξ) {c : NNReal} (hc : 0 < c) (h : ∀ i ∈ T, untiltFieldNorm Vp ξ (f i) < c) :
    untiltFieldNorm Vp ξ (∑ i ∈ T, f i) < c := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty, ((hCy ξ hξ).2.2.2.2.1 0).2 rfl]; exact hc
  | @insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt ((hCy ξ hξ).2.2.2.1 _ _)
        (max_lt (h a (Finset.mem_insert_self a T)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.norm_map_wittVector_le_one (hN : UntiltNormIsValuation Vp) (hCy : UntiltFieldIsValued Vp) {η : WittVector p O} (hη : IsDistinguished Vp η)
    (x : WittVector p O) : untiltFieldNorm Vp η (UntiltFieldNorm.wittToUntiltField Vp η x) ≤ 1 := by
  rw [UntiltFieldNorm.untiltFieldNorm_wittToUntiltField hCy hη]; exact (hN _ hη).2.2.2.2.2.1 x

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.norm_le_norm_of_sum_teichmuller_approx (hCy : UntiltFieldIsValued Vp) (hN : UntiltNormIsValuation Vp) {ξ ξ' : WittVector p O} (hξ : IsDistinguished Vp ξ)
    (hξ' : IsDistinguished Vp ξ') {ι : Type*} (T : Finset ι) (α : ι → WittVector p O) (b : ι → O)
    (xP : ι → UntiltField Vp ξ) (aQ xQ : ι → UntiltField Vp ξ') (gP : UntiltField Vp ξ) (gQ : UntiltField Vp ξ')
    (hb0 : ∀ i ∈ T, b i ≠ 0) (hbc : ∀ i ∈ T, Vp.v (b i) ≤ untiltFieldNorm Vp ξ gP)
    (hxP : ∀ i ∈ T, untiltFieldNorm Vp ξ (xP i - UntiltFieldNorm.wittToUntiltField Vp ξ (WittVector.teichmuller p (b i))) < Vp.v (b i))
    (hxQ : ∀ i ∈ T, untiltFieldNorm Vp ξ' (xQ i - UntiltFieldNorm.wittToUntiltField Vp ξ' (WittVector.teichmuller p (b i))) < Vp.v (b i))
    (haQ : ∀ i ∈ T, untiltFieldNorm Vp ξ' (aQ i - UntiltFieldNorm.wittToUntiltField Vp ξ' (α i)) < 1)
    (hgP : gP = ∑ i ∈ T, UntiltFieldNorm.wittToUntiltField Vp ξ (α i) * xP i) (hgQ : gQ = ∑ i ∈ T, aQ i * xQ i) :
    untiltFieldNorm Vp ξ gP ≤ untiltFieldNorm Vp ξ' gQ := by
  classical
  set c := untiltFieldNorm Vp ξ gP with hcdef
  rcases eq_or_lt_of_le (show (0:NNReal) ≤ c from zero_le) with hc0 | hcpos
  · rw [← hc0]; exact zero_le
  obtain ⟨-, -, hmul, -, h0, -, -⟩ := hCy ξ hξ
  obtain ⟨-, -, hmul', -, -, -, -⟩ := hCy ξ' hξ'
  have vpos : ∀ i ∈ T, 0 < Vp.v (b i) := fun i hi => by
    rcases eq_or_lt_of_le (show (0:NNReal) ≤ Vp.v (b i) from zero_le) with h | h
    · exact absurd (Vp.eq_zero _ h.symm) (hb0 i hi)
    · exact h
  set z : WittVector p O := ∑ i ∈ T, α i * WittVector.teichmuller p (b i) with hz
  have hP : untiltFieldNorm Vp ξ (gP - UntiltFieldNorm.wittToUntiltField Vp ξ z) < c := by
    have e : gP - UntiltFieldNorm.wittToUntiltField Vp ξ z = ∑ i ∈ T, UntiltFieldNorm.wittToUntiltField Vp ξ (α i) *
        (xP i - UntiltFieldNorm.wittToUntiltField Vp ξ (WittVector.teichmuller p (b i))) := by
      rw [hgP, hz]; simp only [UntiltFieldNorm.wittToUntiltField, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine norm_sum_lt_of_forall_lt hCy hξ T _ hcpos fun i hi => ?_
    rw [hmul]
    calc _ ≤ 1 * untiltFieldNorm Vp ξ (xP i - UntiltFieldNorm.wittToUntiltField Vp ξ (WittVector.teichmuller p (b i))) :=
          mul_le_mul_of_nonneg_right (norm_map_wittVector_le_one hN hCy hξ _) zero_le
      _ < Vp.v (b i) := by rw [one_mul]; exact hxP i hi
      _ ≤ c := hbc i hi
  have hQ : untiltFieldNorm Vp ξ' (gQ - UntiltFieldNorm.wittToUntiltField Vp ξ' z) < c := by
    have e : gQ - UntiltFieldNorm.wittToUntiltField Vp ξ' z = ∑ i ∈ T, ((aQ i - UntiltFieldNorm.wittToUntiltField Vp ξ' (α i)) * xQ i +
        UntiltFieldNorm.wittToUntiltField Vp ξ' (α i) * (xQ i - UntiltFieldNorm.wittToUntiltField Vp ξ' (WittVector.teichmuller p (b i)))) := by
      rw [hgQ, hz]; simp only [UntiltFieldNorm.wittToUntiltField, map_sum, map_mul]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine norm_sum_lt_of_forall_lt hCy hξ' T _ hcpos fun i hi => ?_
    have hxn : untiltFieldNorm Vp ξ' (xQ i) = Vp.v (b i) := by
      have := UntiltFieldNorm.untiltFieldNorm_eq_of_sub_lt hCy hN hξ' (xQ i) _
        (by rw [UntiltFieldNorm.untiltFieldNorm_wittToUntiltField hCy hξ', (hN _ hξ').1]; exact hxQ i hi)
      rw [this, UntiltFieldNorm.untiltFieldNorm_wittToUntiltField hCy hξ', (hN _ hξ').1]
    refine lt_of_le_of_lt ((hCy ξ' hξ').2.2.2.1 _ _) (max_lt ?_ ?_)
    · rw [hmul', hxn]
      calc _ < 1 * Vp.v (b i) := mul_lt_mul_of_pos_right (haQ i hi) (vpos i hi)
        _ ≤ c := by rw [one_mul]; exact hbc i hi
    · rw [hmul']
      calc _ ≤ 1 * untiltFieldNorm Vp ξ' (xQ i - UntiltFieldNorm.wittToUntiltField Vp ξ' (WittVector.teichmuller p (b i))) :=
            mul_le_mul_of_nonneg_right (norm_map_wittVector_le_one hN hCy hξ' _) zero_le
        _ < Vp.v (b i) := by rw [one_mul]; exact hxQ i hi
        _ ≤ c := hbc i hi
  have hzP : untiltFieldNorm Vp ξ (UntiltFieldNorm.wittToUntiltField Vp ξ z) = c := by
    have h1 : untiltFieldNorm Vp ξ (UntiltFieldNorm.wittToUntiltField Vp ξ z - gP) < untiltFieldNorm Vp ξ gP := by
      rw [UntiltFieldNorm.untiltFieldNorm_sub_comm hCy hN hξ]; exact hP
    exact UntiltFieldNorm.untiltFieldNorm_eq_of_sub_lt hCy hN hξ _ _ h1
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hT
    have e0 : z = 0 := by rw [hz, hT, Finset.sum_empty]
    have s0 : UntiltFieldNorm.wittToUntiltField Vp ξ 0 = 0 := by simp [UntiltFieldNorm.wittToUntiltField]
    rw [e0, s0, (h0 0).2 rfl] at hzP
    exact (ne_of_lt hcpos) hzP
  obtain ⟨i₀, hi₀, hmax⟩ := T.exists_max_image (fun i => Vp.v (b i)) hTne
  have hdiv : ∀ i ∈ T, ∃ d, b i = b i₀ * d := fun i hi => Vp.dvd_of_le _ _ (hmax i hi)
  choose! d hd using hdiv
  set y : WittVector p O := ∑ i ∈ T, α i * WittVector.teichmuller p (d i) with hy
  have hzy : z = WittVector.teichmuller p (b i₀) * y := by
    rw [hz, hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
    rw [hd i hi, map_mul]; ring
  have nz : ∀ {η : WittVector p O} (hη : IsDistinguished Vp η),
      untiltFieldNorm Vp η (UntiltFieldNorm.wittToUntiltField Vp η z) = Vp.v (b i₀) * untiltNorm Vp η y := by
    intro η hη; rw [UntiltFieldNorm.untiltFieldNorm_wittToUntiltField hCy hη, hzy, (hN η hη).2.1, (hN η hη).1]
  have hyP : untiltNorm Vp ξ y = 1 := by
    have e := nz hξ; rw [hzP] at e
    have hle : untiltNorm Vp ξ y ≤ 1 := (hN ξ hξ).2.2.2.2.2.1 y
    by_contra hne
    have hlt : untiltNorm Vp ξ y < 1 := lt_of_le_of_ne hle hne
    have h2 : Vp.v (b i₀) * untiltNorm Vp ξ y < c :=
      lt_of_lt_of_le (mul_lt_of_lt_one_right (vpos i₀ hi₀) hlt) (hbc i₀ hi₀)
    rw [← e] at h2; exact lt_irrefl _ h2
  have hyQ : untiltNorm Vp ξ' y = 1 := by
    have hle : untiltNorm Vp ξ' y ≤ 1 := (hN ξ' hξ').2.2.2.2.2.1 y
    by_contra hne
    have h := UntiltFieldNorm.untiltNorm_lt_one_of_isDistinguished hN hξ' hξ y (lt_of_le_of_ne hle hne)
    rw [hyP] at h; exact lt_irrefl _ h
  have hzQ : untiltFieldNorm Vp ξ' (UntiltFieldNorm.wittToUntiltField Vp ξ' z) = c := by
    rw [nz hξ', hyQ, mul_one]; have e := nz hξ; rw [hzP, hyP, mul_one] at e; exact e.symm
  have := UntiltFieldNorm.untiltFieldNorm_eq_of_sub_lt hCy hN hξ' gQ _ (by rw [hzQ]; exact hQ)
  exact (this.trans hzQ).ge

end MonomialNormOnUnitBall
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
