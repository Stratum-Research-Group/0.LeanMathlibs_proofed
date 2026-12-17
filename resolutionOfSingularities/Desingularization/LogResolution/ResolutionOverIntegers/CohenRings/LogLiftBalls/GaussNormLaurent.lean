import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentExponentShift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial {l : ℕ} (γ : Fin l → Oˣ) (J : Fin l →₀ ℤ) : WittVector p O :=
  ((∏ i, (Units.map (WittVector.teichmuller p) (γ i)) ^ (J i) : (WittVector p O)ˣ) : WittVector p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.coeff_zero_teichmullerMonomial {l : ℕ} (γ : Fin l → Oˣ) (J : Fin l →₀ ℤ) :
    (teichmullerMonomial (p := p) γ J).coeff 0 = ((∏ i, γ i ^ J i : Oˣ) : O) := by
  rw [← WittVector.constantCoeff_apply, teichmullerMonomial]
  change ((Units.map (WittVector.constantCoeff : WittVector p O →+* O).toMonoidHom
    (∏ i, (Units.map (WittVector.teichmuller p) (γ i)) ^ (J i)) : Oˣ) : O) = _
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow]
  congr 1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.sub_teichmuller_coeff_zero_mem_span (z : WittVector p O) :
    z - WittVector.teichmuller p (z.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
  rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.map_distinguishedPowerSeries {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
  simp [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

variable {V : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_sub_teichmuller_coeff_zero_lt_one (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (z : WittVector p O) :
    untiltNorm V ξ (z - WittVector.teichmuller p (z.coeff 0)) < 1 := by
  obtain ⟨-, hmul, -, -, -, hle1, -, -, -, -, hp⟩ := hN ξ hξ
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (sub_teichmuller_coeff_zero_mem_span z)
  rw [← hw, hmul]
  calc untiltNorm V ξ w * untiltNorm V ξ (p : WittVector p O) ≤ 1 * untiltNorm V ξ (p : WittVector p O) :=
        mul_le_mul_of_nonneg_right (hle1 w) (by positivity)
    _ < 1 := by rw [one_mul]; exact hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_eq_one_iff (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (z : WittVector p O) :
    untiltNorm V ξ z = 1 ↔ V.v (z.coeff 0) = 1 := by
  obtain ⟨hT, -, hadd, -, -, hle1, -⟩ := hN ξ hξ
  have hs := untiltNorm_sub_teichmuller_coeff_zero_lt_one hN hξ z
  constructor
  · intro hz
    rw [← hT]
    refine le_antisymm (hle1 _) ?_
    have h1 : untiltNorm V ξ z ≤ max (untiltNorm V ξ (z - WittVector.teichmuller p (z.coeff 0)))
        (untiltNorm V ξ (WittVector.teichmuller p (z.coeff 0))) := by
      simpa using hadd (z - WittVector.teichmuller p (z.coeff 0))
        (WittVector.teichmuller p (z.coeff 0))
    rw [hz] at h1
    rcases le_max_iff.mp h1 with h | h
    · exact absurd h (not_le.mpr hs)
    · exact h
  · intro h0
    refine le_antisymm (hle1 _) ?_
    have h1 : untiltNorm V ξ (WittVector.teichmuller p (z.coeff 0)) ≤ max (untiltNorm V ξ z)
        (untiltNorm V ξ (-(z - WittVector.teichmuller p (z.coeff 0)))) := by
      simpa using hadd z (-(z - WittVector.teichmuller p (z.coeff 0)))
    have hneg : untiltNorm V ξ (-(z - WittVector.teichmuller p (z.coeff 0))) =
        untiltNorm V ξ (z - WittVector.teichmuller p (z.coeff 0)) := by
      obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
      rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
    rw [hT, h0, hneg] at h1
    rcases le_max_iff.mp h1 with h | h
    · exact h
    · exact absurd h (not_le.mpr hs)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_teichmullerMonomial (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {l : ℕ}
    (γ : Fin l → Oˣ) (J : Fin l →₀ ℤ) : untiltNorm V ξ (teichmullerMonomial (p := p) γ J) = 1 :=
  (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 _ (Units.isUnit _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_sum_le_sup (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*}
    (S : Finset ι) (y : ι → WittVector p O) :
    untiltNorm V ξ (∑ J ∈ S, y J) ≤ S.sup fun J => untiltNorm V ξ (y J) := by
  classical
  obtain ⟨-, -, hadd, -, hzero, -⟩ := hN ξ hξ
  induction S using Finset.induction_on with
  | empty => simp [(hzero 0).mpr (Ideal.zero_mem _)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (hadd _ _).trans (max_le_max le_rfl ih)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_sum_mul_teichmullerMonomial_le (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {l : ℕ}
    (S : Finset (Fin l →₀ ℤ)) (x : (Fin l →₀ ℤ) → WittVector p O) (γ : Fin l → Oˣ) :
    untiltNorm V ξ (∑ J ∈ S, x J * teichmullerMonomial γ J) ≤ S.sup fun J => untiltNorm V ξ (x J) := by
  refine (untiltNorm_sum_le_sup hN hξ S _).trans (Finset.sup_mono_fun fun J _ => ?_)
  rw [(hN ξ hξ).2.1, untiltNorm_teichmullerMonomial hN hξ, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.exists_untiltNorm_sum_mul_teichmullerMonomial_eq (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {l : ℕ}
    (S : Finset (Fin l →₀ ℤ)) (x : (Fin l →₀ ℤ) → WittVector p O) :
    ∃ γ : Fin l → Oˣ, untiltNorm V ξ (∑ J ∈ S, x J * teichmullerMonomial γ J) = S.sup fun J => untiltNorm V ξ (x J) := by
  classical
  obtain ⟨hT, hmul, -, -, hzero, -, hcong, hdiv, hex, -, -⟩ := hN ξ hξ
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨fun _ => 1, ?_⟩
    subst hS
    simp [(hzero 0).mpr (Ideal.zero_mem _)]
  obtain ⟨J0, hJ0, hmax⟩ := Finset.exists_mem_eq_sup S hS fun J => untiltNorm V ξ (x J)
  by_cases hm0 : untiltNorm V ξ (x J0) = 0
  · refine ⟨fun _ => 1, le_antisymm (untiltNorm_sum_mul_teichmullerMonomial_le hN hξ S x _) ?_⟩
    rw [hmax, hm0]
    exact zero_le
  obtain ⟨c, hc⟩ := hex (x J0)
  have hcpos : 0 < V.v c := by rw [← hc]; exact pos_iff_ne_zero.mpr hm0
  have hz : ∀ J, ∃ z : WittVector p O,
      J ∈ S → x J - WittVector.teichmuller p c * z ∈ Ideal.span {ξ} := by
    intro J
    by_cases hJ : J ∈ S
    · obtain ⟨z, hz⟩ := hdiv (x J) (WittVector.teichmuller p c) (by
        rw [hT, ← hc, ← hmax]
        exact Finset.le_sup (f := fun J => untiltNorm V ξ (x J)) hJ)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hJ⟩
  choose z hz using hz
  have hz0 : untiltNorm V ξ (z J0) = 1 := by
    have h1 : untiltNorm V ξ (x J0) = V.v c * untiltNorm V ξ (z J0) := by
      rw [hcong (x J0) (WittVector.teichmuller p c * z J0) (hz J0 hJ0), hmul, hT]
    rw [hc] at h1
    exact ((mul_eq_left₀ hcpos.ne').mp h1.symm)
  obtain ⟨γ, hγ⟩ := exists_v_sum_mul_prod_pow_eq_one V S (fun J => (z J).coeff 0) hJ0
    ((untiltNorm_eq_one_iff hN hξ _).mp hz0)
  refine ⟨γ, ?_⟩
  have hsum : (∑ J ∈ S, x J * teichmullerMonomial γ J) - WittVector.teichmuller p c * ∑ J ∈ S, z J * teichmullerMonomial γ J ∈
      Ideal.span {ξ} := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun J hJ => ?_
    have : x J * teichmullerMonomial γ J - WittVector.teichmuller p c * (z J * teichmullerMonomial γ J) =
        (x J - WittVector.teichmuller p c * z J) * teichmullerMonomial γ J := by ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (hz J hJ)
  have hs1 : untiltNorm V ξ (∑ J ∈ S, z J * teichmullerMonomial γ J) = 1 := by
    rw [untiltNorm_eq_one_iff hN hξ, ← WittVector.constantCoeff_apply, map_sum]
    simp only [map_mul, WittVector.constantCoeff_apply, coeff_zero_teichmullerMonomial]
    exact hγ
  rw [hcong _ _ hsum, hmul, hT, hs1, mul_one, ← hc, ← hmax]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials

universe u'

variable {p : ℕ} [Fact p.Prime] {O : Type u'} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.gaussNormLaurentIsLUB_of_supEqGaussNorm (V : PerfectCompleteValuation p O) (n : ℕ) (hS : SupEqGaussNorm V n) (hN : UntiltNormIsValuation V)
    (hD : IsDistinguishedSubTeichmuller V) : GaussNormLaurentIsLUB V n := by
  intro π₀ ρ h l F hπ hρ hρ1
  have hSG := fun J => (hS π₀ ρ h (F J) hπ hρ hρ1).1
  have hdist : ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := fun ψ => by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.map_distinguishedPowerSeries]; exact hD π₀ (ψ h) hπ
  constructor
  · rintro _ ⟨⟨ε, ψ, γ⟩, ⟨hb, hr⟩, rfl⟩
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_sum_mul_teichmullerMonomial_le hN (hdist ψ) F.support (fun J => ψ (F J)) γ).trans
      (Finset.sup_mono_fun fun J _ => (hSG J).1 ⟨(ε, ψ), ⟨hb, hr⟩, rfl⟩)
  · intro bnd hbnd
    refine Finset.sup_le fun J hJ => (hSG J).2 ?_
    rintro _ ⟨⟨ε, ψ⟩, ⟨hb, hr⟩, rfl⟩
    obtain ⟨γ, hγ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.exists_untiltNorm_sum_mul_teichmullerMonomial_eq hN (hdist ψ) F.support (fun J => ψ (F J))
    have hle := hbnd ⟨(ε, ψ, γ), ⟨hb, hr⟩, rfl⟩
    refine le_trans (Finset.le_sup (f := fun J => untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (F J))) hJ) ?_
    rw [← hγ]
    exact hle

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
