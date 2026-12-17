import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltAffineSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltRootsNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.untiltNorm_neg (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.max_untiltNorm_eq_max_of_sub_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {a b : WittVector p O} {t : ℝ≥0}
    (h : untiltNorm V ξ (a - b) ≤ t) : max (untiltNorm V ξ a) t = max (untiltNorm V ξ b) t := by
  obtain ⟨-, -, hadd, -⟩ := hN ξ hξ
  have h' : untiltNorm V ξ (b - a) ≤ t := by rw [← neg_sub, untiltNorm_neg V hN hξ]; exact h
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc untiltNorm V ξ a = untiltNorm V ξ (b + (a - b)) := by rw [add_sub_cancel]
      _ ≤ max (untiltNorm V ξ b) (untiltNorm V ξ (a - b)) := hadd _ _
      _ ≤ max (untiltNorm V ξ b) t := max_le_max le_rfl h
  · refine max_le ?_ (le_max_right _ _)
    calc untiltNorm V ξ b = untiltNorm V ξ (a + (b - a)) := by rw [add_sub_cancel]
      _ ≤ max (untiltNorm V ξ a) (untiltNorm V ξ (b - a)) := hadd _ _
      _ ≤ max (untiltNorm V ξ a) t := max_le_max le_rfl h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.untiltNorm_prod_pow_exponent_of_isLift (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {n : ℕ} {S : Type u} [CommRing S]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) (τ₀ : Fin n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀)
    (hξ : IsDistinguished V (j (C.definingEquation p))) :
    untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i) := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN _ hξ
  let μ : WittVector p O →* ℝ≥0 :=
    { toFun := untiltNorm V (j (C.definingEquation p)), map_one' := hunit 1 isUnit_one, map_mul' := hmul }
  show μ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i)
  rw [map_prod j, map_prod μ, map_prod V.v]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, hjw⟩ := hL.1 i hi
    congr 1
    show untiltNorm V (j (C.definingEquation p)) (j (C.coord i)) = _
    rw [hjw, hmul, hTm, hunit w hw, mul_one]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.exists_isChartForm_corresponds_of_definesSamePoint (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hAC : MonicPolynomialsHaveRoots V)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S) (hTP : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    {m : ℕ} {t : Fin m → Λ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j) (τ' : D.S →+* O)
    (jτ' : D.S →+* WittVector p O)
    (ht : IsTiltPoint V D.C τ') (hT : IsTeichmullerLift D.C τ' jτ') (hS : DefinesSamePoint j jτ' (D.C.definingEquation p)) :
    ∃ τP : TiltPoint V kb Kb, D.IsChartForm V τP τ' ∧ D.Corresponds V P τP := by
  obtain ⟨-, ⟨τ₀, hL⟩, hD, -, -⟩ := id hP
  obtain ⟨τP, hτP⟩ := hTP D τ' ht
  refine ⟨τP, hτP, j, τ', hP, hτP, ?_⟩
  apply (hCB D.n D.S hAC D.C j jτ' τ₀ τ' hL hD ht hT).2
  refine ⟨⟨0, by rw [V.v.map_zero]; exact zero_lt_one, fun s => ?_⟩, ?_⟩
  · rw [RingHom.comp_apply, ← map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (hS.2 s)]
    exact Ideal.zero_mem _
  have h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V D.C jτ' j = 0 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    apply le_antisymm _ zero_le
    refine Finset.sup_le fun i _ => ?_
    rw [((hN _ hD).2.2.2.2.1 _).2 (hS.2 _), zero_div]
  rw [h0]
  exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.pow_eq_sup_of_definesSamePoint (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hAC : MonicPolynomialsHaveRoots V)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S) (hTP : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    {m : ℕ} {t : Fin m → Λ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (hG : ∀ P τP, D.Corresponds V P τP → Gb τP = G P)
    (d : ℕ) (Tb : Finset D.Rb) (hTb : ∀ τP τ, D.IsChartForm V τP τ → Gb τP ^ d = ⨆ f ∈ Tb, τP.seminorm (f : Kb))
    (sb : D.Rb → D.S) (hsb : ∀ x, Ideal.Quotient.mk _ (sb x) = D.ιb x)
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j) (τ' : D.S →+* O)
    (jτ' : D.S →+* WittVector p O)
    (ht : IsTiltPoint V D.C τ') (hT : IsTeichmullerLift D.C τ' jτ') (hS : DefinesSamePoint j jτ' (D.C.definingEquation p)) :
    G P ^ d = ((Tb.sup fun x => V.v (τ' (sb x)) : ℝ≥0) : ℝ) := by
  obtain ⟨τP, hτP, hc⟩ := exists_isChartForm_corresponds_of_definesSamePoint V hN hAC hCB hTP D P j hP τ' jτ' ht hT hS
  rw [← hG P τP hc, hTb τP τ' hτP,
    iSup_congr fun x => iSup_congr fun _ => seminorm_eq_v_of_isChartForm V D τP τ' hτP x (sb x) (hsb x),
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.biSup_coe_eq_coe_finset_sup]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
