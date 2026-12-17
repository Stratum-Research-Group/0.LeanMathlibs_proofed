import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltNormComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.max_v_eq_max_of_sub_eq_mul (V : PerfectCompleteValuation p O) {a b e y : O} {r : ℝ≥0} (hab : a - b = e * y) (he : V.v e ≤ r) :
    max (V.v a) r = max (V.v b) r := by
  have hd : V.v (a - b) ≤ r := by
    rw [hab, map_mul]
    exact le_trans (mul_le_of_le_one_right zero_le (V.le_one y)) he
  have hd' : V.v (b - a) ≤ r := by rw [← neg_sub, Valuation.map_neg]; exact hd
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc V.v a = V.v (b + (a - b)) := by rw [add_sub_cancel]
      _ ≤ max (V.v b) (V.v (a - b)) := V.v.map_add _ _
      _ ≤ max (V.v b) r := max_le_max le_rfl hd
  · refine max_le ?_ (le_max_right _ _)
    calc V.v b = V.v (a + (b - a)) := by rw [add_sub_cancel]
      _ ≤ max (V.v a) (V.v (b - a)) := V.v.map_add _ _
      _ ≤ max (V.v a) r := max_le_max le_rfl hd'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.nontrivial (V : PerfectCompleteValuation p O) : Nontrivial O := by
  have _ := V
  exact CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.fractionNorm_algebraMap (V : PerfectCompleteValuation p O) (c : O) : fractionNorm V (algebraMap O (FractionRing O) c) = V.v c := by
  have := nontrivial V
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) (algebraMap O (FractionRing O) c)
  rw [← map_mul] at hs
  have h := (IsLocalization.injective (FractionRing O) (le_refl (nonZeroDivisors O))) hs
  have hd : V.v ((IsLocalization.sec (nonZeroDivisors O) (algebraMap O (FractionRing O) c)).2 : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)
  unfold fractionNorm
  rw [← h, map_mul, mul_div_cancel_right₀ _ hd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.untiltNorm_congr_of_span_eq (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O}
    (hs : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) : untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.span_insert, Ideal.span_insert, hs]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.untiltNorm_zero (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : untiltNorm V ξ 0 = 0 := by
  apply le_antisymm _ zero_le
  exact csInf_le (OrderBot.bddBelow _)
    ⟨0, show (0 : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p 0, ξ} : Set (WittVector p O)) from
      Ideal.zero_mem _, V.v.map_zero⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.apply_eq_of_quotient_mk_eq (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τ : D.S →+* O) {s s' : D.S}
    (h : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) s = Ideal.Quotient.mk _ s') : τ s = τ s' := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have : τ s - τ s' = 0 := by
    rw [← map_sub, hz, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  exact sub_eq_zero.1 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.seminorm_eq_untiltNorm_of_isChartLift (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {m : ℕ} {t : Fin m → Λ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j) (f : D.R) (s : D.S)
    (hs : Ideal.Quotient.mk _ s = D.ι f) :
    P.seminorm (f : K) = (untiltNorm V (j (D.C.definingEquation p)) (j s) : ℝ) := by
  obtain ⟨h, -, -, hspan, hη⟩ := hP
  unfold UntiltPoint.seminorm
  rw [dif_pos (h f), hη f s hs, UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN P.dist,
    UntiltFieldNorm.untiltRingNorm_mk V P.ξ hN P.dist, untiltNorm_congr_of_span_eq V hspan.symm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.seminorm_eq_v_of_isChartForm (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartForm V τP τ) (x : D.Rb) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ιb x) :
    τP.seminorm (x : Kb) = (V.v (τ s) : ℝ) := by
  obtain ⟨h, -, hη⟩ := hτ
  unfold TiltPoint.seminorm
  rw [dif_pos (h x), hη x s hs, fractionNorm_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.isTeichmullerLift_apply_prod_pow_exponent (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τ : D.S →+* O) (jτ : D.S →+* WittVector p O)
    (hT : IsTeichmullerLift D.C τ jτ) :
    jτ (∏ i, D.C.coord i ^ D.C.α i) = WittVector.teichmuller p (boundaryMonomialAt D.C τ) := by
  simp only [boundaryMonomialAt, map_prod, map_pow, hT.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.apply_prod_pow_exponent_eq_boundaryMonomialAt (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τ : D.S →+* O) :
    τ (∏ i, D.C.coord i ^ D.C.α i) = boundaryMonomialAt D.C τ := by
  simp only [boundaryMonomialAt, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.monomial_eq_prod {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) : C.monomial = ∏ i, C.coord i ^ C.α i := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.chartDistance_self {n : ℕ} {S : Type u} [CommRing S] (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j = 0 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  apply le_antisymm _ zero_le
  refine Finset.sup_le fun i _ => ?_
  rw [sub_self, untiltNorm_zero, zero_div]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.isNear_self {n : ℕ} {S : Type u} [CommRing S] (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j :=
  ⟨0, by rw [V.v.map_zero]; exact zero_lt_one, fun s => by
    rw [RingHom.comp_apply, sub_self]; exact Ideal.zero_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.exists_common_pow_max_untiltNorm_eq {n : ℕ} {S : Type u} [CommRing S] (V : PerfectCompleteValuation p O) (hU : UntiltNormPowEqTiltNorm V n S) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {ι : Type*} (T : Finset ι) (h : ι → S) (m : ℕ) :
    ∃ (s : ℕ) (c : ι → S), ∀ i ∈ T, ∀ (τ : S →+* O) (jτ : S →+* WittVector p O), IsTiltPoint V C τ → IsTeichmullerLift C τ jτ →
      (max (untiltNorm V (jτ (C.definingEquation p)) (jτ (h i))) (V.v (boundaryMonomialAt C τ) ^ m)) ^ (p ^ s) =
        max (V.v (τ (c i))) (V.v (boundaryMonomialAt C τ) ^ (m * p ^ s)) := by
  choose sf cf hcf using fun i => hU C (h i) m
  refine ⟨T.sup sf, fun i => cf i ^ (p ^ (T.sup sf - sf i)), fun i hi τ jτ ht hj => ?_⟩
  have hle : sf i ≤ T.sup sf := Finset.le_sup hi
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk]
  dsimp only
  rw [Nat.add_sub_cancel_left, pow_add, pow_mul, hcf i τ jτ ht hj, map_pow, map_pow,
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← pow_mul, mul_assoc]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field kb] [CharP kb p] [Field Kb]
  [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.exists_tiltAffineRing_sup_of_exists_affineRing_sup (V : PerfectCompleteValuation p O) {red₀ : Λ →+* kb} {e m : ℕ} {s₀ : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hN : UntiltNormIsValuation V)
    (hUp : ∀ (n : ℕ) (S : Type u) [CommRing S], UntiltNormPowEqTiltNorm V n S)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hB)
    (hAC : MonicPolynomialsHaveRoots V) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (G : UntiltPoint V Λ K t → ℝ)
    (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ)
    (hG : ∀ P τP, D.Corresponds V P τP → Gb τP = G P)
    (hM : ∀ P j, D.IsChartLift V P j →
      (untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) ^ M ≤ G P ∧ G P ≤ 1) :
    (∃ (d : ℕ) (T : Finset D.R), 0 < d ∧ ∀ P j, D.IsChartLift V P j → G P ^ d = ⨆ f ∈ T, P.seminorm (f : K)) →
    (∃ (d : ℕ) (Tb : Finset D.Rb), 0 < d ∧ ∀ τP τ, D.IsChartForm V τP τ → Gb τP ^ d = ⨆ f ∈ Tb, τP.seminorm (f : Kb)) := by
  classical
  rintro ⟨d, T, hd, hT⟩
  choose sf hsf using fun f : D.R => Ideal.Quotient.mk_surjective (D.ι f)
  obtain ⟨s, c, hc⟩ := exists_common_pow_max_untiltNorm_eq V (hUp D.n D.S) D.C T sf (M * d)
  choose xf yf hxy using fun f : D.R => (D.modπb (M * d * p ^ s)).1 (c f)
  choose sb hsb using fun x : D.Rb => Ideal.Quotient.mk_surjective (D.ιb x)
  refine ⟨d * p ^ s, T.image xf ∪ {D.πRb ^ (M * d * p ^ s)}, Nat.mul_pos hd (pow_pos hp.out.pos s), ?_⟩
  intro τP τ hτ
  obtain ⟨jτ, hjT, -⟩ := hTL D.n D.S D.C τ
  have htp : IsTiltPoint V D.C τ := hτ.2.1
  obtain ⟨hL, hD⟩ := hTeichmullerLiftIsChartLift D.n D.S D.C τ jτ htp hjT
  obtain ⟨P, hP⟩ := hUL hAC D jτ _ hL hD
  have hcorr : D.Corresponds V P τP := ⟨jτ, τ, hP, hτ,
    (hCB D.n D.S hAC D.C jτ jτ _ τ hL hD htp hjT).2
      ⟨isNear_self V D.C jτ, by rw [chartDistance_self]; exact zero_le⟩⟩
  rw [hG P τP hcorr]
  have hGd := hT P jτ hP
  have hM' := (hM P jτ hP).1
  have hπ : untiltNorm V (jτ (D.C.definingEquation p)) (jτ (∏ i, D.C.coord i ^ D.C.α i)) = V.v (boundaryMonomialAt D.C τ) := by
    rw [isTeichmullerLift_apply_prod_pow_exponent D τ jτ hjT]; exact (hN _ hD).1 _
  rw [hπ] at hM'
  rw [iSup_congr fun f => iSup_congr fun _ => seminorm_eq_untiltNorm_of_isChartLift V hN D P jτ hP f (sf f) (hsf f),
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.biSup_coe_eq_coe_finset_sup] at hGd
  rw [iSup_congr fun x => iSup_congr fun _ => seminorm_eq_v_of_isChartForm V D τP τ hτ x (sb x) (hsb x),
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.biSup_coe_eq_coe_finset_sup, pow_mul, hGd, ← NNReal.coe_pow]
  congr 1
  set w := V.v (boundaryMonomialAt D.C τ) with hw
  set u := fun f => untiltNorm V (jτ (D.C.definingEquation p)) (jτ (sf f)) with hu
  have hwm : w ^ (M * d) ≤ T.sup u := by
    have h1 : ((w : ℝ) ^ M) ^ d ≤ (G P) ^ d := pow_le_pow_left₀ (by positivity) hM' d
    rw [hGd, ← pow_mul] at h1
    exact_mod_cast h1
  have hQ : p ^ s ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hcf : ∀ f ∈ T, max (u f ^ p ^ s) (w ^ (M * d * p ^ s)) =
      max (V.v (τ (c f))) (w ^ (M * d * p ^ s)) := by
    intro f hf
    rw [← hc f hf τ jτ htp hjT, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← pow_mul]
  have hxf : ∀ f, max (V.v (τ (c f))) (w ^ (M * d * p ^ s)) =
      max (V.v (τ (sb (xf f)))) (w ^ (M * d * p ^ s)) := by
    intro f
    refine max_v_eq_max_of_sub_eq_mul V (e := boundaryMonomialAt D.C τ ^ (M * d * p ^ s)) (y := τ (yf f)) ?_ (by rw [map_pow])
    have h1 := hxy f
    rw [← hsb (xf f), ← map_sub] at h1
    have h2 := apply_eq_of_quotient_mk_eq D τ h1
    rw [map_sub, map_mul, map_pow, monomial_eq_prod, apply_prod_pow_exponent_eq_boundaryMonomialAt] at h2
    exact h2
  have hπb : V.v (τ (sb (D.πRb ^ (M * d * p ^ s)))) = w ^ (M * d * p ^ s) := by
    have h1 : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) (sb (D.πRb ^ (M * d * p ^ s))) =
        Ideal.Quotient.mk _ ((∏ i, D.C.coord i ^ D.C.α i) ^ (M * d * p ^ s)) := by
      rw [hsb, map_pow, D.hπb, map_pow, monomial_eq_prod]
    rw [apply_eq_of_quotient_mk_eq D τ h1, map_pow, apply_prod_pow_exponent_eq_boundaryMonomialAt, map_pow]
  calc (T.sup u) ^ p ^ s = (max (T.sup u) (w ^ (M * d))) ^ p ^ s := by rw [max_eq_left hwm]
    _ = max (T.sup fun f => max (u f ^ p ^ s) (w ^ (M * d * p ^ s))) (w ^ (M * d * p ^ s)) := by
        rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_finset_sup_eq_max_sup_max, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow,
          Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.finset_sup_pow _ _ hQ, ← pow_mul]
        simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, ← pow_mul]
    _ = max (T.sup fun f => max (V.v (τ (sb (xf f)))) (w ^ (M * d * p ^ s))) (w ^ (M * d * p ^ s)) := by
        congr 1
        exact Finset.sup_congr rfl fun f hf => (hcf f hf).trans (hxf f)
    _ = max (T.sup fun f => V.v (τ (sb (xf f)))) (w ^ (M * d * p ^ s)) :=
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_finset_sup_eq_max_sup_max _ _ _).symm
    _ = _ := by
        rw [Finset.sup_union, Finset.sup_image, Finset.sup_singleton, hπb]
        rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
