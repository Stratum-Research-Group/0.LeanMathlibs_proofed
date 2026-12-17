import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltMaxNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.AffineSupremumFromTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceNearTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOfUntiltRoots
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.isNear_of_definesSamePoint {n : ℕ} {S : Type u} [CommRing S] (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j jτ' : S →+* WittVector p O) (hS : DefinesSamePoint j jτ' (C.definingEquation p)) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C jτ' j :=
  ⟨0, by rw [V.v.map_zero]; exact zero_lt_one, fun s => by
    rw [RingHom.comp_apply, ← map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hS.2 s)]
    exact Ideal.zero_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.exists_tiltPoint_of_definesSamePoint (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (Mb : ℕ) (cb : Tb → Kb)
    (hcb : ((D.πRb : Kb)) ^ Mb = ∑ f : Tb, cb f * f) (hcbR : ∀ f, cb f ∈ D.Rb)
    (H1 : ∀ (P : UntiltPoint V Λ K t) τP, D.Corresponds V P τP → untiltMaxNorm P T = tiltMaxNorm τP Tb)
    (d : ℕ) (c : Kb) (hc : c ∈ D.Rb)
    (hci : c ∈ idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb))
    (cS : D.S) (hcS : Ideal.Quotient.mk _ cS = D.ιb ⟨c, hc⟩)
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j) (τ₀ : Fin D.n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀)
    (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O) (ht : IsTiltPoint V D.C τ') (hT : IsTeichmullerLift D.C τ' jτ')
    (hS : DefinesSamePoint j jτ' (D.C.definingEquation p)) :
    ∃ τP : TiltPoint V kb Kb, D.IsChartForm V τP τ' ∧ D.Corresponds V P τP ∧ τP.seminorm c = V.v (τ' cS) ∧ tiltMaxNorm τP Tb = untiltMaxNorm P T ∧
      (V.v (τ' cS) : ℝ) ≤ untiltMaxNorm P T ^ d ∧ (V.v (∏ i, τ₀ i ^ D.C.α i) : ℝ) ^ Mb ≤ untiltMaxNorm P T ∧ Corresponds V D.C j τ' := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hD : IsDistinguished V (j (D.C.definingEquation p)) := hP.2.2.1
  obtain ⟨τP, hτP, hC⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.exists_isChartForm_corresponds_of_definesSamePoint V hN hAC
    (fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.correspondenceIffNearTeichmullerLift_of_untiltNormIsValuation V n S hN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfChartPoint V Λ K kb Kb)
    D P j hP τ' jτ' ht hT hS
  have hv : τP.seminorm c = V.v (τ' cS) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ' hτP ⟨c, hc⟩ cS hcS
  have hH := (H1 P τP hC).symm
  have hr : V.v (∏ i, τ₀ i ^ D.C.α i) = V.v (boundaryMonomialAt D.C τ') := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.untiltNorm_prod_pow_exponent_of_isLift V hN D.C j τ₀ hL hD, (hN _ hD).2.2.2.2.2.2.1 _ _ (hS.2 _),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.isTeichmullerLift_apply_prod_pow_exponent D τ' jτ' hT, (hN _ hD).1]
  refine ⟨τP, hτP, hC, hv, hH, ?_, ?_, ?_⟩
  · rw [← hv, ← hH]; exact seminorm_le_tiltMaxNorm_pow_of_mem_idealIntegralClosure V D τP τ' hτP Tb hTb d c hc hci
  · rw [hr, ← hH]; exact boundaryMonomialAt_pow_le_tiltMaxNorm V D Tb hTb Mb cb hcb hcbR τP τ' hτP
  · have h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V D.C jτ' j = 0 := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
      apply le_antisymm _ bot_le
      refine Finset.sup_le fun i _ => ?_
      rw [((hN _ hD).2.2.2.2.1 _).2 (hS.2 _), zero_div]; exact le_rfl
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.correspondenceIffNearTeichmullerLift_of_untiltNormIsValuation V D.n D.S hN hAC D.C j jτ' τ₀ τ' hL hD ht hT).2
      ⟨isNear_of_definesSamePoint V D.C j jτ' hS, ?_⟩
    rw [h0]; exact bot_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.seminorm_bounds_of_isChartLift_of_split_polynomial (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (Mb : ℕ) (cb : Tb → Kb)
    (hcb : ((D.πRb : Kb)) ^ Mb = ∑ f : Tb, cb f * f) (hcbR : ∀ f, cb f ∈ D.Rb)
    (H1 : ∀ (P : UntiltPoint V Λ K t) τP, D.Corresponds V P τP → untiltMaxNorm P T = tiltMaxNorm τP Tb)
    (d : ℕ) (c : Kb) (hc : c ∈ D.Rb)
    (hci : c ∈ idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb))
    (cS : D.S) (hcS : Ideal.Quotient.mk _ cS = D.ιb ⟨c, hc⟩) (m : ℕ) (hm : m = Mb * d + 1)
    (D0 : ℕ) (hD0 : 1 ≤ D0) (a : Fin D0 → D.S) (x : D.R) (y : D.S)
    (hxy : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (a ⟨D0 - 1, by omega⟩) - D.ι x =
      Ideal.Quotient.mk _ ((∏ i, D.C.coord i ^ D.C.α i) ^ (m * D0) * y))
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j) (τ₀ : Fin D.n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀)
    (lam : Fin D0 → WittVector p O)
    (hpoly : (Polynomial.X ^ D0 + ∑ i : Fin D0, Polynomial.C (Ideal.Quotient.mk (Ideal.span {j (D.C.definingEquation p)}) (j (a i))) *
        Polynomial.X ^ (D0 - 1 - (i : ℕ)) : Polynomial (UntiltRing V (j (D.C.definingEquation p)))) =
      ∏ k : Fin D0, (Polynomial.X - Polynomial.C (Ideal.Quotient.mk (Ideal.span {j (D.C.definingEquation p)}) (lam k))))
    (hroot : ∀ k, ∃ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), IsTiltPoint V D.C τ' ∧ IsTeichmullerLift D.C τ' jτ' ∧
          DefinesSamePoint j jτ' (D.C.definingEquation p) ∧
          untiltNorm V (j (D.C.definingEquation p)) (lam k - WittVector.teichmuller p (τ' cS)) ≤ V.v (∏ i, τ₀ i ^ D.C.α i) ^ m)
    (hcov : ∀ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), IsTiltPoint V D.C τ' → IsTeichmullerLift D.C τ' jτ' →
      DefinesSamePoint j jτ' (D.C.definingEquation p) → ∃ k, untiltNorm V (j (D.C.definingEquation p)) (lam k - WittVector.teichmuller p (τ' cS)) ≤
        V.v (∏ i, τ₀ i ^ D.C.α i) ^ m) :
    P.seminorm (x : K) ≤ untiltMaxNorm P T ^ (d * D0) ∧
    ((∃ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) < untiltMaxNorm P T ^ d) → P.seminorm (x : K) < untiltMaxNorm P T ^ (d * D0)) ∧
    (P.seminorm (x : K) < untiltMaxNorm P T ^ (d * D0) → ∃ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) < untiltMaxNorm P T ^ d) ∧
    (∀ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) < untiltMaxNorm P T ^ d → ∃ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O),
      IsTiltPoint V D.C τ' ∧ IsTeichmullerLift D.C τ' jτ' ∧ DefinesSamePoint j jτ' (D.C.definingEquation p) ∧ (V.v (τ' cS) : ℝ) < untiltMaxNorm P T ^ d) ∧
    (∀ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), IsTiltPoint V D.C τ' → IsTeichmullerLift D.C τ' jτ' →
      DefinesSamePoint j jτ' (D.C.definingEquation p) →
      (V.v (τ' cS) : ℝ) < untiltMaxNorm P T ^ d → ∃ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) < untiltMaxNorm P T ^ d) := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hD : IsDistinguished V (j (D.C.definingEquation p)) := hP.2.2.1
  set t := untiltMaxNorm P T with htdef
  set r := V.v (∏ i, τ₀ i ^ D.C.α i) with hrdef
  have hr0 : (0 : ℝ) < r := by
    have : r ≠ 0 := fun h0 => hL.2.1 (V.eq_zero _ h0)
    exact_mod_cast pos_iff_ne_zero.2 this
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hL.2.2
  have PB := fun τ' jτ' ht hT hS => exists_tiltPoint_of_definesSamePoint V hAC D T Tb hTb Mb cb hcb hcbR H1 d c hc hci cS hcS
    P j hP τ₀ hL τ' jτ' ht hT hS
  obtain ⟨τ0, jτ0, ht0, hT0, hS0, -⟩ := hroot ⟨0, by omega⟩
  obtain ⟨-, -, -, -, -, -, hMb, -⟩ := PB τ0 jτ0 ht0 hT0 hS0
  have ht0' : 0 ≤ t := le_trans (pow_nonneg hr0.le _) hMb
  have hrm : (r : ℝ) ^ m < t ^ d := by
    calc (r : ℝ) ^ m = ((r : ℝ) ^ Mb) ^ d * r := by rw [hm, pow_succ, pow_mul]
      _ < ((r : ℝ) ^ Mb) ^ d * 1 := mul_lt_mul_of_pos_left hr1 (pow_pos (pow_pos hr0 _) _)
      _ = ((r : ℝ) ^ Mb) ^ d := mul_one _
      _ ≤ t ^ d := pow_le_pow_left₀ (pow_nonneg hr0.le _) hMb d
  have hmax : ∀ k (τ' : D.S →+* O),
      untiltNorm V (j (D.C.definingEquation p)) (lam k - WittVector.teichmuller p (τ' cS)) ≤ r ^ m →
      max (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) ((r : ℝ) ^ m) = max (V.v (τ' cS) : ℝ) ((r : ℝ) ^ m) := by
    intro k τ' hk
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.max_untiltNorm_eq_max_of_sub_le V hN hD hk
    rw [(hN _ hD).1] at h1
    have h2 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h1
    push_cast at h2
    exact h2
  have hroot_le : ∀ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) ≤ t ^ d := by
    intro k
    obtain ⟨τ', jτ', ht, hT, hS, hk⟩ := hroot k
    obtain ⟨-, -, -, -, -, hcv, -, -⟩ := PB τ' jτ' ht hT hS
    have h1 := hmax k τ' hk
    calc (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) ≤ max (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) ((r : ℝ) ^ m) :=
          le_max_left _ _
      _ = max (V.v (τ' cS) : ℝ) ((r : ℝ) ^ m) := h1
      _ ≤ t ^ d := max_le hcv hrm.le
  have hprod := untiltNorm_constCoeff_eq_prod_untiltNorm_roots V hN hD D0 hD0 (fun i => j (a i)) lam hpoly
  set u := untiltNorm V (j (D.C.definingEquation p)) (j (a ⟨D0 - 1, by omega⟩)) with hudef
  have hu : (u : ℝ) = ∏ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) := by
    rw [← NNReal.coe_prod]; exact congrArg _ hprod
  have hcard : (Finset.univ : Finset (Fin D0)).card = D0 := by simp
  set N := m * D0 with hNdef
  set sx := a ⟨D0 - 1, by omega⟩ - (∏ i, D.C.coord i ^ D.C.α i) ^ N * y with hsx
  have hsxm : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) sx = D.ι x := by
    rw [hsx, map_sub, ← hxy]; ring
  have hPx : P.seminorm (x : K) = (untiltNorm V (j (D.C.definingEquation p)) (j sx) : ℝ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j hP x sx hsxm
  have happ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.max_untiltNorm_eq_of_quotient_sub_eq_monomial_pow_mul V hN D j τ₀ hL hD N (s := a ⟨D0 - 1, by omega⟩)
    (s' := sx) (y := y) (by rw [hsxm]; exact hxy)
  have happ' := congrArg (fun z : ℝ≥0 => (z : ℝ)) happ
  push_cast at happ'
  rw [← hudef, ← hPx] at happ'
  have hrN : (r : ℝ) ^ N < t ^ (d * D0) := by
    rw [hNdef, pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hrm (pow_nonneg hr0.le _) (by omega)
  have hule : (u : ℝ) ≤ t ^ (d * D0) := by
    have h := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.prod_le_pow_card (Finset.univ : Finset (Fin D0))
      (fun k => (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ)) (t ^ d)
      (fun _ => NNReal.coe_nonneg _) fun k _ => hroot_le k
    rw [hcard] at h
    rw [hu, pow_mul]; exact h
  have hiff := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.lt_iff_lt_of_max_eq happ' hrN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc P.seminorm (x : K) ≤ max (P.seminorm (x : K)) ((r : ℝ) ^ N) := le_max_left _ _
      _ = max (u : ℝ) ((r : ℝ) ^ N) := happ'.symm
      _ ≤ _ := max_le hule hrN.le
  · rintro ⟨k, hk⟩
    apply hiff.1
    have h := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.prod_lt_pow_card (Finset.univ : Finset (Fin D0))
      (fun k => (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ)) (t ^ d)
      (fun _ => NNReal.coe_nonneg _) (fun k _ => hroot_le k) k (Finset.mem_univ _) hk
    rw [hcard] at h
    rw [hu, pow_mul]; exact h
  · intro hx
    have h1 := hiff.2 hx
    by_contra hall
    push Not at hall
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.pow_card_le_prod (Finset.univ : Finset (Fin D0))
      (fun k => (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ)) (t ^ d)
      (pow_nonneg ht0' _) fun k _ => hall k
    rw [hcard, ← hu, ← pow_mul] at h2
    exact absurd h1 (not_lt.2 h2)
  · intro k hk
    obtain ⟨τ', jτ', ht, hT, hS, hk'⟩ := hroot k
    exact ⟨τ', jτ', ht, hT, hS, (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.lt_iff_lt_of_max_eq (hmax k τ' hk') hrm).1 hk⟩
  · intro τ' jτ' ht hT hS hlt
    obtain ⟨k, hk⟩ := hcov τ' jτ' ht hT hS
    exact ⟨k, (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.lt_iff_lt_of_max_eq (hmax k τ' hk) hrm).2 hlt⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt
