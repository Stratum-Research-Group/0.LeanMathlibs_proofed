import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartFormOfSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPower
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
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.untiltNorm_pow (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) (e : ℕ) :
    untiltNorm V ξ (x ^ e) = untiltNorm V ξ x ^ e := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  let μ : WittVector p O →* ℝ≥0 :=
    { toFun := untiltNorm V ξ, map_one' := hunit 1 isUnit_one, map_mul' := hmul }
  exact map_pow μ x e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.max_untiltNorm_eq_of_quotient_sub_eq_monomial_pow_mul (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (j : D.S →+* WittVector p O)
    (τ₀ : Fin D.n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀) (hD : IsDistinguished V (j (D.C.definingEquation p))) (N : ℕ) {s s' y : D.S}
    (h : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) s - Ideal.Quotient.mk _ s' =
      Ideal.Quotient.mk _ ((∏ i, D.C.coord i ^ D.C.α i) ^ N * y)) :
    max (untiltNorm V (j (D.C.definingEquation p)) (j s)) (V.v (∏ i, τ₀ i ^ D.C.α i) ^ N) =
      max (untiltNorm V (j (D.C.definingEquation p)) (j s')) (V.v (∏ i, τ₀ i ^ D.C.α i) ^ N) := by
  obtain ⟨-, hmul, -, -, -, -, hcong, -, -, -, -⟩ := hN _ hD
  refine max_untiltNorm_eq_max_of_sub_le V hN hD ?_
  rw [← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have h1 : j s - j s' - j ((∏ i, D.C.coord i ^ D.C.α i) ^ N * y) ∈ Ideal.span {j (D.C.definingEquation p)} := by
    rw [← map_sub, ← map_sub, hz, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hcong _ _ h1, map_mul, hmul, map_pow, untiltNorm_pow V hN hD, untiltNorm_prod_pow_exponent_of_isLift V hN D.C j τ₀ hL hD]
  exact mul_le_of_le_one_right zero_le ((hN _ hD).2.2.2.2.2.1 _)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.pow_eq_max_sup_untiltNorm_of_roots (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hAC : MonicPolynomialsHaveRoots V)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S) (hTP : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    {m : ℕ} {t : Fin m → Λ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ) (hG : ∀ P τP, D.Corresponds V P τP → Gb τP = G P)
    (hM : ∀ P j, D.IsChartLift V P j →
      (untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) ^ M ≤ G P ∧ G P ≤ 1)
    (d : ℕ) (Tb : Finset D.Rb) (hTb : ∀ τP τ, D.IsChartForm V τP τ → Gb τP ^ d = ⨆ f ∈ Tb, τP.seminorm (f : Kb))
    (sb : D.Rb → D.S) (hsb : ∀ x, Ideal.Quotient.mk _ (sb x) = D.ιb x) (Dx : D.Rb → ℕ)
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j) (τ₀ : Fin D.n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V D.C j τ₀)
    (lam : ∀ x, Fin (Dx x) → WittVector p O)
    (hroot : ∀ x, ∀ k, ∃ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), IsTiltPoint V D.C τ' ∧
      IsTeichmullerLift D.C τ' jτ' ∧
      DefinesSamePoint j jτ' (D.C.definingEquation p) ∧
      untiltNorm V (j (D.C.definingEquation p)) (lam x k - WittVector.teichmuller p (τ' (sb x))) ≤
        V.v (∏ i, τ₀ i ^ D.C.α i) ^ (M * d))
    (hcov : ∀ x, ∀ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), IsTiltPoint V D.C τ' → IsTeichmullerLift D.C τ' jτ' →
      DefinesSamePoint j jτ' (D.C.definingEquation p) →
      ∃ k, untiltNorm V (j (D.C.definingEquation p)) (lam x k - WittVector.teichmuller p (τ' (sb x))) ≤
        V.v (∏ i, τ₀ i ^ D.C.α i) ^ (M * d))
    (τ'0 : D.S →+* O) (jτ'0 : D.S →+* WittVector p O) (ht0 : IsTiltPoint V D.C τ'0) (hT0 : IsTeichmullerLift D.C τ'0 jτ'0)
    (hS0 : DefinesSamePoint j jτ'0 (D.C.definingEquation p)) :
    G P ^ d = ((max (Tb.sup fun x => Finset.univ.sup fun k => untiltNorm V (j (D.C.definingEquation p)) (lam x k))
      (V.v (∏ i, τ₀ i ^ D.C.α i) ^ (M * d)) : ℝ≥0) : ℝ) := by
  have hD : IsDistinguished V (j (D.C.definingEquation p)) := hP.2.2.1
  obtain ⟨hTm, -⟩ := hN _ hD
  set r := V.v (∏ i, τ₀ i ^ D.C.α i) with hr
  have hK := fun τ' jτ' ht hT hS =>
    pow_eq_sup_of_definesSamePoint V hN hAC hCB hTP D G Gb hG d Tb hTb sb hsb P j hP τ' jτ' ht hT hS
  have hg := hK τ'0 jτ'0 ht0 hT0 hS0
  rw [hg]
  congr 1
  set g := Tb.sup fun x => V.v (τ'0 (sb x)) with hgdef
  have hrm : r ^ (M * d) ≤ g := by
    have h1 := (hM P j hP).1
    rw [untiltNorm_prod_pow_exponent_of_isLift V hN D.C j τ₀ hL hD] at h1
    have h2 : ((r : ℝ) ^ M) ^ d ≤ (G P) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    rw [hg, ← pow_mul] at h2
    exact_mod_cast h2
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨k, hk⟩ := hcov x τ'0 jτ'0 ht0 hT0 hS0
    have h1 := max_untiltNorm_eq_max_of_sub_le V hN hD hk
    rw [hTm] at h1
    calc V.v (τ'0 (sb x)) ≤ max (V.v (τ'0 (sb x))) (r ^ (M * d)) := le_max_left _ _
      _ = max (untiltNorm V (j (D.C.definingEquation p)) (lam x k)) (r ^ (M * d)) := h1.symm
      _ ≤ _ := max_le_max (le_trans (Finset.le_sup (f := fun k => untiltNorm V (j (D.C.definingEquation p)) (lam x k))
          (Finset.mem_univ k)) (Finset.le_sup (f := fun x => Finset.univ.sup fun k =>
            untiltNorm V (j (D.C.definingEquation p)) (lam x k)) hx)) le_rfl
  · refine max_le (Finset.sup_le fun x hx => Finset.sup_le fun k _ => ?_) hrm
    obtain ⟨τ', jτ', ht, hT, hS, hk⟩ := hroot x k
    have h1 := max_untiltNorm_eq_max_of_sub_le V hN hD hk
    rw [hTm] at h1
    have hg' : g = Tb.sup fun x => V.v (τ' (sb x)) := by
      have := (hK τ' jτ' ht hT hS).symm.trans hg
      exact_mod_cast this.symm
    calc untiltNorm V (j (D.C.definingEquation p)) (lam x k) ≤ max (untiltNorm V (j (D.C.definingEquation p)) (lam x k)) (r ^ (M * d)) :=
          le_max_left _ _
      _ = max (V.v (τ' (sb x))) (r ^ (M * d)) := h1
      _ ≤ g := max_le (by rw [hg']; exact Finset.le_sup (f := fun x => V.v (τ' (sb x))) hx) hrm

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.exists_affineRing_sup_of_exists_tiltAffineRing_sup (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hDown : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsSplitPolynomialApproximatingTilts V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S) (hTP : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (hAC : MonicPolynomialsHaveRoots V) {m : ℕ} {t : Fin m → Λ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ) (hG : ∀ P τP, D.Corresponds V P τP → Gb τP = G P)
    (hM : ∀ P j, D.IsChartLift V P j →
      (untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) ^ M ≤ G P ∧ G P ≤ 1) :
    (∃ (d : ℕ) (Tb : Finset D.Rb), 0 < d ∧ ∀ τP τ, D.IsChartForm V τP τ → Gb τP ^ d = ⨆ f ∈ Tb, τP.seminorm (f : Kb)) →
    (∃ (d : ℕ) (T : Finset D.R), 0 < d ∧ ∀ P j, D.IsChartLift V P j → G P ^ d = ⨆ f ∈ T, P.seminorm (f : K)) := by
  classical
  rintro ⟨d, Tb, hd, hTb⟩
  choose sb hsb using fun x : D.Rb => Ideal.Quotient.mk_surjective (D.ιb x)
  choose sr hsr using fun f : D.R => Ideal.Quotient.mk_surjective (D.ι f)
  choose Dx ax hDx hax using fun x : D.Rb => hDown D.n D.S hAC D.C (sb x) (M * d)
  obtain ⟨D0, a0, hD0, h0⟩ := hDown D.n D.S hAC D.C 0 (M * d)
  set E := (Tb.sup Dx).factorial with hE
  have hE0 : E ≠ 0 := Nat.factorial_ne_zero _
  choose zf yf hzf using fun σ : (Σ x : D.Rb, Fin (Dx x)) =>
    (D.modπ (M * d * E)).1 ((ax σ.1 σ.2) ^ (E / ((σ.2 : ℕ) + 1)))
  refine ⟨d * E, (Tb.sigma fun x => Finset.univ).image zf ∪ {D.πR ^ (M * d * E)},
    Nat.mul_pos hd (Nat.pos_of_ne_zero hE0), ?_⟩
  intro P j hP
  obtain ⟨-, ⟨τ₀, hL⟩, hD, -, -⟩ := id hP
  obtain ⟨hTm, hmul, -, -, -, -, hcong, -⟩ := hN _ hD
  choose lam hpoly hroot hcov using fun x => hax x j τ₀ hL hD
  obtain ⟨lam0, -, hroot0, -⟩ := h0 j τ₀ hL hD
  obtain ⟨τ'0, jτ'0, ht0, hT0, hS0, -⟩ := hroot0 ⟨0, hD0⟩
  have hGd := pow_eq_max_sup_untiltNorm_of_roots V hN hAC hCB hTP D G Gb M hG hM d Tb hTb sb hsb Dx P j hP τ₀ hL lam hroot hcov
    τ'0 jτ'0 ht0 hT0 hS0
  rw [iSup_congr fun f => iSup_congr fun _ => seminorm_eq_untiltNorm_of_isChartLift V hN D P j hP f (sr f) (hsr f),
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.biSup_coe_eq_coe_finset_sup, pow_mul, hGd, ← NNReal.coe_pow]
  congr 1
  set r := V.v (∏ i, τ₀ i ^ D.C.α i) with hr
  have hπ : untiltNorm V (j (D.C.definingEquation p)) (j (sr (D.πR ^ (M * d * E)))) = r ^ (M * d * E) := by
    have h1 : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (sr (D.πR ^ (M * d * E))) =
        Ideal.Quotient.mk _ ((∏ i, D.C.coord i ^ D.C.α i) ^ (M * d * E)) := by
      rw [hsr, map_pow, D.hπ, map_pow, monomial_eq_prod]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
    obtain ⟨z, hz⟩ := h1
    have h2 : j (sr (D.πR ^ (M * d * E))) - j ((∏ i, D.C.coord i ^ D.C.α i) ^ (M * d * E)) ∈
        Ideal.span {j (D.C.definingEquation p)} := by
      rw [← map_sub, hz, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [hcong _ _ h2, map_pow, untiltNorm_pow V hN hD, untiltNorm_prod_pow_exponent_of_isLift V hN D.C j τ₀ hL hD]
  calc (max (Tb.sup fun x => Finset.univ.sup fun k => untiltNorm V (j (D.C.definingEquation p)) (lam x k)) (r ^ (M * d))) ^ E
      = max (Tb.sup fun x => (Finset.univ.sup fun k => untiltNorm V (j (D.C.definingEquation p)) (lam x k)) ^ E)
          (r ^ (M * d * E)) := by
        rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.finset_sup_pow _ _ hE0, ← pow_mul]
    _ = max (Tb.sup fun x => Finset.univ.sup fun i : Fin (Dx x) =>
          untiltNorm V (j (D.C.definingEquation p)) (j (ax x i)) ^ (E / ((i : ℕ) + 1))) (r ^ (M * d * E)) := by
        congr 1
        refine Finset.sup_congr rfl fun x hx => ?_
        refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.sup_untiltNorm_roots_pow_eq_sup_coeff_pow V (untiltFieldIsValued_of_untiltNormIsValuation V hN) hD (hDx x) (fun i => j (ax x i))
          (lam x) (hpoly x) E fun i => Nat.dvd_factorial (Nat.succ_pos _) ?_
        exact le_trans (Nat.succ_le_of_lt i.2) (Finset.le_sup (f := Dx) hx)
    _ = max (Tb.sup fun x => Finset.univ.sup fun i : Fin (Dx x) =>
          untiltNorm V (j (D.C.definingEquation p)) (j (sr (zf ⟨x, i⟩)))) (r ^ (M * d * E)) := by
        refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_sup_sup_congr Tb (fun x => Finset.univ) _ _ _ fun x _ i _ => ?_
        rw [← untiltNorm_pow V hN hD, ← map_pow]
        refine max_untiltNorm_eq_of_quotient_sub_eq_monomial_pow_mul V hN D j τ₀ hL hD (M * d * E) (y := yf ⟨x, i⟩) ?_
        rw [hsr]
        exact hzf ⟨x, i⟩
    _ = _ := by
        rw [Finset.sup_union, Finset.sup_image, Finset.sup_singleton, Finset.sup_sigma, hπ]
        rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
