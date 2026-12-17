import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompletionGaussNormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialGaussNormSup
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormOnOpenBall end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormOnOpenBall

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.exists_pos_lt_one_lt_pow (t : ℝ≥0) (ht : t < 1) (D : ℕ) : ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ t < r ^ D := by
  set s : ℝ≥0 := max t (1 / 2)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs1 : s < 1 := max_lt ht (by norm_num)
  refine ⟨s ^ ((1 : ℝ) / (D + 1)), NNReal.rpow_pos hs0, NNReal.rpow_lt_one hs1 (by positivity), ?_⟩
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
  calc t ≤ s := le_max_left _ _
    _ = s ^ (1 : ℝ) := (NNReal.rpow_one s).symm
    _ < _ := NNReal.rpow_lt_rpow_of_exponent_gt hs0 hs1 (by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith)

variable (V : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.eval_mem_of_forall_coeff_mem {l : ℕ} (R : MvPolynomial (Fin l) O) (I : Ideal O)
    (hR : ∀ K, R.coeff K ∈ I) (x : Fin l → O) : MvPolynomial.eval x R ∈ I := by
  rw [MvPolynomial.eval_eq]
  exact Ideal.sum_mem _ fun d _ => Ideal.mul_mem_right _ _ (hR d)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.exists_valuation_eq_of_le_one (t : ℝ≥0) (ht : t ≤ 1) : ∃ a : O, V.v a = t := by
  by_cases h : t = 0
  · exact ⟨0, by rw [map_zero, h]⟩
  · exact V.exists_val t (pos_iff_ne_zero.mpr h) ht

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.valuation_one_add_eq_one (b : O) (hb : V.v b < 1) : V.v (1 + b) = 1 := by
  refine le_antisymm (V.le_one _) ?_
  have h := V.v.map_add (1 + b) (-b)
  rw [add_neg_cancel_right, map_one, Valuation.map_neg] at h
  rcases le_max_iff.mp h with h | h
  · exact h
  · exact absurd h (not_le.mpr hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.eval_sum_monomial_shiftedExponent {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (a : (Fin l →₀ ℤ) → O) (γ : Fin l → Oˣ) :
    MvPolynomial.eval (fun i => (γ i : O)) (∑ J ∈ S, MvPolynomial.monomial (shiftedExponent S J) (a J)) =
      (∑ J ∈ S, a J * ((∏ i, γ i ^ J i : Oˣ) : O)) * ((∏ i, γ i ^ (exponentShift S i : ℤ) : Oˣ) : O) := by
  simp only [map_sum, MvPolynomial.eval_monomial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [mul_assoc, ← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show shiftedExponent S J i = (J i + (exponentShift S i : ℤ)).toNat by simp [shiftedExponent], ← zpow_add]
  conv_rhs => rw [← Int.toNat_of_nonneg (add_exponentShift_nonneg S hJ i)]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.exists_openPolydisc_lt_valuation_laurent {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (a : (Fin l →₀ ℤ) → O) {J0 : Fin l →₀ ℤ}
    (hJ0 : J0 ∈ S) (ha : V.v (a J0) = 1) (t : ℝ≥0) (ht : t < 1) :
    ∃ γ : Fin l → Oˣ, (∀ i, V.v ((γ i : O) - 1) < 1) ∧
      t < V.v (∑ J ∈ S, a J * ((∏ i, γ i ^ J i : Oˣ) : O)) := by
  classical
  set Q : MvPolynomial (Fin l) O := ∑ J ∈ S, MvPolynomial.monomial (shiftedExponent S J) (a J) with hQ
  have hvQ : ∀ γ : Fin l → Oˣ, V.v (MvPolynomial.eval (fun i => (γ i : O)) Q) =
      V.v (∑ J ∈ S, a J * ((∏ i, γ i ^ J i : Oˣ) : O)) := by
    intro γ
    rw [hQ, eval_sum_monomial_shiftedExponent, map_mul, v_units_eq_one, mul_one]
  set R : MvPolynomial (Fin l) O := MvPolynomial.bind₁ (fun i => 1 + MvPolynomial.X i) Q with hRdef
  have hR : ∀ b : Fin l → O, MvPolynomial.eval b R = MvPolynomial.eval (fun i => 1 + b i) Q := by
    intro b
    show MvPolynomial.eval₂Hom (RingHom.id O) b (MvPolynomial.bind₁ (fun i => 1 + MvPolynomial.X i) Q) =
      MvPolynomial.eval₂Hom (RingHom.id O) (fun i => 1 + b i) Q
    rw [MvPolynomial.eval₂Hom_bind₁]
    congr 2
    funext i
    simp
  obtain ⟨γ1, hγ1⟩ := exists_v_sum_mul_prod_pow_eq_one V S a hJ0 ha
  obtain ⟨K, hK⟩ : ∃ K, V.v (R.coeff K) = 1 := by
    by_contra hcon
    push Not at hcon
    have hmem : ∀ K, R.coeff K ∈ valLtOneIdeal V := fun K =>
      (mem_valLtOneIdeal_iff V _).mpr (lt_of_le_of_ne (V.le_one _) (hcon K))
    have h1 := eval_mem_of_forall_coeff_mem R (valLtOneIdeal V) hmem (fun i => (γ1 i : O) - 1)
    rw [mem_valLtOneIdeal_iff, hR] at h1
    have h2 : (fun i => 1 + ((γ1 i : O) - 1)) = fun i => (γ1 i : O) := funext fun i => by ring
    rw [h2, hvQ, hγ1] at h1
    exact lt_irrefl _ h1
  obtain ⟨r, hr0, hr1, htr⟩ := exists_pos_lt_one_lt_pow t ht (K.sum fun _ k => k)
  obtain ⟨ϖ, hϖ⟩ := V.exists_val r hr0 hr1.le
  obtain ⟨a', ha'⟩ := exists_valuation_eq_of_le_one V t ht.le
  by_contra hcon
  push Not at hcon
  have hP := polynomialGaussNormLeSup V l R a' ϖ (fun ε hε => ?_) K
  · rw [hK, one_mul, hϖ, ha'] at hP
    exact absurd htr (not_lt.mpr hP)
  · have hε1 : ∀ i, V.v (ε i) < 1 := fun i => (hε i).trans_lt (hϖ ▸ hr1)
    let γ : Fin l → Oˣ := fun i => (isUnit_of_v_eq_one V (valuation_one_add_eq_one V (ε i) (hε1 i))).unit
    have hγ : ∀ i, (γ i : O) = 1 + ε i := fun i => IsUnit.unit_spec _
    have h1 := hcon γ (fun i => by rw [hγ, add_sub_cancel_left]; exact hε1 i)
    have h2 : (fun i => 1 + ε i) = (fun i => (γ i : O)) := funext fun i => (hγ i).symm
    rw [ha', hR, h2, hvQ γ]
    exact h1

variable {V}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.untiltNorm_sub_teichmuller_coeff_zero_le (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (z : WittVector p O) :
    untiltNorm V ξ (z - WittVector.teichmuller p (z.coeff 0)) ≤ untiltNorm V ξ (p : WittVector p O) := by
  obtain ⟨-, hmul, -, -, -, hle1, -⟩ := hN ξ hξ
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.sub_teichmuller_coeff_zero_mem_span z)
  rw [← hw, hmul]
  calc untiltNorm V ξ w * untiltNorm V ξ (p : WittVector p O) ≤ 1 * untiltNorm V ξ (p : WittVector p O) :=
        mul_le_mul_of_nonneg_right (hle1 w) (by positivity)
    _ = _ := one_mul _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.valuation_coeff_zero_le_untiltNorm (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (z : WittVector p O) (t : ℝ≥0)
    (ht : untiltNorm V ξ (p : WittVector p O) ≤ t) (hz : t < V.v (z.coeff 0)) :
    V.v (z.coeff 0) ≤ untiltNorm V ξ z := by
  obtain ⟨hT, hmul, hadd, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  have h1 : untiltNorm V ξ (WittVector.teichmuller p (z.coeff 0)) ≤
      max (untiltNorm V ξ z) (untiltNorm V ξ (-(z - WittVector.teichmuller p (z.coeff 0)))) := by
    simpa using hadd z (-(z - WittVector.teichmuller p (z.coeff 0)))
  have hneg : untiltNorm V ξ (-(z - WittVector.teichmuller p (z.coeff 0))) =
      untiltNorm V ξ (z - WittVector.teichmuller p (z.coeff 0)) := by
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  rw [hT, hneg] at h1
  rcases le_max_iff.mp h1 with h | h
  · exact h
  · exact absurd (h.trans ((untiltNorm_sub_teichmuller_coeff_zero_le hN hξ z).trans ht)) (not_le.mpr hz)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.sup_untiltNorm_le_of_forall_openPolydisc_le (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {l : ℕ}
    (S : Finset (Fin l →₀ ℤ)) (x : (Fin l →₀ ℤ) → WittVector p O) (B : ℝ≥0)
    (hB : ∀ γ : Fin l → Oˣ, (∀ i, V.v ((γ i : O) - 1) < 1) →
      untiltNorm V ξ (∑ J ∈ S, x J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J) ≤ B) :
    (S.sup fun J => untiltNorm V ξ (x J)) ≤ B := by
  classical
  obtain ⟨hT, hmul, -, -, -, -, hcong, hdiv, hex, -, hp⟩ := hN ξ hξ
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simp
  obtain ⟨J0, hJ0, hmax⟩ := Finset.exists_mem_eq_sup S hS fun J => untiltNorm V ξ (x J)
  rw [hmax]
  by_contra hlt
  push Not at hlt
  have hm0 : untiltNorm V ξ (x J0) ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  obtain ⟨c, hc⟩ := hex (x J0)
  have hcpos : 0 < V.v c := by rw [← hc]; exact pos_iff_ne_zero.mpr hm0
  have hz : ∀ J, ∃ z : WittVector p O, J ∈ S →
      x J - WittVector.teichmuller p c * z ∈ Ideal.span {ξ} := by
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
  set t : ℝ≥0 := max (B / V.v c) (untiltNorm V ξ (p : WittVector p O)) with htdef
  have ht : t < 1 := max_lt ((div_lt_iff₀ hcpos).mpr (by rw [one_mul, ← hc]; exact hlt)) hp
  obtain ⟨γ, hγ1, hγ⟩ := exists_openPolydisc_lt_valuation_laurent V S (fun J => (z J).coeff 0) hJ0
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_eq_one_iff hN hξ _).mp hz0) t ht
  have hsum : (∑ J ∈ S, x J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J) - WittVector.teichmuller p c * ∑ J ∈ S, z J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J ∈
      Ideal.span {ξ} := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun J hJ => ?_
    have : x J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J - WittVector.teichmuller p c * (z J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J) =
        (x J - WittVector.teichmuller p c * z J) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J := by ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (hz J hJ)
  have hc0 : (∑ J ∈ S, z J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J).coeff 0 =
      ∑ J ∈ S, (z J).coeff 0 * ((∏ i, γ i ^ J i : Oˣ) : O) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_mul, WittVector.constantCoeff_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.coeff_zero_teichmullerMonomial]
  have hy := valuation_coeff_zero_le_untiltNorm hN hξ (∑ J ∈ S, z J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J) t (le_max_right _ _)
    (by rw [hc0]; exact hγ)
  rw [hc0] at hy
  have hfin := hB γ hγ1
  rw [hcong _ _ hsum, hmul, hT] at hfin
  have hlt2 : B / V.v c < untiltNorm V ξ (∑ J ∈ S, z J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J) :=
    lt_of_le_of_lt (le_max_left _ _) (hγ.trans_le hy)
  rw [div_lt_iff₀ hcpos, mul_comm] at hlt2
  exact absurd hfin (not_le.mpr hlt2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc

universe u'

variable {p : ℕ} [Fact p.Prime] {O : Type u'} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.gaussNormLaurentOpenPolydisc_of_supEqGaussNorm (V : PerfectCompleteValuation p O) (n : ℕ) (hS : SupEqGaussNorm V n) (hN : UntiltNormIsValuation V)
    (hD : IsDistinguishedSubTeichmuller V) : GaussNormLaurentOpenPolydisc V n := by
  intro π₀ ρ h l F hπ hρ hρ1
  have hSG := fun J => (hS π₀ ρ h (F J) hπ hρ hρ1).2
  have hdist : ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := fun ψ => by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.map_distinguishedPowerSeries]; exact hD π₀ (ψ h) hπ
  constructor
  · rintro _ ⟨⟨ε, ψ, γ⟩, ⟨hb, hr, -⟩, rfl⟩
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.untiltNorm_sum_mul_teichmullerMonomial_le hN (hdist ψ) F.support (fun J => ψ (F J)) γ).trans
      (Finset.sup_mono_fun fun J _ => (hSG J).1 ⟨(ε, ψ), ⟨hb, hr⟩, rfl⟩)
  · intro bnd hbnd
    refine Finset.sup_le fun J hJ => (hSG J).2 ?_
    rintro _ ⟨⟨ε, ψ⟩, ⟨hb, hr⟩, rfl⟩
    have hle := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormOpenPolydisc.sup_untiltNorm_le_of_forall_openPolydisc_le hN (hdist ψ) F.support (fun J => ψ (F J)) bnd
      (fun γ hγ => hbnd ⟨(ε, ψ, γ), ⟨hb, hr, hγ⟩, rfl⟩)
    exact le_trans (Finset.le_sup (f := fun J => untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (F J))) hJ) hle

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
