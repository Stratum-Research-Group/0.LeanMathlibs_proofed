import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StratumMapInjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
namespace VanishingLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPowerSeries NNReal

universe u w
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
variable {n : ℕ} {S : Type w} [CommRing S]

theorem sum_notMem_span_teichmuller_distinguishedPowerSeries (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (E : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → S)
    (c : (Fin n → ℕ) → O) (W : (Fin n → ℕ) → WittVector p O) (hW : ∀ b ∈ E, IsUnit (W b))
    (hE : ∀ b ∈ E, ∀ i, b i ≠ 0 → i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates V C τ₀)
    (hf : ∀ b ∈ E, ∀ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 → t * f b ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal V C τ₀)
    {bs : Fin n → ℕ} (hbs : bs ∈ E) (hcs : ¬ V.v (c bs) < 1)
    (a π₀ : O) (ha : V.v a < 1) (hπ : V.v π₀ < 1) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    (∑ b ∈ E, MvPowerSeries.C (WittVector.teichmuller p (c b) * W b) *
        (∏ i, (1 + X i : MvPowerSeries (Fin n) (WittVector p O)) ^ b i) * J (f b)) ∉
      Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p a), distinguishedPowerSeries π₀ h} :
        Set (MvPowerSeries (Fin n) (WittVector p O))) := by
  classical
  let _ := UntiltLocalRing.isLocalRing V
  set φ : WittVector p O →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp WittVector.constantCoeff with hφ
  have hres : ∀ x, φ x = 0 ↔ V.v (WittVector.constantCoeff x) < 1 := residue_eq_zero_iff V
  have hTm : ∀ x : O, V.v x < 1 → φ (WittVector.teichmuller p x) = 0 := fun x hx => (hres _).2 (by
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero, WittVector.teichmuller_coeff_zero]; exact hx)
  intro hmem
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hmem
  have hred : MvPowerSeries.map φ (∑ b ∈ E, MvPowerSeries.C (WittVector.teichmuller p (c b) * W b) *
      (∏ i, (1 + X i : MvPowerSeries (Fin n) (WittVector p O)) ^ b i) * J (f b)) = 0 := by
    rw [← hxy, map_add, map_mul, map_mul]
    have h1 : MvPowerSeries.map φ (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p a)) = 0 := by
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.map_C,
        hTm a ha, map_zero]
    have hp : φ (p : WittVector p O) = 0 :=
      (hres _).2 (by rw [map_natCast, CharP.cast_eq_zero, map_zero]; exact zero_lt_one)
    have h2 : MvPowerSeries.map φ (distinguishedPowerSeries π₀ h) = 0 := by
      unfold distinguishedPowerSeries
      rw [map_sub, map_mul, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, RingHom.id_apply, MvPowerSeries.map_C, MvPowerSeries.map_C, hp, hTm π₀ hπ, map_zero,
        zero_mul, sub_zero]
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  set E' := E.filter (fun b => φ (WittVector.teichmuller p (c b)) ≠ 0) with hE'
  have hbs' : bs ∈ E' := Finset.mem_filter.2 ⟨hbs, fun h0 => hcs (by
    have := (hres _).1 h0; rwa [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero, WittVector.teichmuller_coeff_zero] at this)⟩
  obtain ⟨b₀, hb₀, hmax⟩ := E'.exists_max_image (fun b => ∑ i, b i) ⟨bs, hbs'⟩
  have hb₀E : b₀ ∈ E := (Finset.mem_filter.1 hb₀).1
  obtain ⟨I₀, hI₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LinearFormMonomialValuation.stratumMapInjective V n S C j τ₀ J hL hG (f b₀) (hf b₀ hb₀E)
  have hfree : ∀ b, ∀ γ : Fin n →₀ ℕ, (∃ i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates V C τ₀, γ i ≠ 0) →
      coeff γ (MvPowerSeries.map φ (J (f b))) = 0 := fun b γ hγ => by
    rw [coeff_map]; exact (hres _).2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.valuation_constantCoeff_coeff_lt_one_of_vanishingLogCoordinates V C j τ₀ J hL hG (f b) γ hγ)
  have hI₀s : ∀ i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates V C τ₀, I₀ i = 0 := by
    intro i hi; by_contra h0
    exact hI₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.valuation_constantCoeff_coeff_lt_one_of_vanishingLogCoordinates V C j τ₀ J hL hG (f b₀) I₀ ⟨i, hi, h0⟩)
  set β₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm b₀ with hβ₀
  have hβ₀i : ∀ i, β₀ i = b₀ i := fun i => rfl
  have hsupp : ∀ b ∈ E, ∀ i ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates V C τ₀, b i = 0 := fun b hb i hi => by
    by_contra h0; exact hi (hE b hb i h0)
  have hco := congrArg (coeff (β₀ + I₀)) hred
  rw [map_zero, map_sum, map_sum] at hco
  have hterm : ∀ b ∈ E, coeff (β₀ + I₀) (MvPowerSeries.map φ
      (MvPowerSeries.C (WittVector.teichmuller p (c b) * W b) *
      (∏ i, (1 + X i : MvPowerSeries (Fin n) (WittVector p O)) ^ b i) * J (f b))) =
      φ (WittVector.teichmuller p (c b) * W b) *
        ((∏ i, ((b i).choose (β₀ i) : IsLocalRing.ResidueField O)) *
        coeff I₀ (MvPowerSeries.map φ (J (f b)))) := by
    intro b hb
    rw [(MvPowerSeries.map φ).map_mul, (MvPowerSeries.map φ).map_mul, MvPowerSeries.map_C, mul_assoc, coeff_C_mul]
    congr 1
    rw [map_prod]
    simp_rw [map_pow, map_add, map_one, MvPowerSeries.map_X]
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BinomialCoefficients.coeff_prod_one_add_X_pow_mul_of_disjoint (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates V C τ₀) b (hsupp b hb) _ (hfree b) β₀ I₀
      (fun i hi => by rw [hβ₀i]; exact hsupp b₀ hb₀E i hi) hI₀s
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single b₀] at hco
  · have hc0 : φ (WittVector.teichmuller p (c b₀)) ≠ 0 := (Finset.mem_filter.1 hb₀).2
    have hW0 : φ (W b₀) ≠ 0 := ((hW b₀ hb₀E).map φ).ne_zero
    have hch : (∏ i, ((b₀ i).choose (β₀ i) : IsLocalRing.ResidueField O)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hβ₀i, Nat.choose_self, Nat.cast_one]
    have hI : coeff I₀ (MvPowerSeries.map φ (J (f b₀))) ≠ 0 := by
      rw [coeff_map]; exact fun h0 => hI₀ ((hres _).1 h0)
    rw [hch, one_mul, map_mul] at hco
    exact mul_ne_zero (mul_ne_zero hc0 hW0) hI hco
  · intro b hb hne
    by_cases hc : φ (WittVector.teichmuller p (c b)) = 0
    · rw [map_mul, hc, zero_mul, zero_mul]
    · have hbE' : b ∈ E' := Finset.mem_filter.2 ⟨hb, hc⟩
      have hnle : ¬ b₀ ≤ b := by
        intro hle
        have hlt : ∑ i, b₀ i < ∑ i, b i := by
          obtain ⟨i, hi⟩ : ∃ i, b₀ i ≠ b i := by
            by_contra hall; push Not at hall; exact hne (funext fun i => (hall i).symm)
          exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hi⟩
        exact absurd (hmax b hbE') (not_le.2 hlt)
      obtain ⟨i, hi⟩ : ∃ i, b i < b₀ i := by
        by_contra hall; push Not at hall; exact hnle hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hβ₀i, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero]),
        zero_mul, mul_zero]
  · intro h0; exact absurd hb₀E h0

theorem v_monomial_le_of_untiltNorm_le_on_ball (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (s t₀ u : S) (E : Finset (Fin n → ℕ))
    (f : (Fin n → ℕ) → S)
    (ht₀ : ¬ V.v (WittVector.constantCoeff (j t₀)) < 1)
    (hE : ∀ b ∈ E, ∀ i, b i ≠ 0 → i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates V C τ₀)
    (heq : t₀ * s = (∑ b ∈ E, (∏ i, C.coord i ^ b i) * f b) + C.definingEquation p * u)
    (hf : ∀ b ∈ E, ∀ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 → t * f b ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal V C τ₀)
    (Xb : ℝ) (hX : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → (untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J s)) : ℝ) ≤ Xb)
    {b : Fin n → ℕ} (hb : b ∈ E) : (V.v (∏ i, τ₀ i ^ b i) : ℝ) ≤ Xb := by
  classical
  obtain ⟨ψ0, hψ0⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V n (fun _ => 0) (fun _ => by rw [map_zero]; exact zero_lt_one)
  have hX0 : 0 ≤ Xb := le_trans (NNReal.coe_nonneg _) (hX _ _ hψ0)
  obtain ⟨bs, hbs, hmax⟩ := E.exists_max_image (fun b => V.v (∏ i, τ₀ i ^ b i)) ⟨b, hb⟩
  refine le_trans (NNReal.coe_le_coe.2 (hmax b hb)) ?_
  by_contra hlt
  push Not at hlt
  set σ := ∏ i, τ₀ i ^ bs i with hσ
  have hσpos : (0 : ℝ) < V.v σ := lt_of_le_of_lt hX0 hlt
  have hdiv : ∀ b ∈ E, ∃ c, ∏ i, τ₀ i ^ b i = σ * c := fun b hb => V.dvd_of_le _ _ (hmax b hb)
  choose! c hc using hdiv
  have hJm : ∀ b ∈ E, ∃ W : WittVector p O, IsUnit W ∧ J (∏ i, C.coord i ^ b i) =
      MvPowerSeries.C (WittVector.teichmuller p (∏ i, τ₀ i ^ b i) * W) *
        ∏ i, (1 + X i : MvPowerSeries (Fin n) (WittVector p O)) ^ b i :=
    fun b hb => exists_formalExpansion_monomial_eq V C j τ₀ J hL hG b (fun i hi => (Finset.mem_filter.1 (hE b hb i hi)).1)
  choose! W hWu hWe using hJm
  set g := ∑ b ∈ E, MvPowerSeries.C (WittVector.teichmuller p (c b) * W b) *
    (∏ i, (1 + X i : MvPowerSeries (Fin n) (WittVector p O)) ^ b i) * J (f b) with hg
  have hJs : J (t₀ * s) = MvPowerSeries.C (WittVector.teichmuller p σ) * g + J (C.definingEquation p) * J u := by
    rw [heq, map_add, map_mul J (C.definingEquation p), map_sum, hg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_mul, hWe b hb, hc b hb, map_mul (WittVector.teichmuller p), mul_assoc (WittVector.teichmuller p σ),
      map_mul MvPowerSeries.C]
    ring
  have hσ0 : V.v σ ≠ 0 := fun h0 => by rw [h0] at hσpos; exact lt_irrefl _ hσpos
  have hcs : ¬ V.v (c bs) < 1 := by
    intro h1
    have e := congrArg V.v (hc bs hbs)
    rw [← hσ, map_mul] at e
    have h3 : V.v σ * V.v (c bs) = V.v σ * 1 := by rw [mul_one]; exact e.symm
    have h4 := mul_left_cancel₀ hσ0 h3
    rw [h4] at h1; exact lt_irrefl _ h1
  set q : ℝ≥0 := max (Xb.toNNReal / V.v σ) (1 / 2) with hq
  have hq1 : q < 1 := by
    refine max_lt ?_ (by norm_num)
    rw [div_lt_one (pos_iff_ne_zero.2 hσ0)]
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hX0]; exact hlt
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨a, ha⟩ := V.exists_val q hq0 hq1.le
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at ha; exact hq0.ne' ha.symm
  obtain ⟨h, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries V n S C j τ₀ J hL hG
  have hbound : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries (∏ i, τ₀ i ^ C.α i) h)) (ψ g) ≤ V.v a := by
    intro ε ψ hbp
    rw [← hΦ, ha]
    have e := untiltNorm_eq_v_mul_of_isOpenUnitBallPoint V C j τ₀ J hL hG s t₀ u g σ ht₀ hJs ε ψ hbp
    have hx := hX ε ψ hbp
    rw [e] at hx
    refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ (pos_iff_ne_zero.2 hσ0), ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hX0,
      mul_comm]
    exact hx
  exact sum_notMem_span_teichmuller_distinguishedPowerSeries V C j τ₀ J hL hG E f c W hWu hE hf hbs hcs a _ (by rw [ha]; exact hq1) hL.2.2 h
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall V n _ h g a hL.2.2 ha0 hbound)

end VanishingLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
