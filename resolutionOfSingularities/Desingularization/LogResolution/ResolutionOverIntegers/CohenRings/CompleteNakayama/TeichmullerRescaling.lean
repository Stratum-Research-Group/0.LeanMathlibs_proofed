import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.AdicCompleteDistinguishedQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TeichmullerMonomialUnits
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis MvPowerSeries NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem rescale_X_eq_C_mul_X {n : ℕ} (a : Fin n → WittVector p O) (i : Fin n) :
    MvPowerSeries.rescale a (MvPowerSeries.X i) = MvPowerSeries.C (a i) * MvPowerSeries.X i := by
  classical
  ext m
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; rw [Finsupp.prod_single_index (by simp)]; simp
  · simp

theorem apply_rescaleByPolyradius {n : ℕ} (r : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (f : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius r f) =
      (ψ.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)))) f := by
  rw [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply]; rfl

theorem isOpenUnitBallPoint_comp_rescaleAlgHom {V : PerfectCompleteValuation p O} {n : ℕ} (r ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    IsOpenUnitBallPoint V (fun i => r i * ε i)
      (ψ.comp (MvPowerSeries.rescaleAlgHom (fun i => WittVector.teichmuller p (r i)))) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) (hψ.1 i)
  · rw [AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply, rescale_X_eq_C_mul_X, map_mul,
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hψ.2 i]
    exact (map_mul (WittVector.teichmuller p) (r i) (ε i)).symm

theorem rescaleByTeichmuller_one {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O)) : rescaleByTeichmuller (n := n) (1 : O) f = f := by
  unfold rescaleByTeichmuller
  rw [show (fun _ : Fin n => WittVector.teichmuller p (1 : O)) = 1 from funext fun _ => map_one _,
    MvPowerSeries.rescale_one]
  rfl

theorem constantCoeff_mem_span_singleton {n : ℕ} {P x : MvPowerSeries (Fin n) (WittVector p O)} (hx : x ∈ Ideal.span {P}) :
    constantCoeff x ∈ Ideal.span {constantCoeff P} := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  exact Ideal.mem_span_singleton'.2 ⟨constantCoeff k, (map_mul _ _ _).symm⟩

theorem isLift_comp_of_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : IsLift V C j τ₀) (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J)
    (r : Fin n → ℝ) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hψ : IsOpenUnitBallPoint V ε ψ)
    (hε : ∀ i, (V.v (ε i) : ℝ) < r i) :
    IsLift V C (ψ.toRingHom.comp J) τ₀ ∧ IsDistinguished V ((ψ.toRingHom.comp J) (C.definingEquation p)) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C j (ψ.toRingHom.comp J) r := by
  have hL' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isLift_comp_formalExpansionMap V C j τ₀ J hG ψ hψ hL
  have hd' : IsDistinguished V ((ψ.toRingHom.comp J) (C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) C _ τ₀ hL'
  refine ⟨hL', hd', ?_, fun i => ?_⟩
  · obtain ⟨-, -, -, hmemc, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hd'
    have hrad := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ.1
    obtain ⟨ϖ, hϖ⟩ := V.exists_val (max (ballRadius V ε) (1 / 2)) (lt_max_of_lt_right (by norm_num))
      (max_le hrad.le (by norm_num))
    refine ⟨ϖ, by rw [hϖ]; exact max_lt hrad (by norm_num), fun s => ?_⟩
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius (ChartDistanceProperties.untiltNormIsValuation V) hd' hψ (J s)
    rw [hG.1 s] at h1
    have h2 : ψ (J s) - j s ∈ Ideal.span ({WittVector.teichmuller p ϖ, (ψ.toRingHom.comp J) (C.definingEquation p)} :
        Set (WittVector p O)) :=
      (hmemc _ ϖ).1 (h1.trans (by rw [hϖ]; exact le_max_left _ _))
    obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 h2
    refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ α, ?_⟩
    show _ = Ideal.Quotient.mk _ (ψ (J s)) - Ideal.Quotient.mk _ (j s)
    rw [← map_sub, ← map_mul, Ideal.Quotient.eq, ← hαβ]
    exact Ideal.mem_span_singleton'.2 ⟨-β, by ring⟩
  · have e : (ψ.toRingHom.comp J) (C.coord i) - j (C.coord i) = j (C.logFactor i) * WittVector.teichmuller p (ε i) := by
      show ψ (J (C.coord i)) - _ = _
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.comp_formalExpansionMap_coord_eq C j J hG ψ hψ i]; ring
    obtain ⟨hT, hmul, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hd'
    rw [e, hmul, hT]
    have hpos := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.untiltNorm_logFactor_pos V (ChartDistanceProperties.untiltNormIsValuation V) hd' C j τ₀ hL i
    push_cast
    rw [mul_comm (r i)]
    exact mul_lt_mul_of_pos_left (hε i) (by exact_mod_cast hpos)

theorem untiltNorm_rescale_le_of_forall_inOpenPolydiscUntilt (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (hL : IsLift V C j τ) (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J)
    (r : Fin n → ℝ) (ρ : Fin n → O) (hρ0 : ∀ i, ρ i ≠ 0) (hr : ∀ i, (V.v (ρ i) : ℝ) = r i) (a : S) (B : ℝ≥0)
    (ha : ∀ j'' : S →+* WittVector p O, IsLift V C j'' τ → IsDistinguished V (j'' (C.definingEquation p)) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C j j'' r → untiltNorm V (j'' (C.definingEquation p)) (j'' a) ≤ B)
    (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    untiltNorm V (ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J (C.definingEquation p)))) (ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J a))) ≤ B := by
  have hψ' := isOpenUnitBallPoint_comp_rescaleAlgHom ρ ε ψ hψ
  have hε : ∀ i, (V.v (ρ i * ε i) : ℝ) < r i := by
    intro i
    rw [← hr i, map_mul]; push_cast
    have hpos : (0 : ℝ) < V.v (ρ i) := by
      exact_mod_cast pos_iff_ne_zero.2 (fun h0 => hρ0 i (V.eq_zero _ h0))
    have h1 : (V.v (ε i) : ℝ) < 1 := by exact_mod_cast hψ.1 i
    calc (V.v (ρ i) : ℝ) * V.v (ε i) < V.v (ρ i) * 1 := mul_lt_mul_of_pos_left h1 hpos
      _ = _ := mul_one _
  obtain ⟨hLQ, hDQ, hin⟩ := isLift_comp_of_isOpenUnitBallPoint V C j τ hL J hG r _ _ hψ' hε
  have e2 := ha _ hLQ hDQ hin
  rw [apply_rescaleByPolyradius, apply_rescaleByPolyradius]
  exact e2

theorem exists_sub_teichmuller_pow_mul_mem_span_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ c : O) (h F : MvPowerSeries (Fin n) (WittVector p O))
    (ρ : Fin n → O) (m : ℕ)
    (hπ : V.v π₀ < 1) (hc : c ≠ 0)
    (hb : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ →
      untiltNorm V (ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h))) (ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ F)) ≤ V.v c ^ m) :
    ∃ q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ F -
        algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c) ^ m * q ∈
      Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)} := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  have hcm : c ^ m ≠ 0 := pow_ne_zero m hc
  have hW := ChartDistanceProperties.windowLemmaOpenBall V n π₀ 1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ h) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ F) (c ^ m) hπ hcm
    one_ne_zero (fun ε ψ hψ _ => by
      rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries, map_pow]; exact hb ε ψ hψ)
  rw [rescaleByTeichmuller_one, rescaleByTeichmuller_one, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries] at hW
  obtain ⟨α, β, e⟩ := Ideal.mem_span_pair.1 hW
  refine ⟨α, ?_⟩
  have e' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ F -
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c) ^ m * α =
      β * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h) := by
    rw [← e, map_pow, map_pow]; ring
  rw [e']; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem isUnit_quotient_mk_of_untiltNorm_eq_pow (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ c : O) (h F q : MvPowerSeries (Fin n) (WittVector p O))
    (ρ : Fin n → O) (m : ℕ)
    (hπ : V.v π₀ < 1) (hc : c ≠ 0)
    (hq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ F -
        algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c) ^ m * q ∈
      Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)})
    (hn : untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) (constantCoeff F) = V.v c ^ m) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}) q) := by
  have hξ : IsDistinguished V (constantCoeff (distinguishedPowerSeries π₀ h)) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_distinguishedPowerSeries]; exact isDistinguishedSubTeichmuller V _ _ hπ
  obtain ⟨hT, hmul, -, -, -, -, hcg, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have h1 := constantCoeff_mem_span_singleton hq
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius] at h1
  rw [map_sub, map_mul, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_algebraMap] at h1
  have h2 := hcg _ _ h1
  rw [hn, hmul, ← map_pow (WittVector.teichmuller p) c m, hT, map_pow] at h2
  have hne : V.v c ^ m ≠ 0 := pow_ne_zero m (fun h0 => hc (V.eq_zero _ h0))
  have hu : untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) (constantCoeff q) = 1 :=
    ((mul_eq_left₀ hne).1 h2.symm)
  obtain ⟨w, k, hw, hqk⟩ := ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal V n π₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ h) q hπ
    (by rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius]; exact hu)
  have : Ideal.Quotient.mk (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}) q = Ideal.Quotient.mk _ w := by
    rw [Ideal.Quotient.eq, hqk, add_sub_cancel_left, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [this]; exact hw.map _

theorem exists_isUnit_formalExpansion_prod_coord_pow_exponent (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (hL : IsLift V C j τ) (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) :
    ∃ W, IsUnit W ∧ J (∏ i, C.coord i ^ C.α i) =
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p (∏ i, τ i ^ C.α i)) * W := by
  classical
  let M : O →* MvPowerSeries (Fin n) (WittVector p O) :=
    (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))).toMonoidHom.comp
      (WittVector.teichmuller p)
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∃ w, IsUnit w ∧ J (C.coord i) ^ C.α i = M (τ i ^ C.α i) * w := by
    intro i _
    by_cases hx : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hx
      have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hx]
      have h1 : IsUnit (1 + X i : MvPowerSeries (Fin n) (WittVector p O)) :=
        MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)
      refine ⟨(algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) w * (1 + X i)) ^ C.α i,
        ((hw.map _).mul h1).pow _, ?_⟩
      rw [hG.2 i, hν, he]
      simp only [M, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_pow, map_mul]
      rw [← mul_pow]; congr 1; ring
    · have h0 : C.α i = 0 := C.α_zero i hx
      exact ⟨1, isUnit_one, by simp [h0]⟩
  obtain ⟨W, hW, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_isUnit_prod_eq_map_prod_mul M Finset.univ _ _ hi
  refine ⟨W, hW, ?_⟩
  rw [map_prod]
  simp only [map_pow]
  rw [e]; rfl

theorem exists_isUnit_prod_coord_pow_eq_teichmuller_mul (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (hL : IsLift V C j τ) (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C.xs → δ l = 0) :
    ∃ w, IsUnit w ∧ j (∏ l, C.coord l ^ δ l) = WittVector.teichmuller p (∏ l, τ l ^ δ l) * w := by
  classical
  have hi : ∀ l ∈ (Finset.univ : Finset (Fin n)), ∃ w, IsUnit w ∧
      j (C.coord l) ^ δ l = WittVector.teichmuller p (τ l ^ δ l) * w := by
    intro l _
    by_cases hx : l ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 l hx
      exact ⟨w ^ δ l, hw.pow _, by rw [he, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by simp [hδ l hx]⟩
  obtain ⟨w, hw, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_isUnit_prod_eq_map_prod_mul (WittVector.teichmuller p : O →* WittVector p O)
    Finset.univ _ _ hi
  refine ⟨w, hw, ?_⟩
  rw [map_prod]; simp only [map_pow]; rw [e]

theorem ne_zero_of_mem_logCoords (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (hL : IsLift V C j τ) (l : Fin n) (hl : l ∈ C.xs) : τ l ≠ 0 := by
  intro h0
  apply hL.2.1
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h0]; exact zero_pow (by have := C.α_pos l hl; omega))

theorem prod_pow_ne_zero_of_isLift (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S)
    (j : S →+* WittVector p O)
    (τ : Fin n → O) (hL : IsLift V C j τ) (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C.xs → δ l = 0) :
    (∏ l, τ l ^ δ l) ≠ 0 := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  by_cases hx : l ∈ C.xs
  · exact pow_ne_zero _ (ne_zero_of_mem_logCoords V C j τ hL l hx)
  · rw [hδ l hx, pow_zero]; exact one_ne_zero

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TeichmullerMonomialUnits
