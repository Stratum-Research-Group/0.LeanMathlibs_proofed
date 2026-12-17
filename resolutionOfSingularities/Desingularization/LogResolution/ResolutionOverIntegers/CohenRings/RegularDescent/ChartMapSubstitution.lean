import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicApproximationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.PolyradiusRescaling
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem wittVector_p_ne_zero (V : PerfectCompleteValuation p O) : (p : WittVector p O) ≠ 0 := by
  have := SchwarzLemmaLinearPart.isDomain V
  intro h0
  have h1 := WittVector.coeff_p_one (p := p) (R := O)
  rw [h0, WittVector.zero_coeff] at h1
  exact zero_ne_one h1

theorem p_pow_pred_dvd_of_p_pow_dvd_mul (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    ∀ (M : ℕ) (x : WittVector p O), (p : WittVector p O) ^ M ∣ ξ * x → (p : WittVector p O) ^ (M - 1) ∣ x := by
  have := SchwarzLemmaLinearPart.isDomain V
  have hp0 := wittVector_p_ne_zero V
  obtain ⟨a, w, ha, hw, rfl⟩ := hξ
  have hdp : IsDistinguished V (p : WittVector p O) := ⟨0, 1, by rw [map_zero]; exact zero_lt_one, isUnit_one, by
    rw [WittVector.teichmuller_zero]; ring⟩
  obtain ⟨hT, hmul, -, -, hzero, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hdp
  intro M
  induction M with
  | zero => intro x _; simp
  | succ M ih =>
    intro x hx
    obtain ⟨z, hz⟩ := hx
    have hm : WittVector.teichmuller p a * x ∈ Ideal.span {(p : WittVector p O)} :=
      Ideal.mem_span_singleton'.2 ⟨p ^ M * z - w * x, by linear_combination -hz⟩
    rw [← hzero, hmul, hT] at hm
    rcases mul_eq_zero.1 hm with h | h
    · have ha0 : a = 0 := V.eq_zero _ h
      subst ha0
      obtain ⟨u, rfl⟩ := hw
      refine ⟨↑u⁻¹ * z, ?_⟩
      have e : (p : WittVector p O) * (↑u * x - p ^ M * z) = 0 := by
        rw [WittVector.teichmuller_zero] at hz; linear_combination hz
      have e2 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hp0)
      simp only [Nat.add_sub_cancel]
      calc x = ↑u⁻¹ * (↑u * x) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = _ := by rw [e2]; ring
    · rw [hzero, Ideal.mem_span_singleton'] at h
      obtain ⟨x1, rfl⟩ := h
      have e : (p : WittVector p O) * ((WittVector.teichmuller p a + p * w) * x1 - p ^ M * z) = 0 := by
        linear_combination hz
      have e2 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hp0)
      obtain ⟨y, hy⟩ := ih x1 ⟨z, e2⟩
      simp only [Nat.add_sub_cancel]
      rcases M with _ | M
      · simp
      · refine ⟨y, ?_⟩
        rw [hy]; simp only [Nat.add_sub_cancel]; ring

theorem isHausdorff_quotient_of_isDistinguished (V : PerfectCompleteValuation p O) {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O))
    (hd : IsDistinguished V (constantCoeff Φ)) :
    IsHausdorff (Ideal.map (Ideal.Quotient.mk (Ideal.span {Φ}))
      (Ideal.span {C (p : WittVector p O)} ⊔ RingHom.ker (constantCoeff (σ := Fin n) (R := WittVector p O))))
      (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}) := by
  refine isHausdorff_map_quotient_span (p : WittVector p O) Φ fun x M hx => ?_
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
  exact p_pow_pred_dvd_of_p_pow_dvd_mul V hd M x hx

theorem ringHomEqOfEqOnCoordsModAugmentation (V : PerfectCompleteValuation p O) (n n' : ℕ) (S' : Type w) [CommRing S'] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.RingHomEqOfEqOnCoordsModAugmentation V n n' S' := by
  intro C' π₀ ρ h hπ f g ht hI
  have hd : IsDistinguished V (constantCoeff (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h))) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_distinguishedPowerSeries]
    exact isDistinguishedSubTeichmuller V π₀ _ hπ
  have := isHausdorff_quotient_of_isDistinguished V _ hd
  have hp : ((p : ℕ) : MvPowerSeries (Fin n) (WittVector p O) ⧸
      Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}) ^ 1 ∈ Ideal.map (Ideal.Quotient.mk _)
      (Ideal.span {C (p : WittVector p O)} ⊔
        RingHom.ker (constantCoeff (σ := Fin n) (R := WittVector p O))) := by
    rw [pow_one, ← map_natCast (Ideal.Quotient.mk _), ← map_natCast (C (σ := Fin n) (R := WittVector p O))]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hinj := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.injective_toReductionWithLiftedGenerators (t := fun i => C'.coord i)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis (show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPAdicPBasisPair p (fun i => C'.coord i) from C'.fpair).2.2) _ hp
    (Ideal.map (Ideal.Quotient.mk _) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.augmentationIdeal (Fin n) (WittVector p O)))
    (Ideal.map_mono le_sup_right)
  apply hinj
  exact Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.mpr (hI s)) (funext ht))

theorem chartMapFactorsThroughSubst (V : PerfectCompleteValuation p O) (n n' : ℕ) (S' : Type w) [CommRing S'] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartMapFactorsThroughSubst V n n' S' :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.chartMapFactorsThroughSubst_of_ringHomEqOfEqOnCoords V n n' S' (ringHomEqOfEqOnCoordsModAugmentation V n n' S')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff
