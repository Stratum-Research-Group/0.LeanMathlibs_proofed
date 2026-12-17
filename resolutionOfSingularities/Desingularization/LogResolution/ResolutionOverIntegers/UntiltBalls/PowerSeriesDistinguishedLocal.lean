import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussRestricted
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def constantCoeffAlgHom (n : ℕ) : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun a => by simp [← MvPowerSeries.c_eq_algebraMap] }

theorem constantCoeffAlgHom_apply (n : ℕ) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffAlgHom n f = MvPowerSeries.constantCoeff f := rfl

theorem isOpenUnitBallPoint_zero_constantCoeffAlgHom (V : PerfectCompleteValuation p O) (n : ℕ) : IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom n) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp
  · rw [constantCoeffAlgHom_apply]; simp

theorem ballRadius_zero (V : PerfectCompleteValuation p O) (n : ℕ) : ballRadius V (0 : Fin n → O) = 0 := by
  simp [ballRadius]

theorem ballRadius_lt_one (V : PerfectCompleteValuation p O) {n : ℕ} {ε : Fin n → O} (hε : ∀ i, V.v (ε i) < 1) :
    ballRadius V ε < 1 :=
  (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hε i

theorem map_distinguishedPowerSeries {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
  simp only [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

theorem isDistinguished_map_distinguishedPowerSeries (V : PerfectCompleteValuation p O) (hD : IsDistinguishedSubTeichmuller V) {n : ℕ}
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1) :
    IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by
  rw [map_distinguishedPowerSeries]; exact hD _ _ hπ

theorem isUnit_iff_isUnit_coeff_zero (x : WittVector p O) : IsUnit x ↔ IsUnit (x.coeff 0) := by
  constructor
  · intro h
    simpa [WittVector.constantCoeff_apply] using
      (WittVector.constantCoeff : WittVector p O →+* O).isUnit_map h
  · rintro ⟨u, hu⟩
    exact (WittVector.mkUnit hu.symm).isUnit

theorem isUnit_one_sub_mul_of_v_lt_one (V : PerfectCompleteValuation p O) (c t : O) (hc : V.v c < 1) : IsUnit (1 - c * t) := by
  have h1 : V.v (c * t) < V.v 1 := by
    rw [map_mul, map_one]
    calc V.v c * V.v t ≤ V.v c * 1 := mul_le_mul_of_nonneg_left (V.le_one t) (by positivity)
      _ = V.v c := mul_one _
      _ < 1 := hc
  have h2 : V.v (1 - c * t) = V.v 1 := Valuation.map_sub_eq_of_lt_left _ h1
  exact isUnit_of_dvd_one (V.dvd_of_le 1 (1 - c * t) (le_of_eq h2.symm))

theorem constantCoeff_p_eq_zero : WittVector.constantCoeff (p : WittVector p O) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]

theorem constantCoeff_teichmuller (a : O) : WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem isUnit_of_untiltNorm_eq_one (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) (π₀ : O)
    (x' x : WittVector p O) (hπ : V.v π₀ < 1)
    (hx : untiltNorm V ((p : WittVector p O) - WittVector.teichmuller p π₀ * x') x = 1) : IsUnit x := by
  have hξ := hD π₀ x' hπ
  obtain ⟨-, -, -, -, -, -, -, hdiv, -, hunit, -⟩ := hN _ hξ
  have h1 : untiltNorm V ((p : WittVector p O) - WittVector.teichmuller p π₀ * x') 1 ≤
      untiltNorm V ((p : WittVector p O) - WittVector.teichmuller p π₀ * x') x := by
    rw [hx, hunit 1 isUnit_one]
  obtain ⟨z, hz⟩ := hdiv _ _ h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hz
  have hxz : x * z = 1 - t * ((p : WittVector p O) - WittVector.teichmuller p π₀ * x') := by
    rw [ht]; ring
  have hu : IsUnit (WittVector.constantCoeff x * WittVector.constantCoeff z) := by
    rw [← map_mul, hxz, map_sub, map_one, map_mul, map_sub, map_mul, constantCoeff_p_eq_zero, constantCoeff_teichmuller]
    convert isUnit_one_sub_mul_of_v_lt_one V π₀ (-(WittVector.constantCoeff t * WittVector.constantCoeff x')) hπ
      using 1
    ring
  rw [isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply]
  exact isUnit_of_mul_isUnit_left hu

theorem untiltNorm_mul_untiltNorm_eq_v (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) {n : ℕ} {π₀ c : O}
    {h m m' w : MvPowerSeries (Fin n) (WittVector p O)} (hπ : V.v π₀ < 1) (hw : IsUnit w)
    (hmm : m * m' - algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * w ∈
      Ideal.span {distinguishedPowerSeries π₀ h})
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ m) * untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ m') = V.v c := by
  have hξ := isDistinguished_map_distinguishedPowerSeries V hD ψ π₀ h hπ
  obtain ⟨hT, hmul, -, -, -, -, hcong, -, -, hunit, -⟩ := hN _ hξ
  have h1 : ψ m * ψ m' - WittVector.teichmuller p c * ψ w ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)} := by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 hmm
    refine Ideal.mem_span_singleton'.2 ⟨ψ k, ?_⟩
    rw [← map_mul, hk, map_sub, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [← hmul, hcong _ _ h1, hmul, hT, hunit _ (hw.map ψ), mul_one]

theorem untiltNorm_eq_at_constantCoeff_of_ballRadius_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) {n : ℕ}
    (hSG : SupEqGaussNorm V n) (hGaussNormMul : GaussNormMultiplicative V n) {π₀ c ρ : O}
    {h m m' w : MvPowerSeries (Fin n) (WittVector p O)}
    (hπ : V.v π₀ < 1) (hc : c ≠ 0) (hw : IsUnit w)
    (hmm : m * m' - algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * w ∈
      Ideal.span {distinguishedPowerSeries π₀ h})
    (hρ0 : ρ ≠ 0) (hρ1 : V.v ρ < 1) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) (hr : ballRadius V ε ≤ V.v ρ) :
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ m) = untiltNorm V (constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)) (constantCoeffAlgHom n m) := by
  set S := {εψ : (Fin n → O) ×
      (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) |
    IsOpenUnitBallPoint V εψ.1 εψ.2 ∧ ballRadius V εψ.1 ≤ V.v ρ} with hS
  set F := fun (f : MvPowerSeries (Fin n) (WittVector p O))
    (εψ : (Fin n → O) ×
      (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)) =>
      untiltNorm V (εψ.2 (distinguishedPowerSeries π₀ h)) (εψ.2 f) with hF
  set G := fun f : MvPowerSeries (Fin n) (WittVector p O) =>
    gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f) with hG
  have hlub : ∀ f, IsLUB (F f '' S) (G f) := fun f => (hSG π₀ ρ h f hπ hρ0 hρ1).1
  have hle : ∀ f, ∀ x ∈ S, F f x ≤ G f := fun f x hx => (hlub f).1 (Set.mem_image_of_mem _ hx)
  have hP : ((0 : Fin n → O), constantCoeffAlgHom n) ∈ S :=
    ⟨isOpenUnitBallPoint_zero_constantCoeffAlgHom V n, by rw [ballRadius_zero]; exact zero_le⟩
  have hprod : ∀ x, F m x * F m' x = V.v c := fun x => untiltNorm_mul_untiltNorm_eq_v V hN hD hπ hw hmm x.2
  have hcpos : 0 < V.v c := by
    rw [pos_iff_ne_zero]; exact fun h0 => hc (V.eq_zero _ h0)
  have hmm' : G (m * m') = V.v c := by
    have hc' : IsLUB (F (m * m') '' S) (V.v c) := by
      constructor
      · rintro _ ⟨x, -, rfl⟩
        have hξ := isDistinguished_map_distinguishedPowerSeries V hD x.2 π₀ h hπ
        obtain ⟨-, hmul, -⟩ := hN _ hξ
        show untiltNorm V (x.2 (distinguishedPowerSeries π₀ h)) (x.2 (m * m')) ≤ V.v c
        rw [map_mul, hmul]; exact (hprod x).le
      · intro b hb
        have := hb (Set.mem_image_of_mem _ hP)
        have hξ := isDistinguished_map_distinguishedPowerSeries V hD (constantCoeffAlgHom n) π₀ h hπ
        obtain ⟨-, hmul, -⟩ := hN _ hξ
        have h2 : F (m * m') ((0 : Fin n → O), constantCoeffAlgHom n) = V.v c := by
          show untiltNorm V (constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)) (constantCoeffAlgHom n (m * m')) = V.v c
          rw [map_mul, hmul]; exact hprod ((0 : Fin n → O), constantCoeffAlgHom n)
        rwa [h2] at this
    exact (hlub _).unique hc'
  have hmult : G m * G m' = V.v c := by
    rw [← hmm']
    show _ = gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (m * m'))
    rw [map_mul]
    exact (hGaussNormMul π₀ ρ h _ _ hπ hρ0 hρ1 (SupNormGaussNormComparison.isRestricted_rescaleByTeichmuller V ρ hρ1 m)
      (SupNormGaussNormComparison.isRestricted_rescaleByTeichmuller V ρ hρ1 m')).symm
  have key : ∀ x ∈ S, F m x = G m := by
    intro x hx
    refine le_antisymm (hle m x hx) (not_lt.1 fun hlt => ?_)
    have hpos' : 0 < F m' x := by
      rw [pos_iff_ne_zero]; intro h0
      have := hprod x; rw [h0, mul_zero] at this; exact hcpos.ne this
    have : F m x * F m' x < G m * G m' :=
      calc F m x * F m' x < G m * F m' x := mul_lt_mul_of_pos_right hlt hpos'
        _ ≤ G m * G m' := mul_le_mul_of_nonneg_left (hle m' x hx) (by positivity)
    rw [hprod, hmult] at this
    exact lt_irrefl _ this
  exact (key (ε, ψ) ⟨hψ, hr⟩).trans (key _ hP).symm

theorem untiltNorm_eq_at_constantCoeff_of_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) {n : ℕ}
    (hSG : SupEqGaussNorm V n) (hGaussNormMul : GaussNormMultiplicative V n) {π₀ c : O}
    {h m m' w : MvPowerSeries (Fin n) (WittVector p O)}
    (hπ : V.v π₀ < 1) (hc : c ≠ 0) (hw : IsUnit w)
    (hmm : m * m' - algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * w ∈
      Ideal.span {distinguishedPowerSeries π₀ h})
    (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ m) = untiltNorm V (constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)) (constantCoeffAlgHom n m) := by
  have hr1 := ballRadius_lt_one V hψ.1
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨ρ, hρ⟩ := V.exists_val (max (ballRadius V ε) (1 / 2))
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_le hr1.le hhalf.le)
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    have : (1 / 2 : ℝ≥0) ≤ 0 := hρ ▸ le_max_right _ _
    norm_num at this
  have hρ1 : V.v ρ < 1 := by rw [hρ]; exact max_lt hr1 hhalf
  exact untiltNorm_eq_at_constantCoeff_of_ballRadius_le V hN hD hSG hGaussNormMul hπ hc hw hmm hρ0 hρ1 ε ψ hψ (hρ ▸ le_max_left _ _)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem powerSeriesQuotientDistinguishedIsLocal_of_untiltNorm (V : PerfectCompleteValuation p O) (n : ℕ) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) :
    PowerSeriesQuotientDistinguishedIsLocal V n := by
  intro π₀ h g hπ hg
  refine ⟨g, 0, ?_, by simp⟩
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  rw [← constantCoeffAlgHom_apply n (distinguishedPowerSeries π₀ h), map_distinguishedPowerSeries] at hg
  exact isUnit_of_untiltNorm_eq_one V hN hD π₀ _ _ hπ hg

theorem divisorOfTeichmullerMulUnitNormConst_of_supEqGaussNorm (V : PerfectCompleteValuation p O) (n : ℕ) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V)
    (hSG : SupEqGaussNorm V n) (hGaussNormMul : GaussNormMultiplicative V n) (hSchwarzLemmaConstNorm : SchwarzLemmaConstNorm V n) : DivisorOfTeichmullerMulUnitNormConst V n := by
  intro π₀ c h m m' w hπ hc hw hmm ε ψ hψ
  have hconst := fun ε ψ (hψ : IsOpenUnitBallPoint V ε ψ) => untiltNorm_eq_at_constantCoeff_of_isOpenUnitBallPoint V hN hD hSG hGaussNormMul hπ hc hw hmm ε ψ hψ
  refine ⟨hconst ε ψ hψ, ?_⟩
  have hξ0 := isDistinguished_map_distinguishedPowerSeries V hD (constantCoeffAlgHom n) π₀ h hπ
  obtain ⟨-, -, -, -, -, -, -, -, hex, -⟩ := hN _ hξ0
  obtain ⟨c₁, hc₁⟩ := hex (constantCoeffAlgHom n m)
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    have := untiltNorm_mul_untiltNorm_eq_v V hN hD hπ hw hmm (constantCoeffAlgHom n)
    rw [hc₁, map_zero, zero_mul] at this
    exact hc (V.eq_zero _ this.symm)
  obtain ⟨b, hb, h1, h2⟩ := hSchwarzLemmaConstNorm π₀ h m 1 c₁ hπ one_pos le_rfl hc₁0
    (fun ε' ψ' hψ' _ => (hconst ε' ψ' hψ').trans hc₁) ε ψ (constantCoeffAlgHom n) hψ (isOpenUnitBallPoint_zero_constantCoeffAlgHom V n)
    (ballRadius_lt_one V hψ.1)
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hb, hconst ε ψ hψ, hc₁]
  · rw [hb]; exact h1
  · rw [hb]; exact h2

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
