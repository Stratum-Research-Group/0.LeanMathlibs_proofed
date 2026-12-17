import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOver
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReductionSupplement
section

section

open NNReal MvPolynomial

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {r' : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isUnit_theta_coord_eq_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j : S →+* WittVector p O} {τ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ)
    {i : Fin n} (hi : i ∈ C.xs) : ∃ w : O, IsUnit w ∧ WittVector.constantCoeff (j (C.coord i)) = τ i * w := by
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  exact ⟨WittVector.constantCoeff w, hw.map _, by rw [he, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_theta_coord_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j : S →+* WittVector p O} {τ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ)
    {i : Fin n} (hi : i ∈ C.xs) : V.v (WittVector.constantCoeff (j (C.coord i))) = V.v (τ i) := by
  obtain ⟨w, hw, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isUnit_theta_coord_eq_mul V C hL hi
  rw [he, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_eq_one_of_isUnit V hw, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.theta_coord_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j : S →+* WittVector p O} {τ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ)
    {i : Fin n} (hi : i ∈ C.xs) : WittVector.constantCoeff (j (C.coord i)) ≠ 0 := by
  intro h
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_theta_coord_eq V C hL hi
  rw [h, map_zero] at this
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.ne_zero_of_mem_logCoords V C hL hi (V.eq_zero _ this.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isUnit_mul_theta_coord_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j : S →+* WittVector p O} {τ ξ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ)
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ ξ) {i : Fin n} (hi : i ∈ C.xs) :
    ∃ l : O, l * WittVector.constantCoeff (j (C.coord i)) = ξ i ∧ IsUnit l := by
  have hv : V.v (ξ i) = V.v (WittVector.constantCoeff (j (C.coord i))) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_theta_coord_eq V C hL hi, hA i hi]
  obtain ⟨l, hl⟩ := V.dvd_of_le _ _ hv.le
  refine ⟨l, by rw [hl, mul_comm], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_of_v_eq_one V ?_⟩
  have h0 : V.v (WittVector.constantCoeff (j (C.coord i))) ≠ 0 :=
    fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.theta_coord_ne_zero V C hL hi (V.eq_zero _ h)
  rw [hl, map_mul] at hv
  exact (mul_eq_left₀ h0).1 hv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isReduction (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j : S →+* WittVector p O} {τ ξ : Fin n → O}
    (ξe : Fin r' → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ ξ) (hξe : ∀ e, V.v (ξe e) = 1)
    (u : Fin n → O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}) :
    ∃ ρ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsReduction C j ξ ξe (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) ρ ∧
      ∀ i ∉ C.xs, ρ (algebraMap _ _ (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))) = u i := by
  classical
  set mk := Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}) with hmk
  set φ0 : S →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ} :=
    mk.comp (RingHom.comp WittVector.constantCoeff j) with hφ0
  have hker : Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i} ≤ RingHom.ker φ0 := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast,
        ← map_natCast (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ})) p,
        CharP.cast_eq_zero, map_zero]
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ0, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      apply V.dvd_of_le
      simp only [RingHom.comp_apply, map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial]
      refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
      by_cases hi : i ∈ C.xs
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_theta_coord_eq V C hL hi, hA i hi]
      · rw [C.α_zero i hi, pow_zero, pow_zero]
  set φ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ} :=
    Ideal.Quotient.lift _ φ0 (fun a ha => hker ha) with hφ1
  have hl : ∀ i, ∃ l : O, i ∈ C.xs →
      l * WittVector.constantCoeff (j (C.coord i)) = ξ i ∧ IsUnit l := fun i => by
    by_cases hi : i ∈ C.xs
    · obtain ⟨l, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isUnit_mul_theta_coord_eq V C hL hA hi; exact ⟨l, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose l hl using hl
  set vals : Fin n ⊕ Fin r' → O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ} :=
    Sum.elim (fun i => if i ∈ C.xs then mk (l i) else u i) (fun e => mk (ξe e)) with hvals
  set ψ := eval₂Hom φ1 vals with hψ
  have hu : IsUnit (ψ ((∏ i ∈ C.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e))) := by
    have : ψ ((∏ i ∈ C.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e)) =
        mk ((∏ i ∈ C.xs, l i) * ∏ e, ξe e) := by
      rw [map_mul, map_prod, map_prod, map_mul, map_prod, map_prod]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [hψ, hvals, if_pos hi]
      · exact Finset.prod_congr rfl fun e _ => by simp [hψ, hvals]
    rw [this]
    apply IsUnit.map
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_of_v_eq_one V
    rw [map_mul, map_prod, map_prod]
    rw [Finset.prod_eq_one (fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_eq_one_of_isUnit V (hl i hi).2),
      Finset.prod_eq_one (fun e _ => hξe e), one_mul]
  refine ⟨IsLocalization.Away.lift _ hu,
    ⟨fun s => ?_, fun i hi => ⟨l i, (hl i hi).1, ?_⟩, fun e => ?_⟩, fun i hi => ?_⟩
  · rw [IsLocalization.Away.lift_eq]; simp [hψ, hφ1, hφ0, hmk]
  · rw [IsLocalization.Away.lift_eq]; simp [hψ, hvals, if_pos hi, hmk]
  · rw [IsLocalization.Away.lift_eq]; simp [hψ, hvals, hmk]
  · rw [IsLocalization.Away.lift_eq]; simp [hψ, hvals, if_neg hi]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReductionSupplement
