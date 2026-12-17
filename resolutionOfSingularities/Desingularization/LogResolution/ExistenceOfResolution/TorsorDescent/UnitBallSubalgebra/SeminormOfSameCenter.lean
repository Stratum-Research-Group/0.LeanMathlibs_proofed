import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.CenterIdealLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartLiftCenter
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.SpanPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.SeminormOfSameCenter
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
variable {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

include hCy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_eq_one_of_hasSameCenter (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (ι : K →ₐ[k] K') (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') {j j' : c.S →+* WittVector p O}
    {τ τ' : Fin c.n → O} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι P j τ) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι Q j' τ') (hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j')
    (s : c.S) (h : P.seminorm (ι ((c.σ s : c.A) : K)) = 1) : Q.seminorm (ι ((c.σ s : c.A) : K)) = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_map_presentation_eq_untiltNorm hCy c ι P hP] at h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_map_presentation_eq_untiltNorm hCy c ι Q hQ]
  have hP1 : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V P.ξ (j s) < 1 := by
    intro hl
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V P.ξ (j s) : ℝ) < 1 := by exact_mod_cast hl
    rw [h] at this
    exact lt_irrefl _ this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.untiltNorm_lt_one_iff P.dist] at hP1
  have hQ1 : ¬ V.v (WittVector.constantCoeff (j' s)) < 1 := by
    intro hl
    apply hP1
    have e : WittVector.constantCoeff (j s) =
        WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j' s - j s) := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hl (hsc s))
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.untiltNorm_lt_one_iff Q.dist, not_lt] at hQ1
  obtain ⟨-, -, -, -, -, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V Q.ξ Q.dist
  have := le_antisymm (hle1 (j' s)) hQ1
  rw [this]
  rfl

include hCy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.exists_isChartLift_of_monomial_seminorm_pos_lt_one (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (ι : K →ₐ[k] K') (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K')
    (hQc : ∀ a ∈ c.A, ι a ∈ Q.R ∧ Q.seminorm (ι a) ≤ 1)
    (hpos : 0 < Q.seminorm (ι ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K)))
    (hlt : Q.seminorm (ι ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K)) < 1) :
    ∃ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι Q j' τ' := by
  have := (hCy Q.ξ Q.dist).2.1
  let φ : c.A →+* Q.R :=
    RingHom.codRestrict (ι.toRingHom.comp c.A.val.toRingHom) Q.R (fun a => (hQc a a.2).1)
  let g : c.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ := (Q.η : Q.R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ).comp (φ.comp c.σ)
  have hg : ∀ s, g s = Q.η ⟨ι ((c.σ s : c.A) : K), (hQc _ (c.σ s).2).1⟩ := fun s => rfl
  have hgv : ∀ s, Q.seminorm (ι ((c.σ s : c.A) : K)) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V Q.ξ (g s) : ℝ) := fun s => by
    rw [hg]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_eq_untiltFieldNorm_eval Q (hQc _ (c.σ s).2).1
  have hin : ∀ s, ∃ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) x = g s := fun s => by
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V Q.ξ (g s) ≤ 1 := by
      have := (hQc _ (c.σ s).2).2
      rw [hgv] at this
      exact_mod_cast this
    obtain ⟨x, hx⟩ := ((hCy Q.ξ Q.dist).2.2.2.2.2.2 (g s)).1 h1
    exact ⟨x, hx⟩
  have hinj := IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ)
  let f : c.S → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ := fun s => (hin s).choose
  have hf : ∀ s, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (f s) = g s := fun s => (hin s).choose_spec
  let η : c.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, hf, hf, hf, map_mul])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, hf, hf, hf, map_add]) }
  have hη : ∀ s, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (η s) = g s := hf
  have hFF : η (c.C.equation p) = 0 := by
    apply hinj
    rw [hη, map_zero, hg]
    have hσ : c.σ (c.C.equation p) = 0 := by
      rw [← RingHom.mem_ker, c.ker]; exact Ideal.subset_span rfl
    have h0 : (⟨ι ((c.σ (c.C.equation p) : c.A) : K), (hQc _ (c.σ _).2).1⟩ : Q.R) = 0 :=
      Subtype.ext (by simp [hσ])
    rw [h0, map_zero]
  have hg0 : g (∏ i, c.C.coord i ^ c.C.α i) ≠ 0 := by
    intro h0
    rw [hgv, h0] at hpos
    rw [(hCy Q.ξ Q.dist).2.2.2.2.1 0 |>.2 rfl] at hpos
    exact lt_irrefl _ hpos
  have hxi : ∀ i ∈ c.C.xs, η (c.C.coord i) ≠ 0 := by
    intro i hi h0
    have hα : c.C.α i ≠ 0 := by have := c.C.α_pos i hi; omega
    obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_prod_pow_eq_coord_mul c.C hα
    apply hg0
    rw [hw, map_mul, ← hη, h0, map_zero, zero_mul]
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V Q.ξ (η (∏ i, c.C.coord i ^ c.C.α i)) < 1 := by
    rw [← (hCy Q.ξ Q.dist).2.2.2.2.2.1, hη]
    rw [hgv] at hlt
    exact_mod_cast hlt
  obtain ⟨j', τ', hL, hmk, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V c.n c.S hAC c.C Q.ξ η Q.dist hFF hxi hnorm
  exact ⟨j', τ', hQc, hL, fun s => ⟨(hQc _ (c.σ s).2).1, by rw [hmk s, hη, hg]⟩⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.SeminormOfSameCenter
