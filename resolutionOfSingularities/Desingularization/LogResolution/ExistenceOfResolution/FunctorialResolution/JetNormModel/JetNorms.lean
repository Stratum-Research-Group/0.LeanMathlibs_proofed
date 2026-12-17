import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.NormBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.JetNorms
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltNorm_pow (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O) (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (x ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ^ k := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact hN.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | succ k ih => rw [pow_succ, hN.2.1, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltNorm_lift_eq_functionNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (T : Γ(V, ⊤)) (Tl : χ.S) (hTl : χ.IsLiftOfSection T Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hj.2
  have hS : {r | ∃ Tl' : χ.S, χ.IsLiftOfSection T Tl' ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl')} =
      {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl)} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Tl', hTl', rfl⟩
      apply hN.2.2.2.2.2.2.1
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.IsLiftOfSection at hTl hTl'
      have h1 : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) Tl' = Ideal.Quotient.mk _ Tl := hTl'.symm.trans hTl
      rw [Ideal.Quotient.eq] at h1
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
      rw [← map_sub, ← hc, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rintro rfl; exact ⟨Tl, hTl, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm
  rw [hS, csSup_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.residualJetNorm_le_truncatedJetNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j I T m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm
  apply csSup_le'
  rintro r ⟨Jg, Tl, g, ss, f, hdec, hf, rfl⟩
  refine le_csSup ⟨1, ?_⟩ ?_
  · rintro r ⟨-, -, -, -, -, -, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one _ _ _
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hdec
    refine ⟨Jg, Tl, g, 0, ss, f, ⟨h1, h2, h3, h4, fun a => ?_⟩, hf, rfl⟩
    rw [h5 a]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.truncatedJetNorm_le_max (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (hFF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j I) (ht : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T)
    (N m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j I T m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ (N - 1)) := by
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hj.2
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hD
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.isDomain Vp
  have hdomy : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp (j (χ.C.equation p)) hD).2.1
  have hξ0 : j (χ.C.equation p) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.ne_zero_of_isDistinguished Vp hD
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm
  apply csSup_le'
  rintro r ⟨Jg, Tl, g, rr, ss, f, ⟨hGG, hTl, hform, hmem, hdec⟩, hf, rfl⟩
  have hvan : ∀ a, j (g a) ∈ Ideal.span {j (χ.C.equation p)} := by
    intro a
    apply (hN.2.2.2.2.1 _).1
    have h0 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (g a)) : NNReal) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
      refine le_csSup ⟨1, ?_⟩ ⟨g a, hmem a, rfl⟩
      rintro _ ⟨s, -, rfl⟩
      exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one _ _ _
    have hFF' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I = 0 := hFF
    rw [hFF'] at h0
    exact_mod_cast le_antisymm h0 (by positivity)
  choose s' hs' using fun a => Ideal.mem_span_singleton'.mp (hvan a)
  have hexact : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ j I T 1 m Jg Tl g 0 s' := by
    refine ⟨hGG, hTl, hform, hmem, fun a => ?_⟩
    rw [← hs' a]; simp
  have hτt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltNorm_lift_eq_functionNorm Vp χ j hj T Tl hTl
  have hτ0 : Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j Tl) ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    have := (hN.2.2.2.2.1 (j Tl)).2 h0
    rw [hτt] at this
    exact ht.ne' this
  have hrr : ∀ a, rr a ∈ Ideal.span {j (χ.C.equation p)} := by
    intro a
    have h1 : j Tl ^ (N - 1) * rr a = (s' a - ss a) * j (χ.C.equation p) := by
      have := hdec a; rw [← hs' a] at this; linear_combination -this
    have h2 : Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j Tl ^ (N - 1) * rr a) = 0 := by
      rw [h1, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [map_mul, map_pow, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 (pow_ne_zero _ hτ0)
    · exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  choose r' hr' using fun a => Ideal.mem_span_singleton'.mp (hrr a)
  have hss : ∀ a, ss a = s' a - j Tl ^ (N - 1) * r' a := by
    intro a
    have h1 := hdec a
    rw [← hs' a, ← hr' a] at h1
    have h2 : (ss a - (s' a - j Tl ^ (N - 1) * r' a)) * j (χ.C.equation p) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hξ0
  have hcong : Ideal.Quotient.mk (Ideal.span {j Tl ^ (N - 1)}) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix id f).det =
      Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g s').submatrix id f).det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix, Matrix.of_apply]
    rw [Ideal.Quotient.eq, hss a, Ideal.mem_span_singleton']
    exact ⟨r' a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (χ.C.equation p) (f b), by ring⟩
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hcong
  obtain ⟨w, hw⟩ := hcong
  have hdet : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix id f).det =
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g s').submatrix id f).det + j Tl ^ (N - 1) * w := by linear_combination -hw
  have hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g s').submatrix id f).det ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j I T m := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm
    refine le_csSup ⟨1, ?_⟩ ⟨Jg, Tl, g, s', f, hexact, hf, rfl⟩
    rintro _ ⟨-, -, -, -, -, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one _ _ _
  rw [hdet]
  refine (hN.2.2.1 _ _).trans (max_le_max hψ ?_)
  rw [hN.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltNorm_pow Vp hD, hτt]
  exact mul_le_of_le_one_right bot_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one _ _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.firstJetNorm_eq_of_onFiber (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (hFF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j I) (ht : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T)
    (ht1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ≤ 1) (N M m : ℕ) (hM : 1 ≤ M) (hNM : M + 1 ≤ N) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j I T N (M - 1) m = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j I T m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ M) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant
  rw [Nat.sub_add_cancel hM]
  apply le_antisymm
  · refine max_le ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.truncatedJetNorm_le_max Vp χ j hj I T hFF ht N m).trans (max_le_max le_rfl ?_)) (le_max_right _ _)
    exact pow_le_pow_of_le_one bot_le ht1 (by omega)
  · exact max_le_max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.residualJetNorm_le_truncatedJetNorm Vp χ j I T N m) le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.firstJetNorm_eq_max_of_good {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E) (hP : P.IsAdmissible) (N M : ℕ) (hM : 1 ≤ M) (hNM : M + 1 ≤ N) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant P.valuation P.chart P.point E.I E.boundaryFunction N (M - 1) (E.c - 1) = max P.topJetNorm (P.boundaryNorm ^ M) := by
  obtain ⟨-, -, -, hc, -, hf, h0, h1⟩ := hP
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.firstJetNorm_eq_of_onFiber P.valuation P.chart P.point hc E.I E.boundaryFunction hf h0 h1.le N M (E.c - 1) hM hNM

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.JetNorms
