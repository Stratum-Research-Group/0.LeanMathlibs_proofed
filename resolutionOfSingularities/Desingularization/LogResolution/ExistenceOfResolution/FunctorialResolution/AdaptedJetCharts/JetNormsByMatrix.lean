import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.SupremaOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.JetNormsByMatrix
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.jet_norms_by_matrix_of_adapted_charts {p : ℕ} [Fact p.Prime] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.AdaptedJetChartsExist.{u} p) (hJG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.JetNormsEqGeneratorNorms.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.JetNormsComputedByMatrix.{u} p := by
  intro E N h hN hh s X ρ hOv x hx
  obtain ⟨U, χ, M, AA, gv, τ, Tl, g, hxU, hst, hTl, had, hg, hgen, hP⟩ := hAC E N h hN hh s X ρ hOv x hx
  refine ⟨U, M, χ.n, AA, gv, τ, hxU, ?_⟩
  intro O _ _ _ Vp hA hS χ' j' hc' hex hU
  obtain ⟨j, Jg, rr, ss, hc, hI, hUU, hGG, hdec, hAAv, hgv, hτ⟩ := hP O Vp hA hS χ' j' hc' hex hU
  refine ⟨χ, j, hst, hc, ⟨Tl, hTl, had⟩, hI, hUU, ?_⟩
  have hJ := hJG E.EE E.I E.boundaryFunction N h (E.c - 1) hN hh O Vp hA hS χ j M Jg Tl g rr ss hc hUU hGG hTl had hg hdec
    (fun z hz => by
      obtain ⟨b, e, he⟩ := hgen z hz
      exact ⟨b, 1, e, by rw [map_one]; exact isUnit_one, by rw [one_mul]; exact he⟩)
  have hs : Ideal.span {j' (χ'.C.equation p)} = Ideal.span {j (χ.C.equation p)} := hI.1
  obtain ⟨hadd, hmul, h0, h1, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_ultrametric Vp U χ' j' hU hc'.2
  have hτk : ∀ k : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ' j' hU (τ ^ k) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction : ℝ)) ^ k := by
    intro k
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U χ' j' hU (w := j Tl ^ k) (by rw [map_pow, hτ, map_pow]) hs,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hc.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ j E.boundaryFunction hTl]
    push_cast
    rfl
  have hmin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ' j' hU '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (E.c - 1 + 1) AA = (fun r : NNReal => (r : ℝ)) ''
      {r | ∃ (f : Fin (E.c - 1 + 1) → Fin M) (k : Fin (E.c - 1 + 1) → Fin χ.n), StrictMono f ∧ StrictMono k ∧
        r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix f k).det} := by
    have hd : ∀ (f : Fin (E.c - 1 + 1) → Fin M) (k : Fin (E.c - 1 + 1) → Fin χ.n),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ' j' hU (AA.submatrix f k).det =
          Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix f k).det := by
      intro f k
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext a b
      simp [hAAv]
    ext r
    constructor
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U χ' j' hU (hd f k) hs).symm⟩
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U χ' j' hU (hd f k) hs⟩
  have hthS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ' j' hU '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors (E.c - 1) AA gv = (fun r : NNReal => (r : ℝ)) ''
      {r | ∃ (f : Fin (E.c - 1 + 1) → Fin M) (k : Fin (E.c - 1) → Fin χ.n), StrictMono f ∧ StrictMono k ∧
        r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (Matrix.det (Matrix.of fun a (b : Fin (E.c - 1 + 1)) =>
          Fin.cases (motive := fun _ => WittVector p O) (j Tl ^ (N - 1) * rr (f a))
            (fun b' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss (f a) (k b')) b))} := by
    have hd : ∀ (f : Fin (E.c - 1 + 1) → Fin M) (k : Fin (E.c - 1) → Fin χ.n),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ' j' hU (Matrix.of fun a (b : Fin (E.c - 1 + 1)) =>
          Fin.cases (motive := fun _ => Γ(X.V, U.1)) (gv (f a)) (fun b' => AA (f a) (k b')) b).det =
          Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (Matrix.of fun a (b : Fin (E.c - 1 + 1)) =>
            Fin.cases (motive := fun _ => WittVector p O) (j Tl ^ (N - 1) * rr (f a))
              (fun b' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss (f a) (k b')) b).det := by
      intro f k
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext a b
      refine Fin.cases ?_ (fun b' => ?_) b
      · simp [hgv]
      · simp [hAAv]
    ext r
    constructor
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U χ' j' hU (hd f k) hs).symm⟩
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U χ' j' hU (hd f k) hs⟩
  have hG1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) : ℝ) =
      sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ' j' hU '' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (E.c - 1) h AA τ : Set Γ(X.V, U.1))) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal
    rw [hJ.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_span _ hadd hmul h0 h1 hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_insert _ h0 h1, hmin, ← NNReal.coe_sSup, hτk]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm
    push_cast
    exact max_comm _ _
  refine ⟨hG1, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal
  have hJac : sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ' j' hU '' insert (τ ^ (h + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (E.c - 1 + 1) AA)) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) : ℝ) := by
    rw [hG1]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_span _ hadd hmul h0 h1 hz]
  rw [hJ.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_span _ hadd hmul h0 h1 hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_union _ h0 h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_mul_left _ hmul h0 h1, hJac, hthS,
    ← NNReal.coe_sSup, hτk]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm
  push_cast
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.JetNormsByMatrix
