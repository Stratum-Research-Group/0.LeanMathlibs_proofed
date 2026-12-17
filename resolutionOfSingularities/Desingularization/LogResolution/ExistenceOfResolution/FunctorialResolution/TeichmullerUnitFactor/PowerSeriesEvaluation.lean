import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftExists
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.TowerLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.PerfectPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.SpecAwayMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.PowerSeriesEvaluation
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.mvPowerSeries_rescale_C {σ : Type*} {A : Type*} [CommRing A] (a : σ → A) (c : A) :
    MvPowerSeries.rescale a (MvPowerSeries.C c) = MvPowerSeries.C c := by
  classical
  ext n
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.quotientImage_eq {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O))
    (ρ : WittVector p O) (t : Γ(V, ⊤)) (Tl : χ.S) (h : χ.IsLiftOfSection t Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.quotientImage χ Jg ρ t = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ Tl) := by
  have e := congrArg (fun f => f.hom (χ.c.appTop t))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg ρ (χ.C.equation p))))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.quotientImage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  refine e.trans ?_
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg ρ (χ.C.equation p) ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop t)) = _
  rw [h]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.mvPowerSeries_eval_teichmuller (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ₀) (ρ : WittVector p O) {k : Fin n} (hk : k ∈ C.xs) (r : ℕ) (v : S) (hv : IsUnit v) :
    ∃ W, IsUnit W ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.coord k ^ r * v) = MvPowerSeries.C (WittVector.teichmuller p (τ₀ k ^ r)) * W := by
  obtain ⟨w, hw, hjt⟩ := hL.1 k hk
  have hJk : Jg (C.coord k) = MvPowerSeries.C (WittVector.teichmuller p (τ₀ k)) *
      (MvPowerSeries.C w * (1 + MvPowerSeries.X k)) := by
    rw [hG.2 k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hk, hjt, ← MvPowerSeries.c_eq_algebraMap, map_mul]
    ring
  have hJv : IsUnit (Jg v) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hG.1 v]; exact hv.map j
  have h1X : IsUnit (1 + MvPowerSeries.X k : MvPowerSeries (Fin n) (WittVector p O)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp
  refine ⟨MvPowerSeries.rescale (fun _ => ρ) ((MvPowerSeries.C w * (1 + MvPowerSeries.X k)) ^ r * Jg v), ?_, ?_⟩
  · exact ((((hw.map MvPowerSeries.C).mul h1X).pow r).mul hJv).map _
  · have e : Jg (C.coord k ^ r * v) = MvPowerSeries.C (WittVector.teichmuller p (τ₀ k ^ r)) *
        ((MvPowerSeries.C w * (1 + MvPowerSeries.X k)) ^ r * Jg v) := by
      rw [map_mul, map_pow, hJk, mul_pow, map_pow (WittVector.teichmuller p), map_pow MvPowerSeries.C, mul_assoc]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom, RingHom.comp_apply, e, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.mvPowerSeries_rescale_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.teichmuller_unit_factorization (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.TeichmullerUnitFactorization.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL
  obtain ⟨-, -, -, -, hD, -, -, -, -, -, -, -, -, -, -, -, hj, -, hG, -⟩ := hL
  obtain ⟨-, -, hLF, ⟨k, hk, r, v, hv, hTl⟩, -⟩ := hD
  obtain ⟨⟨τ₀, hLi⟩, -⟩ := hj
  obtain ⟨W, hW, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.mvPowerSeries_eval_teichmuller Vp hG hLi (j Tl ^ κ.N) hk r v hv
  refine ⟨τ₀ k ^ r, Ideal.Quotient.mk _ W, ?_, hW.map _, ?_⟩
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.pow_ne_zero_of_perfect
    intro h0
    apply hLi.2.1
    have hα := χ.C.α_pos k hk
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h0]; exact zero_pow (by omega))
  · have he' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ κ.N) Tl = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ κ.N) (χ.C.coord k ^ r * v) := congrArg _ hTl
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.quotientImage_eq χ Jg _ Er.boundaryFunction Tl hLF, he', he, map_mul]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.PowerSeriesEvaluation
