import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsAndMonomialNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace TeichmullerUnitValuation

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.TeichmullerUnitValuation.v_eq_one_of_isUnit (Vp : PerfectCompleteValuation p O) {u : O} (hu : IsUnit u) : Vp.v u = 1 := by
  obtain ⟨w, rfl⟩ := hu
  have h1 : Vp.v (w : O) * Vp.v ((w⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have a := Vp.le_one w
  have b := Vp.le_one ((w⁻¹ : Oˣ) : O)
  by_contra h
  have hlt : Vp.v (w : O) < 1 := lt_of_le_of_ne a h
  have hc : Vp.v (w : O) * Vp.v ((w⁻¹ : Oˣ) : O) < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt b
  rw [h1] at hc
  exact lt_irrefl _ hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.TeichmullerUnitValuation.v_eq_of_teichmuller_mul_unit_eq (Vp : PerfectCompleteValuation p O) {x y : O} {w w' : WittVector p O} (hw : IsUnit w) (hw' : IsUnit w')
    (h : WittVector.teichmuller p x * w = WittVector.teichmuller p y * w') : Vp.v x = Vp.v y := by
  have h2 := congrArg (WittVector.constantCoeff (p := p) (R := O)) h
  rw [map_mul, map_mul] at h2
  have ex : WittVector.constantCoeff (WittVector.teichmuller p x) = x :=
    WittVector.teichmuller_coeff_zero p x
  have ey : WittVector.constantCoeff (WittVector.teichmuller p y) = y :=
    WittVector.teichmuller_coeff_zero p y
  rw [ex, ey] at h2
  have h3 := congrArg Vp.v h2
  rw [map_mul, map_mul, v_eq_one_of_isUnit Vp (hw.map _), v_eq_one_of_isUnit Vp (hw'.map _), mul_one, mul_one] at h3
  exact h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.TeichmullerUnitValuation.exists_isUnit_prod_eq_teichmuller_prod_mul {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) (g : ι → O)
    (h : ∀ l ∈ s, ∃ w, IsUnit w ∧ f l = WittVector.teichmuller p (g l) * w) :
    ∃ w, IsUnit w ∧ ∏ l ∈ s, f l = WittVector.teichmuller p (∏ l ∈ s, g l) * w := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, isUnit_one, by simp⟩
  | cons a s ha ih =>
    obtain ⟨w, hw, e⟩ := h a (Finset.mem_cons_self a s)
    obtain ⟨w', hw', e'⟩ := ih (fun l hl => h l (Finset.mem_cons_of_mem hl))
    refine ⟨w * w', hw.mul hw', ?_⟩
    rw [Finset.prod_cons, Finset.prod_cons, e, e', map_mul]
    ring

end TeichmullerUnitValuation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.TeichmullerUnitValuation in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.gradedDataBaseLiftIsLift (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.GradedDataBaseLiftIsLift k := by
  intro K K' _ _ _ _ _ _ p _ mt t F₀ N l X' V O _ _ _ Vp _ r' R D P j τ hL
  obtain ⟨hA, hlift, hη⟩ := hL
  obtain ⟨hj, hne, hlt⟩ := hlift
  set L := D.B.L with hLdef
  set τB : Fin D.cB.n → O := fun i => ∏ l, τ l ^ L.a i l with hτB
  have hB : ∀ i ∈ D.cB.C.xs, ∃ w, IsUnit w ∧
      j (L.Φ (D.cB.C.coord i)) = WittVector.teichmuller p (τB i) * w := by
    intro i hi
    obtain ⟨w, hw, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.TeichmullerUnitValuation.exists_isUnit_prod_eq_teichmuller_prod_mul (p := p) Finset.univ
      (fun l => j (D.c.C.coord l) ^ L.a i l) (fun l => τ l ^ L.a i l) (by
        intro l _
        by_cases hl : l ∈ D.c.C.xs
        · obtain ⟨w, hw, e⟩ := hj l hl
          exact ⟨w ^ L.a i l, hw.pow _, by simp only [e, mul_pow, map_pow]⟩
        · exact ⟨1, isUnit_one, by simp [L.a_zero i l hl]⟩)
    refine ⟨w * j (L.u i), hw.mul ((L.u_unit i).map j), ?_⟩
    rw [L.hx i hi, map_mul, map_prod]
    simp only [map_pow] at e ⊢
    rw [e, mul_assoc]
  obtain ⟨w1, hw1, e1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.TeichmullerUnitValuation.exists_isUnit_prod_eq_teichmuller_prod_mul (p := p) Finset.univ
    (fun l => j (D.c.C.coord l) ^ D.c.C.α l) (fun l => τ l ^ D.c.C.α l) (by
      intro l _
      by_cases hl : l ∈ D.c.C.xs
      · obtain ⟨w, hw, e⟩ := hj l hl
        exact ⟨w ^ D.c.C.α l, hw.pow _, by simp only [e, mul_pow, map_pow]⟩
      · exact ⟨1, isUnit_one, by simp [D.c.C.α_zero l hl]⟩)
  obtain ⟨w2, hw2, e2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.TeichmullerUnitValuation.exists_isUnit_prod_eq_teichmuller_prod_mul (p := p) Finset.univ
    (fun i => j (L.Φ (D.cB.C.coord i)) ^ D.cB.C.α i) (fun i => τB i ^ D.cB.C.α i) (by
      intro i _
      by_cases hi : i ∈ D.cB.C.xs
      · obtain ⟨w, hw, e⟩ := hB i hi
        exact ⟨w ^ D.cB.C.α i, hw.pow _, by simp only [e, mul_pow, map_pow]⟩
      · exact ⟨1, isUnit_one, by simp [D.cB.C.α_zero i hi]⟩)
  have hπ := congrArg j L.hπ
  simp only [map_prod, map_mul, map_pow] at hπ
  rw [e1, e2, mul_assoc] at hπ
  have hv : Vp.v (∏ i, τB i ^ D.cB.C.α i) = Vp.v (∏ l, τ l ^ D.c.C.α l) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.TeichmullerUnitValuation.v_eq_of_teichmuller_mul_unit_eq Vp hw2 (hw1.mul ((L.wπ_unit).map j)) hπ
  have hBaseLift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp D.cB.C (j.comp L.Φ) τB := by
    refine ⟨fun i hi => hB i hi, ?_, ?_⟩
    · intro h0
      apply hne
      apply Vp.eq_zero
      rw [← hv, h0, map_zero]
    · rw [hv]
      exact hlt
  refine ⟨τB, ⟨?_, hBaseLift, ?_⟩, hv, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp D.cB.n D.cB.S D.cB.C _ τB hBaseLift⟩
  · intro a ha
    obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨a, ha⟩)
    obtain ⟨a', ha', -⟩ := D.hΦ ⟨a, ha⟩ sB hsB
    have e : (IsScalarTower.toAlgHom k K K') a = (a' : K') := ha'.symm
    rw [e]
    exact hA _ a'.2
  · intro a sB hsB
    obtain ⟨a', ha', hι⟩ := D.hΦ a sB hsB
    obtain ⟨h, he⟩ := hη a' (L.Φ sB) hι.symm
    have e : (IsScalarTower.toAlgHom k K K') (a : K) = (a' : K') := ha'.symm
    refine ⟨e ▸ h, ?_⟩
    rw [RingHom.comp_apply, he]
    congr 1
    exact Subtype.ext e.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
