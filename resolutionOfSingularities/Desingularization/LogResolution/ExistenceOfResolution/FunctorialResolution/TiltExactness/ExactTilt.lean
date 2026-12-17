import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.AdicLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.BoundaryCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.ValuationNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.ExactTilt
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.norm_le_of_teichmuller_congruence (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : S →+* O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (C.equation p)))
    (hii : ∀ s, j s - WittVector.teichmuller p (τ s) ∈
      Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ), j (C.equation p)} : Set (WittVector p O))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (C.equation p)) (p : WittVector p O) ≤ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) := by
  obtain ⟨-, hmul, -, hiff, -, hle1, hcong, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  have hx : τ (∏ i, C.coord i ^ C.α i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ := by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  have hm := hii (∏ i, C.coord i ^ C.α i)
  rw [hx] at hm
  have hm' : j (∏ i, C.coord i ^ C.α i) ∈
      Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ), j (C.equation p)} : Set (WittVector p O)) := by
    have := Ideal.add_mem _ hm (Ideal.subset_span (Set.mem_insert _ _))
    rwa [sub_add_cancel] at this
  have h1 := (hiff _ _).2 hm'
  have hFF : (p : WittVector p O) - j (∏ i, C.coord i ^ C.α i) * j C.g = j (C.equation p) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast]
  rw [hcong _ (j (∏ i, C.coord i ^ C.α i) * j C.g) (by rw [hFF]; exact Ideal.mem_span_singleton_self _), hmul]
  exact (mul_le_of_le_one_right zero_le (hle1 _)).trans h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exact_tilt_local (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (hφb : φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ) (hfs : φb.FormallySmooth)
    (j : S →+* WittVector p O) (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (C.equation p))) (hcorr : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) (j' : S' →+* WittVector p O)
    (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (C'.equation p))) (hspan : Ideal.span {j' (C'.equation p)} = Ideal.span {j (C.equation p)})
    (hjj' : ∀ x, j' (Φ.Φ x) - j x ∈ Ideal.span {j (C.equation p)}) :
    ∃ τb' : (S' ⧸ Ideal.span {((p : ℕ) : S')}) →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp C' j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') ∧ τb'.comp φb = τb := by
  classical
  obtain ⟨⟨hϖ0, hϖ1⟩, hi, hii⟩ := hcorr
  obtain ⟨-, -, -, hiff, -, -, hcong, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  have hNN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C'.equation p)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_congr_span Vp hspan
  have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.norm_le_of_teichmuller_congruence Vp C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) hξ hii
  have hcompl := Vp.complete _ hϖ0 hϖ1
  let η : (S' ⧸ Ideal.span {((p : ℕ) : S')}) →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (WittVector.constantCoeff.comp j')) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [RingHom.comp_apply, map_mul]
      rw [show WittVector.constantCoeff (j' ((p : ℕ) : S')) = 0 by rw [map_natCast, map_natCast, CharP.cast_eq_zero],
        map_zero, mul_zero])
  have hη : η.comp φb = (Ideal.Quotient.mk _).comp τb := by
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun a => ?_
    have h1 := RingHom.congr_fun hφb a
    simp only [RingHom.comp_apply] at h1 ⊢
    rw [h1]
    simp only [η, Ideal.Quotient.lift_mk, RingHom.comp_apply]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have e : WittVector.constantCoeff (j' (Φ.Φ a)) - τb (Ideal.Quotient.mk _ a) =
        WittVector.constantCoeff (j' (Φ.Φ a) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a)) := by
      rw [map_sub, WittVector.constantCoeff_apply (WittVector.teichmuller p _),
        WittVector.teichmuller_coeff_zero]; rfl
    rw [e]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.dvd_constantCoeff_of_uNorm_le Vp hξ hp
    apply (hiff _ _).2
    have e2 : j' (Φ.Φ a) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a) =
        (j' (Φ.Φ a) - j a) + (j a - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a)) := by ring
    rw [e2]
    refine Ideal.add_mem _ ?_ (hii a)
    exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (hjj' a)
  obtain ⟨τb', hτ1, hτ2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_adic_lift_of_formallySmooth φb hfs _ hcompl τb η hη
  refine ⟨τb', ?_, hτ1⟩
  have hττ : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' (Φ.Φ a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a := fun a => by
    show τb' (Ideal.Quotient.mk _ (Φ.Φ a)) = τb (Ideal.Quotient.mk _ a)
    have h1 := RingHom.congr_fun hφb a
    simp only [RingHom.comp_apply] at h1
    rw [← h1, ← RingHom.comp_apply τb' φb, hτ1]
  have hϖϖ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' Φ.wπ := by
    have h := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') Φ.hπ
    rw [hττ, map_mul] at h
    simpa only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow] using h
  have hvw : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' Φ.wπ) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.valuation_unit_eq_one Vp (Φ.wπ_unit.map _)
  have hvϖ : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) = Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) := by rw [hϖϖ, map_mul, hvw, mul_one]
  have hϖ'0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') ≠ 0 := fun h => hϖ0 (by rw [hϖϖ, h, zero_mul])
  have hII : ∀ s', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (C.equation p)) (j' s' - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' s')) ≤
      Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) := by
    intro s'
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_le_of_dvd_constantCoeff Vp hξ hp
    have h := RingHom.congr_fun hτ2 (Ideal.Quotient.mk _ s')
    simp only [RingHom.comp_apply, η, Ideal.Quotient.lift_mk] at h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
    rw [map_sub, WittVector.constantCoeff_apply (WittVector.teichmuller p _),
      WittVector.teichmuller_coeff_zero, ← dvd_neg, neg_sub]
    exact h
  refine ⟨⟨hϖ'0, hvϖ ▸ hϖ1⟩, ?_, ?_⟩
  · intro l hl
    rw [hNN, hvϖ]
    by_cases hlt : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' (C'.coord l)) < 1
    · letI : Field (O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.maximalValuationIdeal Vp) := Ideal.Quotient.field _
      let ρ' : (S' ⧸ Ideal.span {((p : ℕ) : S')}) →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.maximalValuationIdeal Vp := (Ideal.Quotient.mk _).comp τb'
      have hz : ∀ x, Vp.v (τb' x) < 1 → ρ' x = 0 := fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
      obtain ⟨i, hixs, hai⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_boundary_coordinate_hit C C' Φ (ρ'.comp (Ideal.Quotient.mk _)) l hl (hz _ hlt)
      let E : S' := (∏ k, C'.coord k ^ (if k = l then Φ.a i k - 1 else Φ.a i k)) * Φ.u i
      have hE : Φ.Φ (C.coord i) = C'.coord l * E := by
        have hk : ∀ k, C'.coord k ^ Φ.a i k =
            C'.coord k ^ (if k = l then Φ.a i k - 1 else Φ.a i k) * (if k = l then C'.coord l else 1) := by
          intro k
          by_cases hk : k = l
          · subst hk; simp only [if_pos rfl]; exact (pow_sub_one_mul (by omega) _).symm
          · simp only [if_neg hk, mul_one]
        rw [Φ.hx i hixs, Finset.prod_congr rfl (fun k _ => hk k), Finset.prod_mul_distrib]
        simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true, E]
        ring
      clear_value E
      have hEu : ¬ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' E) < 1 := by
        intro hE1
        refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.not_split_boundary C p φb hfs ρ' i (Ideal.Quotient.mk _ (C'.coord l)) (Ideal.Quotient.mk _ E)
          (hz _ hlt) (hz _ hE1) ?_
        have h1 := RingHom.congr_fun hφb (C.coord i)
        simp only [RingHom.comp_apply] at h1
        rw [h1, hE, map_mul]
      have hvE : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' E) = 1 := le_antisymm (Vp.le_one _) (not_lt.1 hEu)
      have hτi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (C.coord i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' (C'.coord l) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' E := by rw [← hττ, hE, map_mul]
      have hvi : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (C.coord i)) = Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' (C'.coord l)) := by rw [hτi, map_mul, hvE, mul_one]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_transfer Vp hξ hϖ1 hvE (e := j' E) ?_ (hII E)
      have hc := hi i hixs
      rw [hvi] at hc
      have e3 : j' (C'.coord l) * j' E -
          WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' (C'.coord l)) * WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' E) =
          j' (Φ.Φ (C.coord i)) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (C.coord i)) := by
        rw [hE, hτi, map_mul, map_mul]
      rw [e3, hcong _ (j (C.coord i) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (C.coord i)))
        (by rw [sub_sub_sub_cancel_right]; exact hjj' _)]
      exact hc
    · have h1 : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' (C'.coord l)) = 1 := le_antisymm (Vp.le_one _) (not_lt.1 hlt)
      rw [h1, mul_one]; exact hII _
  · intro s'
    rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ').2.2.2.1, hNN, hvϖ]
    exact hII s'

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exact_tilt (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.TiltPointsLiftExactly.{u} p := by
  intro s X X' f _ χ L γ _ χ' L' γ' _ Φ φq φb _ hφb _ hsm _ O _ _ _ Vp _ _ j τb hj hcorr j' hj' hspan hjj'
  have hfs : φb.FormallySmooth :=
    RingHom.Smooth.formallySmooth (HasRingHomProperty.Spec_iff (P := @Smooth).mp hsm)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exact_tilt_local Vp χ.C χ'.C Φ φb hφb hfs j τb hj.2 hcorr j' hj'.2 hspan hjj'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.ExactTilt
