import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.BaseRingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltChartComparison
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S]

theorem LiesOnChart.isDistinguished_definingEquation {C : StrictLogChart p n S} {j : S →+* WittVector p O} (h : LiesOnChart V C j) : IsDistinguished V (j (C.definingEquation p)) :=
  let ⟨τ, h⟩ := h; Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j τ h

theorem LiesOnChart.normAt_monomial_lt_one {C : StrictLogChart p n S} {j : S →+* WittVector p O} (h : LiesOnChart V C j) : normAt V C j C.monomial < 1 := by
  obtain ⟨τ, h'⟩ := id h
  exact (untiltNorm_monomial_of_isLift V h' h.isDistinguished_definingEquation).trans_lt h'.2.2

theorem LiesOnChart.normAt_monomial_ne_zero {C : StrictLogChart p n S} {j : S →+* WittVector p O} (h : LiesOnChart V C j) : normAt V C j C.monomial ≠ 0 :=
  let ⟨_, h'⟩ := id h; untiltNorm_monomial_ne_zero_of_isLift V h' h.isDistinguished_definingEquation

theorem LiesOnChart.comp_logLift {S' : Type u} [CommRing S'] {C : StrictLogChart p n S} {C' : StrictLogChart p n S'} (L : LogLift p C C')
    {j : S' →+* WittVector p O}
    (h : LiesOnChart V C' j) : LiesOnChart V C (j.comp L.Φ) := let ⟨_, h⟩ := h; exists_isLift_comp_toRingHom V L h

theorem normAt_comp_logLift {S' : Type u} [CommRing S'] {C : StrictLogChart p n S} {C' : StrictLogChart p n S'} (L : LogLift p C C')
    (j : S' →+* WittVector p O)
    (s : S) : normAt V C (j.comp L.Φ) s = normAt V C' j (L.Φ s) := by
  refine untiltNorm_congr V ?_ _
  rw [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul, span_singleton_isUnit_mul (L.v_unit.map j)]

theorem liesOver_comp_logLift {S' : Type u} [CommRing S'] {C : StrictLogChart p n S} {C' : StrictLogChart p n S'} (L : LogLift p C C')
    {j' : S' →+* WittVector p O}
    {j : S →+* WittVector p O} (h : LiesOver C C' L.Φ j' j) : LiesOver C C (RingHom.id S) (j'.comp L.Φ) j :=
  ⟨by rw [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul, span_singleton_isUnit_mul (L.v_unit.map j'), h.1], h.2⟩

theorem normAt_tiltChart (C : StrictLogChart p n S) (j : S →+* WittVector p O) (s : S) :
    normAt V (tiltChart C) j s = V.v (WittVector.constantCoeff (j s)) := by
  rw [normAt, tiltChart_definingEquation, map_natCast, untiltNorm_p]

theorem untiltNorm_eq_of_sub_lt {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x y : WittVector p O}
    (h : untiltNorm V ξ (x - y) < untiltNorm V ξ y) : untiltNorm V ξ x = untiltNorm V ξ y := by
  have hadd := (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.1
  refine le_antisymm ((sub_add_cancel x y ▸ hadd (x - y) y).trans (max_le h.le le_rfl)) (not_lt.1 fun h' => ?_)
  have := untiltNorm_sub_le V hξ x (x - y)
  rw [sub_sub_cancel] at this
  exact absurd (max_lt h' h) (not_lt.2 this)

section
variable {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ : S →+* O}

theorem normAt_coord_eq_of_corresponds (hj : LiesOnChart V C j) (h : Corresponds V C j τ) {i : Fin n} (hi : i ∈ C.xs) :
    normAt V C j (C.coord i) = V.v (τ (C.coord i)) := by
  have h0 : V.v (τ (C.coord i)) ≠ 0 := fun h0 => h.1.1 (Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [V.eq_zero _ h0, zero_pow (by have := C.α_pos i hi; omega)]))
  have hT := (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).1 (τ (C.coord i))
  rw [← hT]
  refine untiltNorm_eq_of_sub_lt hj.isDistinguished_definingEquation ((h.2.1 i hi).trans_lt ?_)
  rw [hT]
  exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) h.1.2

theorem normAt_monomial_eq_of_corresponds (hj : LiesOnChart V C j) (h : Corresponds V C j τ) : normAt V C j C.monomial = V.v (boundaryMonomialAt C τ) := by
  rw [normAt, StrictLogChart.monomial, map_prod, untiltNorm_prod V hj.isDistinguished_definingEquation, boundaryMonomialAt, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, untiltNorm_pow V hj.isDistinguished_definingEquation, map_pow]
  by_cases hi : i ∈ C.xs
  · exact congrArg (· ^ _) (normAt_coord_eq_of_corresponds hj h hi)
  · simp [C.α_zero i hi]

theorem max_normAt_monomial_eq_of_corresponds (hj : LiesOnChart V C j) (h : Corresponds V C j τ) (s : S) :
    max (V.v (τ s)) (normAt V C j C.monomial) = max (normAt V C j s) (normAt V C j C.monomial) := by
  obtain ⟨hT, -, hadd, hle, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation
  have h1 := (hle _ _).2 (h.2.2 s)
  rw [← normAt_monomial_eq_of_corresponds hj h] at h1
  refine le_antisymm (max_le ?_ (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  · have := untiltNorm_sub_le V hj.isDistinguished_definingEquation (j s) (j s - WittVector.teichmuller p (τ s))
    rw [sub_sub_cancel, hT] at this
    exact this.trans (max_le_max le_rfl h1)
  · have := hadd (j s - WittVector.teichmuller p (τ s)) (WittVector.teichmuller p (τ s))
    rw [sub_add_cancel, hT] at this
    exact this.trans (max_le (h1.trans (le_max_right _ _)) (le_max_left _ _))

theorem exists_liesOnChart_tiltChart_corresponds (hAC : MonicPolynomialsHaveRoots V) (hj : LiesOnChart V C j) : ∃ jt, LiesOnChart V (tiltChart C) jt ∧
    Corresponds V C j ((WittVector.constantCoeff : WittVector p O →+* O).comp jt) := by
  obtain ⟨τ₀, h₀⟩ := id hj
  choose σ hσ using fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.sharpSurjectiveOfAlgClosed V hAC _ hj.isDistinguished_definingEquation (j (C.coord i))
  obtain ⟨t, -, hc, -⟩ := everyPointCorrespondsToTilt_of_untiltNormIsValuation V n S (ChartDistanceProperties.untiltNormIsValuation V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V) (teichmullerLiftIsChartLift V n S) hAC C j τ₀ σ h₀
    hj.isDistinguished_definingEquation hσ
  obtain ⟨P, hT, -⟩ := existsUniqueTeichmullerLift (p := p) (O := O) n S C t
  exact ⟨P, ⟨_, (teichmullerLiftIsChartLift V n S C t P hc.1 hT).1⟩, hT.1.symm ▸ hc⟩

theorem exists_liesOnChart_corresponds_of_tiltChart (hAC : MonicPolynomialsHaveRoots V) {jt : S →+* WittVector p O} (hj : LiesOnChart V (tiltChart C) jt) :
    ∃ j, LiesOnChart V C j ∧ Corresponds V C j ((WittVector.constantCoeff : WittVector p O →+* O).comp jt) := by
  have e : V.v (boundaryMonomialAt C ((WittVector.constantCoeff : WittVector p O →+* O).comp jt)) =
      normAt V (tiltChart C) jt (tiltChart C).monomial := by
    rw [normAt_tiltChart]; simp [boundaryMonomialAt, StrictLogChart.monomial, map_prod, map_pow]
  have htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C ((WittVector.constantCoeff : WittVector p O →+* O).comp jt) :=
    ⟨fun h0 => hj.normAt_monomial_ne_zero (by rw [← e, h0, map_zero]), e ▸ hj.normAt_monomial_lt_one⟩
  obtain ⟨P, hT, -⟩ := existsUniqueTeichmullerLift (p := p) (O := O) n S C ((WittVector.constantCoeff : WittVector p O →+* O).comp jt)
  exact ⟨P, ⟨_, (teichmullerLiftIsChartLift V n S C _ P htp hT).1⟩, corresponds_of_isTeichmullerLift V hAC htp hT⟩

end

variable {b : Bool} {Co Cs : StrictLogChart p n S}

theorem IsTiltRelated.monomial_eq (h : IsTiltRelated b Co Cs) : Co.monomial = Cs.monomial := by cases b <;> (obtain rfl : _ = _ := h; rfl)
theorem IsTiltRelated.symm (h : IsTiltRelated b Co Cs) : IsTiltRelated (!b) Cs Co := by cases b <;> exact h
theorem AreCorrespondingPoints.symm {jo js : S →+* WittVector p O} (h : AreCorrespondingPoints V b Co Cs jo js) : AreCorrespondingPoints V (!b) Cs Co js jo := by
  cases b <;> exact ⟨h.2.1, h.1, h.2.2⟩

theorem exists_areCorrespondingPoints_left (hAC : MonicPolynomialsHaveRoots V) (ht : IsTiltRelated b Co Cs) {js : S →+* WittVector p O} (h : LiesOnChart V Cs js) :
    ∃ jo, AreCorrespondingPoints V b Co Cs jo js := by
  cases b <;> obtain rfl : _ = _ := ht
  · obtain ⟨j, h1, h2⟩ := exists_liesOnChart_corresponds_of_tiltChart hAC h; exact ⟨j, h1, h, h2⟩
  · obtain ⟨j, h1, h2⟩ := exists_liesOnChart_tiltChart_corresponds hAC h; exact ⟨j, h1, h, h2⟩

theorem exists_areCorrespondingPoints_right (hAC : MonicPolynomialsHaveRoots V) (ht : IsTiltRelated b Co Cs) {jo : S →+* WittVector p O} (h : LiesOnChart V Co jo) :
    ∃ js, AreCorrespondingPoints V b Co Cs jo js := by
  obtain ⟨j, hj⟩ := exists_areCorrespondingPoints_left hAC ht.symm h
  exact ⟨j, by simpa using hj.symm⟩

variable {jo js : S →+* WittVector p O}

theorem AreCorrespondingPoints.normAt_coord_eq_of_mem_logCoords (ht : IsTiltRelated b Co Cs) (h : AreCorrespondingPoints V b Co Cs jo js) {i : Fin n} (hi : i ∈ Cs.xs) :
    normAt V Co jo (Cs.coord i) = normAt V Cs js (Cs.coord i) := by
  cases b <;> obtain rfl : _ = _ := ht
  · rw [normAt_tiltChart]; exact normAt_coord_eq_of_corresponds h.1 h.2.2 hi
  · rw [normAt_tiltChart]; exact (normAt_coord_eq_of_corresponds h.2.1 h.2.2 hi).symm

theorem AreCorrespondingPoints.normAt_monomial_eq (ht : IsTiltRelated b Co Cs) (h : AreCorrespondingPoints V b Co Cs jo js) : normAt V Co jo Cs.monomial = normAt V Cs js Cs.monomial := by
  have e : ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O),
      V.v (boundaryMonomialAt C ((WittVector.constantCoeff : WittVector p O →+* O).comp j)) =
        V.v (WittVector.constantCoeff (j C.monomial)) := fun C j => by
    simp [boundaryMonomialAt, StrictLogChart.monomial, map_prod, map_pow]
  cases b <;> obtain rfl : _ = _ := ht
  · rw [normAt_tiltChart]; exact (normAt_monomial_eq_of_corresponds h.1 h.2.2).trans (e _ _)
  · rw [normAt_tiltChart]; exact ((normAt_monomial_eq_of_corresponds h.2.1 h.2.2).trans (e _ _)).symm

theorem AreCorrespondingPoints.max_normAt_monomial_eq (ht : IsTiltRelated b Co Cs) (h : AreCorrespondingPoints V b Co Cs jo js) (s : S) :
    max (normAt V Co jo s) (normAt V Cs js Cs.monomial) = max (normAt V Cs js s) (normAt V Cs js Cs.monomial) := by
  have e := h.normAt_monomial_eq ht
  cases b <;> obtain rfl : _ = _ := ht
  · rw [← e, normAt_tiltChart _ js s]; exact (max_normAt_monomial_eq_of_corresponds h.1 h.2.2 s).symm
  · rw [normAt_tiltChart]; exact max_normAt_monomial_eq_of_corresponds h.2.1 h.2.2 s

theorem AreCorrespondingPoints.normAt_eq_of_normAt_monomial_lt (ht : IsTiltRelated b Co Cs) (h : AreCorrespondingPoints V b Co Cs jo js) {s : S} (hs : normAt V Cs js Cs.monomial < normAt V Cs js s) :
    normAt V Co jo s = normAt V Cs js s := by
  have := h.max_normAt_monomial_eq ht s
  rw [max_eq_left hs.le] at this
  rcases max_eq_iff.1 this with h1 | h1
  · exact h1.1
  · exact absurd h1.1 hs.ne

theorem AreCorrespondingPoints.normAt_lt_one_iff (ht : IsTiltRelated b Co Cs) (h : AreCorrespondingPoints V b Co Cs jo js) (s : S) : normAt V Co jo s < 1 ↔ normAt V Cs js s < 1 := by
  have e := h.max_normAt_monomial_eq ht s
  have h1 := h.2.1.normAt_monomial_lt_one
  exact ⟨fun h' => (max_lt_iff.1 (e ▸ max_lt h' h1)).1, fun h' => (max_lt_iff.1 (e ▸ max_lt h' h1)).1⟩

theorem AreCorrespondingPoints.comp_logLift {S' : Type u} [CommRing S'] {Co' Cs' : StrictLogChart p n S'} (Lo : LogLift p Co Co') (Ls : LogLift p Cs Cs')
    (hΦ : Lo.Φ = Ls.Φ) {jo' js' : S' →+* WittVector p O} (h : AreCorrespondingPoints V b Co' Cs' jo' js') :
    AreCorrespondingPoints V b Co Cs (jo'.comp Ls.Φ) (js'.comp Ls.Φ) := by
  refine ⟨hΦ ▸ h.1.comp_logLift Lo, h.2.1.comp_logLift Ls, ?_⟩
  cases b
  · exact hΦ ▸ corresponds_comp_logLift V _ _ Lo jo' _ h.1.isDistinguished_definingEquation h.2.2
  · exact corresponds_comp_logLift V _ _ Ls js' _ h.2.1.isDistinguished_definingEquation h.2.2

theorem AreCorrespondingPoints.isNear_and_max_chartDistance_monomial_eq (hAC : MonicPolynomialsHaveRoots V) (ht : IsTiltRelated b Co Cs) {jo₂ js₂ : S →+* WittVector p O} (h : AreCorrespondingPoints V b Co Cs jo js)
    (h₂ : AreCorrespondingPoints V b Co Cs jo₂ js₂) (hn : IsNear V Cs js js₂) (hd : chartDistance V Cs js js₂ < 1) :
    IsNear V Co jo jo₂ ∧ chartDistance V Co jo jo₂ < 1 ∧
      Max.max (chartDistance V Co jo jo₂) (normAt V Cs js Cs.monomial) = Max.max (chartDistance V Cs js js₂) (normAt V Cs js Cs.monomial) := by
  have e := h.normAt_monomial_eq ht
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, -⟩ := id h
  obtain ⟨⟨_, b1⟩, ⟨_, b2⟩, -⟩ := id h₂
  cases b <;> obtain rfl : _ = _ := ht
  · obtain ⟨hi, hm⟩ := ChartDistance.correspondenceDistanceOfUniformNear V S hAC Co jo jo₂ _ _ _ _ a1 b1 h.1.isDistinguished_definingEquation h₂.1.isDistinguished_definingEquation h.2.2 h₂.2.2
    rw [isNear_iff_tiltUniformlyNear_of_cofactor_eq_zero V rfl] at hn
    rw [chartDistance_eq_tiltDist_of_cofactor_eq_zero V (C := tiltChart Co) rfl] at hd ⊢
    obtain ⟨c1, c2⟩ := hi.2 ⟨hn, hd⟩
    refine ⟨c1, c2, ?_⟩
    rw [← e]
    have := hm c1 c2
    rw [← normAt_monomial_eq_of_corresponds h.1 h.2.2] at this
    exact this
  · obtain ⟨hi, hm⟩ := ChartDistance.correspondenceDistanceOfUniformNear V S hAC Cs js js₂ _ _ _ _ a2 b2 h.2.1.isDistinguished_definingEquation h₂.2.1.isDistinguished_definingEquation h.2.2 h₂.2.2
    obtain ⟨c1, c2⟩ := hi.1 ⟨hn, hd⟩
    rw [isNear_iff_tiltUniformlyNear_of_cofactor_eq_zero V rfl, chartDistance_eq_tiltDist_of_cofactor_eq_zero V rfl]
    refine ⟨c1, c2, ?_⟩
    have := hm hn hd
    rw [← normAt_monomial_eq_of_corresponds h.2.1 h.2.2] at this
    exact this.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
