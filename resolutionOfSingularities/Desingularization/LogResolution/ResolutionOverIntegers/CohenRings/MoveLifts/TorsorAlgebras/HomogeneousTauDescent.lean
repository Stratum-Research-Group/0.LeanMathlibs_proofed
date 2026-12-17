import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartProjectionTauDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartProjection

namespace ChartSectionCoordinates

variable {p : ℕ} {n : ℕ} {S : Type u} [CommRing S]

theorem prod_eq_prod_sumMap_val {M : Type*} [CommMonoid M] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {r' : ℕ} (F : Fin n ⊕ Fin r' → M)
    (hF : ∀ i ∉ C.xs, F (Sum.inl i) = 1) : ∏ v, F v = ∏ v : ↥C.xs ⊕ Fin r', F (Sum.map Subtype.val id v) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ C.xs) (fun i _ hi => hF i hi)]
  exact (Finset.prod_coe_sort C.xs (fun i => F (Sum.inl i))).symm

theorem sum_eq_sum_sumMap_val {M : Type*} [AddCommMonoid M] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {r' : ℕ} (F : Fin n ⊕ Fin r' → M)
    (hF : ∀ i ∉ C.xs, F (Sum.inl i) = 0) : ∑ v, F v = ∑ v : ↥C.xs ⊕ Fin r', F (Sum.map Subtype.val id v) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ C.xs) (fun i _ hi => hF i hi)]
  exact (Finset.sum_coe_sort C.xs (fun i => F (Sum.inl i))).symm

def extendByZero (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {r' : ℕ} (f : ↥C.xs ⊕ Fin r' → ℕ) : Fin n ⊕ Fin r' → ℕ
  | Sum.inl i => if hi : i ∈ C.xs then f (Sum.inl ⟨i, hi⟩) else 0
  | Sum.inr e => f (Sum.inr e)

theorem extendByZero_sumMap_val (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {r' : ℕ} (f : ↥C.xs ⊕ Fin r' → ℕ) (v : ↥C.xs ⊕ Fin r') :
    extendByZero C f (Sum.map Subtype.val id v) = f v := by
  rcases v with i | e
  · simp [extendByZero, i.2]
  · simp [extendByZero]

theorem extendByZero_of_not_mem (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {r' : ℕ} (f : ↥C.xs ⊕ Fin r' → ℕ) {i : Fin n} (hi : i ∉ C.xs) :
    extendByZero C f (Sum.inl i) = 0 := by simp [extendByZero, hi]

variable (p : ℕ) [Fact p.Prime]

theorem chartProjection_X (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (v : Fin n ⊕ Fin r') :
    projection p C r' (algebraMap _ (TorsorCoordRing p C r') (X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) = varImage p C r' v := by
  simp [chartProjection_algebraMap, projectionPolyHom]

theorem unitCoordinateLift_sumMap_val (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (v : ↥C.xs ⊕ Fin r') :
    varImage p C r' (Sum.map Subtype.val id v) = torsorVar p C C.xs r' v := by
  rcases v with i | e
  · simp [varImage, i.2]
  · simp [varImage]

theorem chartSection_unitCoordinate (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (v : ↥C.xs ⊕ Fin r') :
    sectionHom p C r' (torsorVar p C C.xs r' v) = torsorCoordVar p C r' (Sum.map Subtype.val id v) := by
  rcases v with i | e <;> simp [chartSection_algebraMap, sectionPolyHom]

theorem chartSection_ofBase (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (s : S) :
    sectionHom p C r' (ofChartRing p C C.xs r' s) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ofChartRing (p := p) (r' := r') C s := by
  simp [chartSection_algebraMap, sectionPolyHom]

theorem isUnit_unitCoordinate (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (v : ↥C.xs ⊕ Fin r') : IsUnit (torsorVar p C C.xs r' v) := by
  refine isUnit_of_dvd_unit ?_ (IsLocalization.Away.algebraMap_isUnit (torsorDenominator p C C.xs r'))
  apply map_dvd
  rcases v with i | e
  · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _

end ChartSectionCoordinates

namespace ChartSectionCoordinates

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {j : ℕ} {W : Type} [AddCommGroup W]

theorem chartProjection_mem_weightedPiece (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) (wS : (Fin j → ℤ) →+ W)
    (wL' : Fin n ⊕ Fin r' → W) (wL : ↥C.xs ⊕ Fin r' → W) (hwi : ∀ i : ↥C.xs, wL (Sum.inl i) = wL' (Sum.inl i.1))
    (hwe : ∀ e, wL (Sum.inr e) = wL' (Sum.inr e)) {w : W} {x : TorsorCoordRing p C r'} (hx : x ∈ homogeneousSubgroup p C r' 𝒜 wS wL' w) :
    projection p C r' x ∈ weightSubgroup p C C.xs r' 𝒜 wS wL w := by
  unfold homogeneousSubgroup at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx' =>
    obtain ⟨l, s, ap, am, hs, ham, hw, he⟩ := hx'
    have he' := congrArg (projection p C r') he
    rw [map_mul, map_mul, map_prod, map_prod] at he'
    simp only [map_pow, chartProjection_X] at he'
    rw [(isChartProjection_chartProjection p C r').1 s] at he'
    rw [prod_eq_prod_sumMap_val C (fun v => varImage p C r' v ^ am v) (fun i hi => by simp [ham i hi])] at he'
    simp only [unitCoordinateLift_sumMap_val] at he'
    by_cases hA : ∃ i ∉ C.xs, 0 < ap (Sum.inl i)
    · obtain ⟨i, hi, hpos⟩ := hA
      have h0 : ∏ v, varImage p C r' v ^ ap v = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) (by simp [varImage, hi, zero_pow hpos.ne'])
      rw [h0, mul_zero] at he'
      have hu : IsUnit (∏ v : ↥C.xs ⊕ Fin r', torsorVar p C C.xs r' v ^ am (Sum.map Subtype.val id v)) :=
        IsUnit.prod_univ_iff.mpr fun v => (isUnit_unitCoordinate p C r' v).pow _
      rw [hu.mul_left_eq_zero] at he'
      rw [he']; exact zero_mem _
    · simp only [not_exists, not_and, not_lt] at hA
      have hA' : ∀ i ∉ C.xs, ap (Sum.inl i) = 0 := fun i hi => Nat.le_zero.mp (hA i hi)
      rw [prod_eq_prod_sumMap_val C (fun v => varImage p C r' v ^ ap v) (fun i hi => by simp [hA' i hi])] at he'
      simp only [unitCoordinateLift_sumMap_val] at he'
      apply AddSubgroup.subset_closure
      refine ⟨l, s, fun v => ap (Sum.map Subtype.val id v), fun v => am (Sum.map Subtype.val id v), hs, ?_, he'⟩
      rw [← hw, sum_eq_sum_sumMap_val C (fun v => ((ap v : ℤ) - (am v : ℤ)) • wL' v) (fun i hi => by simp [hA' i hi, ham i hi])]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases v with i | e
      · simp [hwi]
      · simp [hwe]
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha

theorem exists_mem_weightedPiece_chartProjection_eq (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) (wS : (Fin j → ℤ) →+ W)
    (wL' : Fin n ⊕ Fin r' → W) (wL : ↥C.xs ⊕ Fin r' → W) (hwi : ∀ i : ↥C.xs, wL (Sum.inl i) = wL' (Sum.inl i.1))
    (hwe : ∀ e, wL (Sum.inr e) = wL' (Sum.inr e)) {w : W} {y : TorsorAlgebra p C C.xs r'} (hy : y ∈ weightSubgroup p C C.xs r' 𝒜 wS wL w) :
    ∃ x ∈ homogeneousSubgroup p C r' 𝒜 wS wL' w, projection p C r' x = y := by
  unfold weightSubgroup at hy
  induction hy using AddSubgroup.closure_induction with
  | mem y hy' =>
    refine ⟨sectionHom p C r' y, ?_, by rw [← RingHom.comp_apply, chartProjection_comp_chartSection]; rfl⟩
    obtain ⟨l, s, ap, am, hs, hw, he⟩ := hy'
    apply AddSubgroup.subset_closure
    refine ⟨l, s, extendByZero C ap, extendByZero C am, hs, fun i hi => extendByZero_of_not_mem C am hi, ?_, ?_⟩
    · rw [← hw, sum_eq_sum_sumMap_val C (fun v => ((extendByZero C ap v : ℤ) - (extendByZero C am v : ℤ)) • wL' v)
        (fun i hi => by simp [extendByZero_of_not_mem C _ hi])]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [extendByZero_sumMap_val, extendByZero_sumMap_val]
      rcases v with i | e
      · simp [hwi]
      · simp [hwe]
    · have he' := congrArg (sectionHom p C r') he
      rw [map_mul, map_mul, map_prod, map_prod] at he'
      simp only [map_pow, chartSection_unitCoordinate, chartSection_ofBase] at he'
      rw [prod_eq_prod_sumMap_val C (fun v => (algebraMap _ (TorsorCoordRing p C r') (X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) ^ extendByZero C am v)
          (fun i hi => by simp [extendByZero_of_not_mem C _ hi]),
        prod_eq_prod_sumMap_val C (fun v => (algebraMap _ (TorsorCoordRing p C r') (X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) ^ extendByZero C ap v)
          (fun i hi => by simp [extendByZero_of_not_mem C _ hi])]
      simp only [extendByZero_sumMap_val]
      exact he'
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨x', hx', rfl⟩ := hb
    exact ⟨x + x', add_mem hx hx', map_add _ _ _⟩
  | neg a _ ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    exact ⟨-x, neg_mem hx, map_neg _ _⟩

end ChartSectionCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartSectionCoordinates in
theorem tauDescentHomogeneous (p : ℕ) [Fact p.Prime] : DescendedMapInheritsGrading.{u} p := by
  intro n nB j S _ W _ C r' 𝒜 wS wL' wL τL pr' τE hwi hwe hp hD hH
  obtain rfl := eq_of_isChartProjection p hp (isChartProjection_chartProjection p C r')
  obtain ⟨hh, prh', hcomp, htau⟩ := hD
  obtain ⟨hH1, hH2⟩ := hH
  refine ⟨fun d => ?_, fun w x hx => ?_⟩
  · rw [hh, coeff_map]; exact chartProjection_mem_weightedPiece p C r' 𝒜 wS wL' wL hwi hwe (hH1 d)
  · obtain ⟨x', hx', rfl⟩ := exists_mem_weightedPiece_chartProjection_eq p C r' 𝒜 wS wL' wL hwi hwe hx
    obtain ⟨m, P, hP, hPe⟩ := hH2 w x' hx'
    refine ⟨m, MvPolynomial.map (projection p C r') P,
      fun d => by rw [coeff_map]; exact chartProjection_mem_weightedPiece p C r' 𝒜 wS wL' wL hwi hwe (hP d), ?_⟩
    have h1 := congrArg prh' hPe
    have hcP := RingHom.congr_fun hcomp P
    have hch := RingHom.congr_fun hcomp τL.h
    simp only [RingHom.comp_apply] at hcP hch
    rw [map_mul, map_pow, ← htau, hcP, hch, ← hh] at h1
    exact h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
