import Foliation.AllRanks.Local.Slicing.LiftedChartAssembly
import Foliation.AllRanks.Local.Slicing.NonzeroDegreeLifting
import Foliation.AllRanks.Local.Slicing.SliceNormality
import Foliation.AllRanks.Local.Slicing.SliceRegularity
import Foliation.AllRanks.Local.Slicing.SliceGrading

set_option linter.style.longLine false
set_option linter.unusedVariables false

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D}

theorem exists_lift_of_mem_sliceBaseRing (Q : SliceLiftChoices P) {w : Q.sliceAmbient} (hw : w ∈ P.sliceBaseRing Q.sliceMap) : ∃ f ∈ chartIntersectBase P.chart, P.sliceMapExtendByZero Q.sliceMap f = w := by
  obtain ⟨a, ha, rfl⟩ := (mem_sliceBaseRing_iff P Q.sliceMap).1 hw
  exact ⟨a, ha, sliceMapExtendByZero_coe P Q.sliceMap a⟩

theorem sliceScaledBoundary_laurentMonomial_mem_sliceField {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
    (hj : P.IsSliceMap jH) (c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) (hc : c ∈ P.gradingLattice) : laurentMonomial (P.sliceScaledBoundary jH) c ∈ P.sliceField jH := by
  have hzs := zs_ne_zero' P hP
  have hK : laurentMonomial (scaledBoundary P.chart P.boundaryScale) (-c) ∈ D.K := (hP.2.2.1.2.2.2.2.1 (-c)).2 (P.gradingLattice.neg_mem hc)
  have h1 : IsHomogeneousForSecondGrading P.chart P.boundaryScale c (1 : E) :=
    ⟨laurentMonomial (scaledBoundary P.chart P.boundaryScale) (-c), hK, by rw [← laurentMonomial_add hzs, neg_add_cancel]; simp [laurentMonomial]⟩
  have h1O : (1 : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := (scaledBoundaryNormalization P.chart P.boundaryScale).one_mem
  have := sliceMapExtendByZero_mul_laurentMonomial_inv_mem_sliceField P jH hP hj c h1O h1
  have hj1 : P.sliceMapExtendByZero jH (1 : E) = 1 := by
    rw [sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.one_mem]; exact map_one jH
  rw [hj1, one_mul] at this
  have := (P.sliceField jH).inv_mem this
  rwa [inv_inv] at this

theorem exists_homogeneous_lift {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
    (hj : P.IsSliceMap jH) (c0 : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) {fb k₀ : EH} (hfb : fb ∈ P.sliceScaledNormalization jH)
    (hk₀ : k₀ ∈ P.sliceField jH) (hfbk : fb = k₀ * laurentMonomial (P.sliceScaledBoundary jH) c0) :
    ∃ f : E, f ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ IsHomogeneousForSecondGrading P.chart P.boundaryScale c0 f ∧ P.sliceMapExtendByZero jH f = fb := by
  classical
  obtain ⟨o, ho, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hfb
  obtain ⟨s, F, hF, hoF⟩ := hP.2.2.1.2.2.2.2.2.2.1 (o : E) ho
  have hzs := zs_ne_zero' P hP
  have hzb := zb_ne_zero P jH hP hj
  have hK : ∀ c ∈ P.gradingLattice, laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ D.K := fun c hc => (hP.2.2.1.2.2.2.2.1 c).2 hc
  have hR : ∀ c ∈ s, F c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ P.chart.R := fun c hc => scaledBoundaryNormalization_le_R P hP (hF c hc).2
  set S := s.filter (fun c => c - c0 ∈ P.gradingLattice) with hS
  have hSR : ∀ c ∈ S, F c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ P.chart.R := fun c hc => hR c (Finset.mem_filter.1 hc).1
  refine ⟨∑ c ∈ S, F c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c, sum_mem fun c hc => (hF c (Finset.mem_filter.1 hc).1).2, ?_, ?_⟩
  · refine ⟨∑ c ∈ S, F c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (c - c0), sum_mem fun c hc =>
      D.K.mul_mem (hF c (Finset.mem_filter.1 hc).1).1 (hK _ (Finset.mem_filter.1 hc).2), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, ← laurentMonomial_add hzs, sub_add_cancel]
  ·
    set g : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → EH := fun c => P.sliceMapExtendByZero jH (F c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) * (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹
      with hgdef
    have hgK : ∀ c ∈ s, g c ∈ P.sliceField jH := fun c hc =>
      sliceMapExtendByZero_mul_laurentMonomial_inv_mem_sliceField P jH hP hj c (hF c hc).2 ⟨F c, (hF c hc).1, rfl⟩
    have hgz : ∀ c, g c * laurentMonomial (P.sliceScaledBoundary jH) c = P.sliceMapExtendByZero jH (F c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) := fun c => by
      rw [hgdef]; exact inv_mul_cancel_right₀ (laurentMonomial_ne_zero hzb c) _
    have hjo : jH o = ∑ c ∈ s, g c * laurentMonomial (P.sliceScaledBoundary jH) c := by
      rw [← sliceMapExtendByZero_coe, hoF, sliceMapExtendByZero_sum P jH _ _ hR]
      exact Finset.sum_congr rfl fun c _ => (hgz c).symm

    let x : Option (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) := fun i => i.elim c0 id
    let h : Option (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → EH := fun i => i.elim (-k₀) g
    have hh : ∀ i ∈ s.insertNone, h i ∈ P.sliceField jH := by
      intro i hi
      cases i with
      | none => exact (P.sliceField jH).neg_mem hk₀
      | some c => exact hgK c (Finset.some_mem_insertNone.1 hi)
    have hsum : ∑ i ∈ s.insertNone, h i * laurentMonomial (P.sliceScaledBoundary jH) (x i) = 0 := by
      rw [Finset.sum_insertNone]
      show -k₀ * laurentMonomial (P.sliceScaledBoundary jH) c0 + ∑ c ∈ s, g c * laurentMonomial (P.sliceScaledBoundary jH) c = 0
      rw [← hjo, hfbk]; ring
    have hc := eq_zero_of_sum_mul_laurentMonomial_eq_zero hzb (sliceScaledBoundary_laurentMonomial_mem_sliceField hP jH hj) (eq_zero_of_sum_mul_laurentMonomial_zb_eq_zero P jH hP hj) s.insertNone x h hh hsum c0
    rw [Finset.sum_insertNone] at hc
    change (if c0 - c0 ∈ P.gradingLattice then -k₀ * laurentMonomial (P.sliceScaledBoundary jH) c0 else 0) +
      ∑ c ∈ s, (if c - c0 ∈ P.gradingLattice then g c * laurentMonomial (P.sliceScaledBoundary jH) c else 0) = 0 at hc
    rw [sub_self, if_pos P.gradingLattice.zero_mem, ← Finset.sum_filter] at hc
    rw [sliceMapExtendByZero_sum P jH _ _ hSR, hfbk]
    rw [← hS] at hc
    have : ∑ c ∈ S, P.sliceMapExtendByZero jH (F c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) = ∑ c ∈ S, g c * laurentMonomial (P.sliceScaledBoundary jH) c :=
      Finset.sum_congr rfl fun c _ => (hgz c).symm
    rw [this]
    linear_combination hc

theorem exists_degreeZeroLift {n ρ : ℕ} (Q : SliceLiftChoices P) (hQ : Q.IsAdmissible n ρ) {z : Q.sliceAmbient} (hzK : z ∈ P.sliceField Q.sliceMap) (hq : Q.sliceChart.IsAdmissibleQuotient z) :
    ∃ f g : E, Q.IsDegreeZeroLift z f g := by
  obtain ⟨hP, -, hj, -⟩ := hQ
  obtain ⟨F, G, hFG, -, hFint, hGA, hG0, hGU⟩ := hq
  have hGA' : G ∈ P.sliceAffineRing Q.sliceMap := hGA
  have hGK : G ∈ P.sliceField Q.sliceMap := hGA'.2
  have hFK : F ∈ P.sliceField Q.sliceMap := by
    have : F = z * G := by rw [hFG, div_mul_cancel₀ _ hG0]
    rw [this]; exact mul_mem hzK hGK
  have hFA : F ∈ P.sliceAffineRing Q.sliceMap := by
    have hle := sliceAffineImage_le_sliceAffineRing P Q.sliceMap hP
    letI : Algebra (P.sliceAffineImage Q.sliceMap) (P.sliceAffineRing Q.sliceMap) := (Subalgebra.inclusion hle).toAlgebra
    haveI : IsScalarTower (P.sliceAffineImage Q.sliceMap) (P.sliceAffineRing Q.sliceMap) Q.sliceAmbient := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : Algebra.IsIntegral (P.sliceAffineImage Q.sliceMap) (P.sliceAffineRing Q.sliceMap) := ⟨fun y =>
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom (P.sliceAffineImage Q.sliceMap) (P.sliceAffineRing Q.sliceMap) Q.sliceAmbient) (fun u v h => Subtype.ext h)).1 y.2.1⟩
    have hFint' : IsIntegral (P.sliceAffineRing Q.sliceMap) F := hFint
    exact ⟨isIntegral_trans _ hFint', hFK⟩
  obtain ⟨f, hf, hjf⟩ := exists_lift_of_mem_sliceBaseRing Q (sliceAffineRing_le_sliceBaseRing P Q.sliceMap hP hj hFA)
  obtain ⟨g, hg, hjg⟩ := exists_lift_of_mem_sliceBaseRing Q (sliceAffineRing_le_sliceBaseRing P Q.sliceMap hP hj hGA')
  exact ⟨f, g, F, G, hFA, hGA', hG0, hGU, hFG, hf, hg, hjf, hjg⟩

theorem exists_homogeneousCoordinateLift {n ρ : ℕ} (Q : SliceLiftChoices P) (hQ : Q.IsAdmissible n ρ) (p : Fin Q.sliceChart.c) (hap : Q.sliceChart.center p = 0) :
    ∃ (al' : Fin D.numBoundary → ℤ) (f g : E), Q.IsHomogeneousCoordinateLift p al' f g := by
  classical
  have hQ' := hQ
  obtain ⟨hP, -, hj, -, -, -, -, -, -, -, -, hRat, -⟩ := hQ
  obtain ⟨-, ⟨kb, hkb, al', hy⟩, -⟩ := hRat.2.2.1 p
  have hy' : Q.sliceChart.y p = kb * laurentMonomial Q.sliceBoundary al' := hy
  have hkb' : kb ∈ P.sliceField Q.sliceMap := hkb
  have hOshIC : IsIntegrallyClosed (P.sliceScaledNormalization Q.sliceMap) := by
    haveI : IsRegularLocalRing (P.sliceScaledNormalization Q.sliceMap) := isRegularLocalRing_sliceScaledNormalization P Q.sliceMap hP hj
    exact Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hAO : P.sliceAffineRing Q.sliceMap ≤ P.sliceScaledNormalization Q.sliceMap := fun x hx => sliceBaseRing_le_sliceScaledNormalization' Q.sliceMap (sliceAffineRing_le_sliceBaseRing P Q.sliceMap hP hj hx)
  obtain ⟨fb, gb, hfbO, ⟨k₀, hk₀, hfbk⟩, hgbA, hgb0, hgbU, hfg⟩ :=
    exists_integral_numerator_monomial_denominator Q hQ' hOshIC hAO p kb al' hkb' hy'
  obtain ⟨g, hg, hjg⟩ := exists_lift_of_mem_sliceBaseRing Q (sliceAffineRing_le_sliceBaseRing P Q.sliceMap hP hj hgbA)
  obtain ⟨f, hfO, hfH, hjf⟩ := exists_homogeneous_lift hP Q.sliceMap hj (Sum.elim 0 al') hfbO hk₀ hfbk
  exact ⟨al', f, g, hap, ⟨kb, hkb', hy'⟩, fb, gb, hfbO, ⟨k₀, hk₀, hfbk⟩, hgbA, hgb0, hgbU, hfg, hfO, hfH, hjf, hg,
    hjg⟩

end

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsSliceLifts : ExistsSliceLifts k Ω := by
  classical
  intro n ρ E _ _ D P Q hQ
  have hQ' := hQ
  obtain ⟨hP, -, hj, -, -, -, -, -, -, -, -, hRat, -⟩ := hQ'
  have hx : ∀ j, ∃ f g : E, Q.IsDegreeZeroLift (Q.sliceChart.x j) f g := fun j =>
    exists_degreeZeroLift Q hQ (hRat.2.1.1 j).1 (hRat.2.2.2.1.1 j)
  have ht : ∀ j, ∃ f g : E, Q.IsDegreeZeroLift (Q.sliceChart.transcendenceBasis j) f g := fun j =>
    exists_degreeZeroLift Q hQ ((sliceChartParamsMemSliceField (k := k) (Ω := Ω)) n ρ E D P Q hQ j) (hRat.2.2.2.1.2.1 j)
  have hy : ∀ p, ∃ (al : Fin D.numBoundary → ℤ) (f g : E),
      (Q.sliceChart.center p ≠ 0 → Q.IsDegreeZeroLift (Q.sliceChart.y p) f g) ∧ (Q.sliceChart.center p = 0 → Q.IsHomogeneousCoordinateLift p al f g) := by
    intro p
    by_cases hap : Q.sliceChart.center p = 0
    · obtain ⟨al, f, g, h⟩ := exists_homogeneousCoordinateLift Q hQ p hap
      exact ⟨al, f, g, fun h' => absurd hap h', fun _ => h⟩
    · rcases (hRat.2.2.1 p).2.2 with h0 | hB'
      · exact absurd h0 hap
      · obtain ⟨f, g, h⟩ := exists_degreeZeroLift Q hQ hB'.1 (hRat.2.2.2.1.2.2.2 p)
        exact ⟨0, f, g, fun _ => h, fun h' => absurd h' hap⟩
  have he : ∀ p (l : Fin (Q.sliceChart.numCenterParams p)), ∃ f g : E, Q.sliceChart.center p ≠ 0 → Q.IsDegreeZeroLift (Q.sliceChart.centerParam p l) f g := by
    intro p l
    by_cases hap : Q.sliceChart.center p = 0
    · exact ⟨0, 0, fun h => absurd hap h⟩
    · rcases (hRat.2.2.1 p).2.2 with h0 | hB'
      · exact absurd h0 hap
      · obtain ⟨f, g, h⟩ := exists_degreeZeroLift Q hQ (hB'.2.1 l) (hRat.2.2.2.1.2.2.1 p hap l)
        exact ⟨f, g, fun _ => h⟩
  choose xf xg hxfg using hx
  choose tf tg htfg using ht
  choose al yf yg hyfg using hy
  choose fl gl hfl using he
  exact ⟨xf, xg, tf, tg, al, yf, yg, fl, gl, hxfg, htfg, fun p hp => ⟨(hyfg p).1 hp, fun l => hfl p l hp⟩,
    fun p hp => (hyfg p).2 hp⟩

end Foliation.AllRanks.Local.Slicing
