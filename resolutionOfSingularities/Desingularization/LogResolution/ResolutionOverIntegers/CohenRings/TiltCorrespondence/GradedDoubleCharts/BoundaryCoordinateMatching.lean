import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MatchingHomogeneousOutside
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorsorProductFormOfMatching
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.BoundaryDivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NoetherianAffineReplacement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.boundaryCoordinatesMatchLocally_of_matchAtPoint {p : ℕ} [Fact p.Prime] (Λ : Type u) [CommRing Λ] (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryCoordinatesMatchAtPoint (p := p) Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryCoordinatesMatchLocally (p := p) Λ := by
  intro K₁ _ _ _ jj r N F₁ A₁ E α B x hA₁ hX₁ hsnc hDD zc₁ R₁ hzc hR₁
  classical
  have hzX : spec zc₁.A ⊆ spec A₁ := fun R hR => by have h := zc₁.sub hR; rwa [hX₁] at h
  obtain ⟨c, hc⟩ := hDD.2.2.2.2 R₁ (hzX hR₁)
  obtain ⟨I, J, μ, hJ, hunJ, hαm, hu, hnI⟩ := hT K₁ jj r N F₁ A₁ E α B x hA₁ hX₁ hDD zc₁ R₁ c hR₁ hc
  have hloc := hDD.2.2.2.1 c
  have hinvA : F₁.G.IsHomogeneous A₁ := TorsorDivisors.isHomogeneous_of_cover F₁.G A₁ fun R hR => by
    obtain ⟨A, h1, h2, h3, h4⟩ := F₁.inv R (by rw [hX₁]; exact hR)
    exact ⟨A, h1, h2, h3, by rw [← hX₁]; exact h4⟩
  obtain ⟨P, hP, hR₁eq⟩ := hzX hR₁
  have hRP : ∀ y, y ∈ R₁ → y ∈ localizationAt A₁ P := fun y hy => hR₁eq ▸ hy
  have hzh : ∀ l ∈ zc₁.C.xs, ∃ d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l ∈ F₁.G.pc d := fun l hl => hzc.2.elim fun 𝒢 h => ⟨_, h.1 l hl⟩
  have hxh : ∀ i, ∃ d, x c i ∈ F₁.G.pc d := fun i => (hloc.2.2.2.1 i).2.2
  have hx0 : ∀ i, x c i ≠ 0 := fun i => (hloc.2.2.2.1 i).2.1
  have hratio : ∀ i (hi : i ∈ I), IsUnitIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ ⟨i, hi⟩).1 / x c i) := fun i hi => by
    obtain ⟨u, huU, he⟩ := hu i hi
    rw [he, mul_div_cancel_right₀ _ (hx0 i)]; exact huU
  have hrh : ∀ i (hi : i ∈ I), ∃ d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ ⟨i, hi⟩).1 / x c i ∈ F₁.G.pc d := fun i hi => by
    rw [div_eq_mul_inv]; exact GradingProperties.isHomogeneous_mul (hzh _ (hJ (μ ⟨i, hi⟩).2)) (GradingProperties.isHomogeneous_inv (hxh i))
  have hA₁z : A₁ ≤ zc₁.A := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset hzX
  have hA₁B : A₁ ≤ B c := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset hloc.2.2.1
  obtain ⟨s1, g1, l1⟩ := HomogeneousOutside.exists_isHomogeneousOutside_le_adjoinInverse hP hinvA zc₁.chart hzc.1
    (fun y hy => hRP y (le_of_mem_spec hR₁ hy))
  obtain ⟨s2, g2, l2⟩ := HomogeneousOutside.exists_isHomogeneousOutside_le_adjoinInverse hP hinvA hloc.1 hloc.2.1
    (fun y hy => hRP y (le_of_mem_spec hc hy))
  obtain ⟨s3, g3, l3⟩ := exists_isHomogeneousOutside_forall_mem_adjoinInverse hP hinvA (fun i : {i // i ∈ I} => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ i).1 / x c i.1)
    fun i => ⟨hrh i.1 i.2, hRP _ (hratio i.1 i.2).1⟩
  obtain ⟨s4, g4, l4⟩ := exists_isHomogeneousOutside_forall_mem_adjoinInverse hP hinvA (fun i : {i // i ∈ I} => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ i).1 / x c i.1)⁻¹)
    fun i => ⟨GradingProperties.isHomogeneous_inv (hrh i.1 i.2), hRP _ (hratio i.1 i.2).2.2⟩
  obtain ⟨s5, g5, l5⟩ := exists_isHomogeneousOutside_forall_mem_adjoinInverse hP hinvA (fun i : {i // i ∉ I} => (x c i.1)⁻¹)
    fun i => ⟨GradingProperties.isHomogeneous_inv (hxh i.1), hRP _ (hnI i.1 i.2).2.2⟩
  obtain ⟨s6, g6, l6⟩ := exists_isHomogeneousOutside_forall_mem_adjoinInverse hP hinvA (fun l : {l // l ∈ zc₁.C.xs ∧ l ∉ J} => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l.1)⁻¹)
    fun l => ⟨GradingProperties.isHomogeneous_inv (hzh l.1 l.2.1), hRP _ (hunJ l.1 l.2.1 l.2.2).2.2⟩
  obtain ⟨g12, a1, b1⟩ := isHomogeneousOutside_mul hP g1 g2
  obtain ⟨g13, a2, b2⟩ := isHomogeneousOutside_mul hP g12 g3
  obtain ⟨g14, a3, b3⟩ := isHomogeneousOutside_mul hP g13 g4
  obtain ⟨g15, a4, b4⟩ := isHomogeneousOutside_mul hP g14 g5
  obtain ⟨ga, a5, b5⟩ := isHomogeneousOutside_mul hP g15 g6
  set a := s1 * s2 * s3 * s4 * s5 * s6 with ha
  set L := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a with hL
  have L1 : zc₁.A ≤ L := l1.trans (a1.trans (a2.trans (a3.trans (a4.trans a5))))
  have L2 : B c ≤ L := l2.trans (b1.trans (a2.trans (a3.trans (a4.trans a5))))
  have L3 : ∀ i : {i // i ∈ I}, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ i).1 / x c i.1 ∈ L := fun i => (b2.trans (a3.trans (a4.trans a5))) (l3 i)
  have L4 : ∀ i : {i // i ∈ I}, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ i).1 / x c i.1)⁻¹ ∈ L := fun i => (b3.trans (a4.trans a5)) (l4 i)
  have L5 : ∀ i : {i // i ∉ I}, (x c i.1)⁻¹ ∈ L := fun i => (b4.trans a5) (l5 i)
  have L6 : ∀ l : {l // l ∈ zc₁.C.xs ∧ l ∉ J}, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l.1)⁻¹ ∈ L := fun l => b5 (l6 l)
  obtain ⟨haA, haP, la, hla⟩ := ga
  have ha0 : a ≠ 0 := HomogeneousOutside.coe_ne_zero_of_not_mem haP
  have hLeLocalizationAt : L ≤ localizationAt A₁ P := Algebra.adjoin_le (Set.union_subset (HomogeneousOutside.le_localizationAt A₁ P)
    (Set.singleton_subset_iff.2 (HomogeneousOutside.inv_mem_localizationAt haP)))
  have hspecL : spec L ⊆ spec A₁ := fun R hR => (ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away haA ha0 hR).1
  have hSpecSubset : spec L ⊆ spec (B c) := spec_adjoinInverse_subset_spec haA ha0 hA₁B L2
  refine ⟨a, la, I, J, μ, haA, hla, ha0, ?_, spec_adjoinInverse_subset_spec haA ha0 hA₁z L1, hJ,
    fun l hl hlJ => ⟨(hunJ l hl hlJ).2.1, L6 ⟨l, hl, hlJ⟩⟩, hαm, ?_⟩
  · rw [hR₁eq]; exact HomogeneousOutside.localizationAt_mem_spec_of_le hP (le_adjoinInverse _ _) hLeLocalizationAt
  have hxL : ∀ i, x c i ∈ L := fun i => L2 (hloc.2.2.2.1 i).1
  have hEq : ∀ i (hi : i ∈ I), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ i = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ ⟨i, hi⟩).1 / x c i) * x c i := fun i hi => by
    rw [div_mul_cancel₀ _ (hx0 i)]; simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation, hi]
  have hEn : ∀ i ∉ I, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ i = 1 := fun i hi => by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation, hi]
  refine ⟨(ToricExtension.AwayLocalization.isNormalAffineChart_away hA₁ haA ha0).1, GradingProperties.isHomogeneous_away F₁.G hinvA ⟨la, hla⟩, hspecL, fun i => ?_, ?_, ?_⟩
  · by_cases hi : i ∈ I
    · rw [hEq i hi]
      refine ⟨mul_mem (L3 ⟨i, hi⟩) (hxL i), mul_ne_zero (hratio i hi).2.1 (hx0 i), ?_⟩
      exact GradingProperties.isHomogeneous_mul (hrh i hi) (hxh i)
    · rw [hEn i hi]; exact ⟨one_mem _, one_ne_zero, 0, F₁.G.one⟩
  · intro R hR
    have hRB := hSpecSubset hR
    have hLR : L ≤ R := le_of_mem_spec hR
    rw [hloc.2.2.2.2.1 R hRB]
    let v : Fin r → K₁ := fun i => if hi : i ∈ I then (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ ⟨i, hi⟩).1 / x c i)⁻¹ else x c i
    have hv : ∀ i, x c i = v i * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ i := fun i => by
      by_cases hi : i ∈ I
      · simp only [v, dif_pos hi]; rw [hEq i hi, ← mul_assoc, inv_mul_cancel₀ (hratio i hi).2.1, one_mul]
      · simp only [v, dif_neg hi]; rw [hEn i hi, mul_one]
    have hvU : ∀ i, IsUnitIn R (v i) := fun i => by
      by_cases hi : i ∈ I
      · simp only [v, dif_pos hi]
        exact ⟨hLR (L4 ⟨i, hi⟩), inv_ne_zero (hratio i hi).2.1, by rw [inv_inv]; exact hLR (L3 ⟨i, hi⟩)⟩
      · simp only [v, dif_neg hi]
        exact ⟨hLR (hxL i), hx0 i, hLR (L5 ⟨i, hi⟩)⟩
    have hprod : ∏ i, x c i ^ α i = (∏ i, v i ^ α i) * ∏ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ i ^ α i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [hv i, mul_pow]
    rw [hprod]
    have hw := isUnitIn_prod (R := R) Finset.univ (fun i => v i ^ α i) fun i _ => isUnitIn_pow (hvU i) _
    exact ExistsTorsorWithMonomialBoundaryNoetherian.spanIn_unit_mul hw.1 hw.2.2 hw.2.1
  · intro R hR i
    have hRB := hSpecSubset hR
    have hLR : L ≤ R := le_of_mem_spec hR
    obtain ⟨hE1, hE2⟩ := hloc.2.2.2.2.2 R hRB i
    by_cases hi : i ∈ I
    · have hrU : IsUnitIn R (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ ⟨i, hi⟩).1 / x c i) :=
        ⟨hLR (L3 ⟨i, hi⟩), (hratio i hi).2.1, hLR (L4 ⟨i, hi⟩)⟩
      rw [hEq i hi]
      refine ⟨fun h => ?_, fun h => ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul hrU (hE2 h)⟩
      rw [ExistsTorsorWithMonomialBoundaryNoetherian.spanIn_unit_mul hrU.1 hrU.2.2 hrU.2.1]; exact hE1 h
    · have hxU : IsUnitIn R (x c i) := ⟨hLR (hxL i), hx0 i, hLR (L5 ⟨i, hi⟩)⟩
      rw [hEn i hi]
      exact ⟨fun h => (spanIn_singleton_ne_nonUnitsIn hxU (hE1 h)).elim, fun _ => ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
