import Desingularization.FunctorialResolution.ChainConstruction.NormalizedChartSets
import Desingularization.FunctorialResolution.NormalizedChartGluing.CompatibleSpans
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient

noncomputable section

structure ReesChartData {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (𝔠 IS : Ideal A) where
  leftElement : A
  rightElement : A
  left_mem_degree_one_zero : algebraMap A K leftElement ∈ Q.piece (0 + 1, 0)
  right_mem_degree_zero_one : algebraMap A K rightElement ∈ Q.piece (0, 0 + 1)
  left_mem_ideal : leftElement ∈ 𝔠
  right_mem_mul : rightElement ∈ 𝔠 * IS
  mul_mem_nonZeroDivisors : leftElement * rightElement ∈ nonZeroDivisors A
  chartMap : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (leftElement * rightElement) →+* Q.Chart left_mem_degree_one_zero right_mem_degree_zero_one
  chartMap_compatible : IsInvariantChartEmbedding Q 𝔠 IS leftElement rightElement left_mem_degree_one_zero right_mem_degree_zero_one chartMap

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma integralOver_of_mem {I : Ideal A} {a : A} (ha : a ∈ I) : IsIntegralOverIdeal (K := K) I (algebraMap A K a) := by
  classical
  refine ⟨0, fun i => if i = 1 then -a else 0, fun i => ?_, ?_⟩
  · show (if i = 1 then -a else 0) ∈ I ^ i
    split_ifs with h
    · subst h; rw [pow_one]; exact I.neg_mem ha
    · exact zero_mem _
  · simp

lemma algebraMap_mem_degree_one_zero {𝔠 IS : Ideal A} {Q : BigradedData A K} (hR : IsReesData Q 𝔠 IS) {a : A} (ha : a ∈ 𝔠) :
    algebraMap A K a ∈ Q.piece (0 + 1, 0) := by
  rw [← SetLike.mem_coe, hR.2]
  show IsIntegralOverIdeal _ _
  convert integralOver_of_mem (K := K) ha using 2
  simp

lemma algebraMap_mem_degree_zero_one {𝔠 IS : Ideal A} {Q : BigradedData A K} (hR : IsReesData Q 𝔠 IS) {a : A} (ha : a ∈ 𝔠 * IS) :
    algebraMap A K a ∈ Q.piece (0, 0 + 1) := by
  rw [← SetLike.mem_coe, hR.2]
  show IsIntegralOverIdeal _ _
  convert integralOver_of_mem (K := K) ha using 2 <;> simp

lemma adjoin_union_mul_inverse_fg {mc : ℕ} (cc : Fin mc → A) (b : A) :
    (Algebra.adjoin A (Set.range (algebraMap A K) ∪
      (fun n => n * Ring.inverse (algebraMap A K b)) '' Set.range (algebraMap A K ∘ cc))).FG := by
  classical
  have hS : ((fun n => n * Ring.inverse (algebraMap A K b)) '' Set.range (algebraMap A K ∘ cc)).Finite :=
    (Set.finite_range _).image _
  refine ⟨hS.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  apply le_antisymm (Algebra.adjoin_mono Set.subset_union_right)
  rw [Algebra.adjoin_le_iff]
  refine Set.union_subset ?_ Algebra.subset_adjoin
  rintro _ ⟨a, rfl⟩
  exact Subalgebra.algebraMap_mem _ a

end

theorem exists_normalized_chart_generators_of_parts (hC : NormalizedChartSetsCompatible.{u}) (hP : NormalizedChartSetContainsPower.{u}) (hS : NormalizedChartSetInSpan.{u}) (hE : NormalizedChartSetsAgree.{u})
    (hI : IntegralClosureFiniteType.{u}) : ExistsBlowupCenterGenerators.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc
    hspan hnzd
  classical
  have := hred
  have : Algebra.FiniteType k A := hft
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let bC : ReesChartData Q 𝔠 IS → A := fun α => α.leftElement * α.rightElement
  let N : ReesChartData Q 𝔠 IS → Set K := fun α => normalizedChartImage k Q 𝔠 IS s e α.left_mem_degree_one_zero α.right_mem_degree_zero_one α.mul_mem_nonZeroDivisors α.chartMap
  have hbs : ∀ α, bC α ∈ Ideal.span (Set.range cc) := fun α => by
    rw [hspan]; exact Ideal.mul_mem_mul α.left_mem_ideal α.right_mem_mul
  have hbn : ∀ α, bC α ∈ nonZeroDivisors A := fun α => α.mul_mem_nonZeroDivisors
  have hcompat : ∀ α β, Submodule.span (Algebra.adjoin A ((NormalizedChartGluing.chartAlgebra (K := K) cc (bC α) : Set K) ∪
      (NormalizedChartGluing.chartAlgebra (K := K) cc (bC β) : Set K))) (N α) = Submodule.span (Algebra.adjoin A ((NormalizedChartGluing.chartAlgebra (K := K) cc (bC α) : Set K) ∪
      (NormalizedChartGluing.chartAlgebra (K := K) cc (bC β) : Set K))) (N β) := fun α β =>
    hC k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc hspan hnzd α.leftElement α.rightElement α.left_mem_degree_one_zero α.right_mem_degree_zero_one
      α.left_mem_ideal α.right_mem_mul α.mul_mem_nonZeroDivisors α.chartMap α.chartMap_compatible β.leftElement β.rightElement β.left_mem_degree_one_zero β.right_mem_degree_zero_one β.left_mem_ideal β.right_mem_mul β.mul_mem_nonZeroDivisors β.chartMap β.chartMap_compatible
  have hsub : ∀ α, N α ⊆ Submodule.span (NormalizedChartGluing.chartAlgebra (K := K) cc (bC α)) (algebraMap A K '' (IS : Set A)) := fun α =>
    hS k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc hspan hnzd α.leftElement α.rightElement α.left_mem_degree_one_zero α.right_mem_degree_zero_one
      α.left_mem_ideal α.right_mem_mul α.mul_mem_nonZeroDivisors α.chartMap α.chartMap_compatible
  have hpow : ∀ α, ∃ h : ℕ, ∀ x ∈ IS ^ h, algebraMap A K x ∈ N α := fun α =>
    hP k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc hspan hnzd α.leftElement α.rightElement α.left_mem_degree_one_zero α.right_mem_degree_zero_one
      α.left_mem_ideal α.right_mem_mul α.mul_mem_nonZeroDivisors α.chartMap α.chartMap_compatible
  have hnoeth : ∀ i, IsNoetherianRing (NormalizedChartGluing.chartAlgebra (K := K) cc (cc i)) := fun i =>
    isNoetherianRing_of_fg (hI k A K hft hred _ (adjoin_union_mul_inverse_fg cc (cc i)))
  have hmem : ∀ i, cc i ∈ 𝔠 * (𝔠 * IS) := fun i => by rw [← hspan]; exact Ideal.subset_span ⟨i, rfl⟩
  have hIS : ∀ i : Fin mc, ∃ x ∈ IS, x ∈ nonZeroDivisors A := fun i => by
    obtain ⟨y, hy, hyn⟩ := NormalizedChartGluing.exists_mem_nonZeroDivisors_of_mul_mem 𝔠 (𝔠 * IS) (hmem i) (hnzd i)
    exact NormalizedChartGluing.exists_mem_nonZeroDivisors_of_mul_mem 𝔠 IS hy hyn
  have hcov : ∃ (r : ℕ) (Fc : Fin r → ReesChartData Q 𝔠 IS), ∀ i, cc i ∈ Ideal.span (Set.range (bC ∘ Fc)) := by
    rcases Nat.eq_zero_or_pos mc with h0 | hpos
    · subst h0
      exact ⟨0, Fin.elim0, fun i => i.elim0⟩
    obtain ⟨x1, hx1, hx1n⟩ := NormalizedChartGluing.exists_mem_nonZeroDivisors_of_mul_mem (𝔠 * IS) 𝔠 (t := cc ⟨0, hpos⟩)
      (by rw [mul_comm]; exact hmem ⟨0, hpos⟩) (hnzd ⟨0, hpos⟩)
    obtain ⟨x2, hx2, hx2n⟩ := NormalizedChartGluing.exists_mem_nonZeroDivisors_of_mul_mem 𝔠 (𝔠 * IS) (hmem ⟨0, hpos⟩) (hnzd ⟨0, hpos⟩)
    obtain ⟨n1, g1, hg1, hg1n⟩ := Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_nonZeroDivisor_generators 𝔠 hx1 hx1n
    obtain ⟨n2, g2, hg2, hg2n⟩ := Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_nonZeroDivisor_generators (𝔠 * IS) hx2 hx2n
    have hg1m : ∀ j, g1 j ∈ 𝔠 := fun j => by rw [← hg1]; exact Ideal.subset_span ⟨j, rfl⟩
    have hg2m : ∀ j, g2 j ∈ 𝔠 * IS := fun j => by rw [← hg2]; exact Ideal.subset_span ⟨j, rfl⟩
    have hρex : ∀ j j', ∃ ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (g1 j * g2 j') →+*
        Q.Chart (algebraMap_mem_degree_one_zero hR (hg1m j)) (algebraMap_mem_degree_zero_one hR (hg2m j')),
        IsInvariantChartEmbedding Q 𝔠 IS (g1 j) (g2 j') (algebraMap_mem_degree_one_zero hR (hg1m j)) (algebraMap_mem_degree_zero_one hR (hg2m j')) ρ := fun j j' =>
      Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart_embeds_reesChart A K 𝔠 IS Q hR (g1 j) (g2 j') _ _ (hg1m j) (hg2m j')
    choose ρs hρs using hρex
    let Fc : Fin (n1 * n2) → ReesChartData Q 𝔠 IS := fun β =>
      ⟨g1 (finProdFinEquiv.symm β).1, g2 (finProdFinEquiv.symm β).2, _, _, hg1m _, hg2m _,
        mul_mem (hg1n _) (hg2n _), ρs _ _, hρs _ _⟩
    refine ⟨n1 * n2, Fc, fun i => ?_⟩
    have h1 : cc i ∈ Ideal.span (Set.range g1) * Ideal.span (Set.range g2) := by rw [hg1, hg2]; exact hmem i
    rw [Ideal.span_mul_span'] at h1
    refine Ideal.span_mono ?_ h1
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
    refine ⟨finProdFinEquiv (j, j'), ?_⟩
    simp [Fc, bC]
  obtain ⟨r, Fc, hF⟩ := hcov
  obtain ⟨mn, nnG, h1, h2, h3, h4, h5⟩ := NormalizedChartGluing.glue_of_compatible_spans cc bC N IS hbs hbn hcompat hsub hpow hnzd Fc hF hnoeth hIS
  have htie : SecondGeneratorsMatchCharts k Q 𝔠 IS s e cc nnG := fun i c c' hc hc' hcm hc'm hnz ρ hX =>
    h5 i ⟨c, c', hc, hc', hcm, hc'm, hnz, ρ, hX⟩
  refine ⟨mn, nnG, ⟨h1, h2, h3, h4⟩, htie, ?_⟩
  intro i c c' hc hc' hcm hc'm hnz
  rw [hR.1] at hc'm
  obtain ⟨ρ, hρX⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart_embeds_reesChart A K 𝔠 IS Q hR c c' hc hc' hcm hc'm
  obtain ⟨hN, hX⟩ := hE k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc hspan hnzd
    c c' hc hc' hcm hc'm hnz ρ hρX
  rw [hN, hX]
  exact htie i c c' hc hc' hcm hc'm hnz ρ hρX

end

end Desingularization.FunctorialResolution.ChainConstruction
