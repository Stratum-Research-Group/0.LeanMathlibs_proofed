import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.OverlapsUnderLocalization
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapTheorems
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairSkeletons
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

variable {k : Type u} [CommRing k] {L : Type u} [CommRing L] [Algebra k L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_pow_of_mem_adjoin_inv (R : Subalgebra k L) {t s : L} (ht : t ∈ R) (hts : t * s = 1) {y : L}
    (hy : y ∈ Algebra.adjoin k ((R : Set L) ∪ {s})) : ∃ a ∈ R, ∃ n : ℕ, y = a * s ^ n := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 0, by rw [pow_zero, mul_one]⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, R.one_mem, 1, by rw [pow_one, one_mul]⟩
  | algebraMap x => exact ⟨algebraMap k L x, R.algebraMap_mem x, 0, by rw [pow_zero, mul_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, n, rfl⟩ := hx
    obtain ⟨b, hb, m, rfl⟩ := hy
    refine ⟨a * t ^ m + b * t ^ n,
      R.add_mem (R.mul_mem ha (R.pow_mem ht m)) (R.mul_mem hb (R.pow_mem ht n)), n + m, ?_⟩
    have h1 : t ^ m * s ^ m = 1 := by rw [← mul_pow, hts, one_pow]
    have h2 : t ^ n * s ^ n = 1 := by rw [← mul_pow, hts, one_pow]
    calc a * s ^ n + b * s ^ m = a * s ^ n * (t ^ m * s ^ m) + b * s ^ m * (t ^ n * s ^ n) := by
          rw [h1, h2, mul_one, mul_one]
      _ = _ := by ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, n, rfl⟩ := hx
    obtain ⟨b, hb, m, rfl⟩ := hy
    exact ⟨a * b, R.mul_mem ha hb, n + m, by ring⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_pow_of_mem_span_localization (R R' : Subalgebra k L) {t s : L} (ht : t ∈ R) (hts : t * s = 1)
    (hR' : ∀ x ∈ R', x ∈ Algebra.adjoin k ((R : Set L) ∪ {s})) (P : L → Prop) (hP : ∀ x, P x → x ∈ R)
    (z : R') (hz : z ∈ Ideal.span {x : R' | P (x : L)}) :
    ∃ w ∈ Ideal.span {x : R | P (x : L)}, ∃ N : ℕ, (z : L) = (w : L) * s ^ N := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact ⟨⟨x, hP _ hx⟩, Ideal.subset_span hx, 0, by rw [pow_zero, mul_one]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, 0, by rw [pow_zero, mul_one]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, n, hn⟩ := hx
    obtain ⟨b, hb, m, hm⟩ := hy
    refine ⟨a * ⟨t, ht⟩ ^ m + b * ⟨t, ht⟩ ^ n,
      Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb), n + m, ?_⟩
    have h1 : t ^ m * s ^ m = 1 := by rw [← mul_pow, hts, one_pow]
    have h2 : t ^ n * s ^ n = 1 := by rw [← mul_pow, hts, one_pow]
    have e : ((x + y : R') : L) = (x : L) + (y : L) := rfl
    have e' : ((a * ⟨t, ht⟩ ^ m + b * ⟨t, ht⟩ ^ n : R) : L) = (a : L) * t ^ m + (b : L) * t ^ n := rfl
    rw [e, e', hn, hm]
    calc (a : L) * s ^ n + (b : L) * s ^ m
        = (a : L) * s ^ n * (t ^ m * s ^ m) + (b : L) * s ^ m * (t ^ n * s ^ n) := by
          rw [h1, h2, mul_one, mul_one]
      _ = _ := by ring
  | smul c x _ hx =>
    obtain ⟨a, ha, n, hn⟩ := hx
    obtain ⟨b, hb, m, hm⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_pow_of_mem_adjoin_inv R ht hts (hR' _ c.2)
    refine ⟨⟨b, hb⟩ * a, Ideal.mul_mem_left _ _ ha, m + n, ?_⟩
    have e : ((c • x : R') : L) = (c : L) * (x : L) := rfl
    have e' : ((⟨b, hb⟩ * a : R) : L) = b * (a : L) := rfl
    rw [e, e', hn, hm]
    ring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_of_radical_span (R R' : Subalgebra k L) {t s : L} (ht : t ∈ R) (hts : t * s = 1)
    (hR' : ∀ x ∈ R', x ∈ Algebra.adjoin k ((R : Set L) ∪ {s})) (P : L → Prop) (hP : ∀ x, P x → x ∈ R)
    (π : L) (hπ : π ∈ R) (hrad : Ideal.span {(⟨π, hπ⟩ : R)} = (Ideal.span {x : R | P (x : L)}).radical)
    (y : L) (hy : y ∈ Algebra.adjoin k ((R : Set L) ∪ {s})) (m : ℕ) (z : R')
    (hz : z ∈ Ideal.span {x : R' | P (x : L)}) (hyz : y ^ m = z) :
    ∃ v ∈ Algebra.adjoin k ((R : Set L) ∪ {s}), y = v * π := by
  obtain ⟨a, ha, n, rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_pow_of_mem_adjoin_inv R ht hts hy
  obtain ⟨w, hw, N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_pow_of_mem_span_localization R R' ht hts hR' P hP z hz
  have hsN : t ^ N * s ^ N = 1 := by rw [← mul_pow, hts, one_pow]
  have hsnm : t ^ (n * m) * s ^ (n * m) = 1 := by rw [← mul_pow, hts, one_pow]
  have e1 : (a * s ^ n) ^ m = a ^ m * s ^ (n * m) := by rw [mul_pow, ← pow_mul]
  have key : a ^ m * t ^ N = (w : L) * t ^ (n * m) := by
    calc a ^ m * t ^ N = a ^ m * t ^ N * (t ^ (n * m) * s ^ (n * m)) := by rw [hsnm, mul_one]
      _ = (a * s ^ n) ^ m * t ^ N * t ^ (n * m) := by rw [e1]; ring
      _ = (w : L) * t ^ (n * m) * (t ^ N * s ^ N) := by rw [hyz, hN]; ring
      _ = _ := by rw [hsN, mul_one]
  have hx : (⟨a * t, R.mul_mem ha ht⟩ : R) ∈ (Ideal.span {x : R | P (x : L)}).radical := by
    refine ⟨m + N, ?_⟩
    have e2 : (⟨a * t, R.mul_mem ha ht⟩ : R) ^ (m + N) = w * (⟨t, ht⟩ ^ (n * m + m) * ⟨a, ha⟩ ^ N) := by
      apply Subtype.ext
      change (a * t) ^ (m + N) = (w : L) * (t ^ (n * m + m) * a ^ N)
      calc (a * t) ^ (m + N) = a ^ m * t ^ N * (a ^ N * t ^ m) := by ring
        _ = _ := by rw [key]; ring
    rw [e2]
    exact Ideal.mul_mem_right _ _ hw
  rw [← hrad] at hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
  have hc' : (c : L) * π = a * t := congrArg Subtype.val hc
  have hcB : (c : L) ∈ Algebra.adjoin k ((R : Set L) ∪ {s}) :=
    Algebra.subset_adjoin (Set.mem_union_left _ c.2)
  have hsB : s ∈ Algebra.adjoin k ((R : Set L) ∪ {s}) :=
    Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton s))
  refine ⟨(c : L) * s ^ (n + 1), Subalgebra.mul_mem _ hcB (Subalgebra.pow_mem _ hsB _), ?_⟩
  calc a * s ^ n = a * s ^ n * (t * s) := by rw [hts, mul_one]
    _ = (a * t) * s ^ (n + 1) := by ring
    _ = _ := by rw [← hc']; ring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_of_radical_span_pair (R R' : Subalgebra k L) {t s : L} (ht : t ∈ R) (hts : t * s = 1)
    (hB : Algebra.adjoin k ((R : Set L) ∪ R') = Algebra.adjoin k ((R : Set L) ∪ {s}))
    (P : L → Prop) (hP : ∀ x, P x → x ∈ R)
    (π : L) (hπ : π ∈ R) (hrad : Ideal.span {(⟨π, hπ⟩ : R)} = (Ideal.span {x : R | P (x : L)}).radical)
    (π' : L) (hπ' : π' ∈ R') (hrad' : Ideal.span {(⟨π', hπ'⟩ : R')} = (Ideal.span {x : R' | P (x : L)}).radical) :
    ∃ v ∈ Algebra.adjoin k ((R : Set L) ∪ R'), π' = v * π := by
  have hR' : ∀ x ∈ R', x ∈ Algebra.adjoin k ((R : Set L) ∪ {s}) := fun x hx =>
    hB ▸ Algebra.subset_adjoin (Or.inr hx)
  have hmem : (⟨π', hπ'⟩ : R') ∈ (Ideal.span {x : R' | P (x : L)}).radical :=
    hrad' ▸ Ideal.mem_span_singleton_self _
  obtain ⟨m, hm⟩ := hmem
  obtain ⟨v, hv, hv'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_of_radical_span R R' ht hts hR' P hP π hπ hrad π' (hR' _ hπ') m _ hm rfl
  exact ⟨v, hB ▸ hv, hv'⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.pairwise_compatible_of_pairConditions {K : Type u} [Field K] {k' : Type u} [Field k'] [Algebra k' K] {r : ℕ} (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k' r)
    (hpp : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairCompatible d d') (hl : ∀ D, d.boundaryEquation D ≠ 0) (hl' : ∀ D, d'.boundaryEquation D ≠ 0)
    (hcn : d.firstCoeff ≠ 0) (hcn' : d'.firstCoeff ≠ 0) (hgn : (single d.firstDegree d.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.firstGenerators)
    (hgn' : (single d'.firstDegree d'.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d'.firstGenerators)
    (hcJ : d.secondCoeff ≠ 0) (hcJ' : d'.secondCoeff ≠ 0) (hgJ : (single d.secondDegree d.secondCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.secondGenerators)
    (hgJ' : (single d'.secondDegree d'.secondCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d'.secondGenerators)
    (P : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r → Prop) (hP : ∀ x, P x → x ∈ d.chart) (hP' : ∀ x, P x → x ∈ d'.chart)
    (hπ : (single d.uniformizerDegree d.uniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.chart)
    (hr : Ideal.span {(⟨_, hπ⟩ : d.chart)} = (Ideal.span {x : d.chart | P (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}).radical)
    (hπ' : (single d'.uniformizerDegree d'.uniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d'.chart)
    (hr' : Ideal.span {(⟨_, hπ'⟩ : d'.chart)} = (Ideal.span {x : d'.chart | P (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}).radical)
    (hh : d.localizingElement ≠ 0) (hh' : d'.localizingElement ≠ 0) (hhW : (single 0 d.localizingElement : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.blowupChart) (hhW' : (single 0 d'.localizingElement : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d'.blowupChart) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairUniformizersAssociated d d' := by
  obtain ⟨⟨c, ci, c', ci', hc, hcci, hc', hcci', hOO, hOO'⟩, hll, hspn, hspJ⟩ := hpp
  have hov := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.iteratedNormalizedBlowupChart_overlap k' K r d.baseAlgebra d'.baseAlgebra d.boundaryEquation d'.boundaryEquation hl hl' c ci c' ci' hc hcci hc' hcci' hOO hOO' hll
    d.firstGenerators d'.firstGenerators d.firstCoeff d'.firstCoeff d.firstDegree d'.firstDegree hcn hcn' hgn hgn' hspn d.secondGenerators d'.secondGenerators d.secondCoeff d'.secondCoeff d.secondDegree d'.secondDegree hcJ hcJ' hgJ hgJ' hspJ
  have hL := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.localized_overlaps_and_even_units k' K r d.blowupChart d'.blowupChart d.localizingElement d'.localizingElement hh hh' hhW hhW' hov.1 hov.2.1 hov.2.2.1 hov.2.2.2
  have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap d.chart d'.chart := hL.1
  have h2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap d'.chart d.chart := hL.2.1
  obtain ⟨t, ht, s, hts, hB, -⟩ := h1
  obtain ⟨t', ht', s', hts', hB', -⟩ := h2
  have hcomm : Algebra.adjoin k' ((d'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ d.chart) =
      Algebra.adjoin k' ((d.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ d'.chart) := by rw [Set.union_comm]
  obtain ⟨v', hv', e'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_of_radical_span_pair d.chart d'.chart (Algebra.mem_inf.mp ht).1 hts hB P hP _ hπ hr _ hπ' hr'
  obtain ⟨v, hv, e⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.exists_mul_of_radical_span_pair d'.chart d.chart (Algebra.mem_inf.mp ht').1 hts' hB' P hP' _ hπ' hr' _ hπ hr
  exact ⟨v, v', hcomm ▸ hv, hv', e, e'⟩

end

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.constructed_charts_pairwise_compatible : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairUniformizersOfConstruction.{u} := by
  intro k _ _ p _ _ s j R W w G
  let _ := G.isDomain
  intro C La Ls Lb Le N e _ mc gens par dat hB i hi i' hi'
  have hCi := hB.2.2.2.2.2.1 i hi
  have hCi' := hB.2.2.2.2.2.1 i' hi'
  have hPP := hB.2.2.2.2.2.2.1 i hi i' hi'
  have hSi := hCi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSi' := hCi'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz := hCi.1
  have hz' := hCi'.1
  obtain ⟨-, -, -, -, -, -, hh, hhW, -⟩ := hCi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, -, -, -, -, hh', hhW', -⟩ := hCi'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.pairwise_compatible_of_pairConditions (dat i) (dat i') hPP hCi.2.2.1 hCi'.2.2.1
    hCi.2.2.2.2.2.2.2.2.2.1 hCi'.2.2.2.2.2.2.2.2.2.1 hCi.2.2.2.2.2.2.2.2.2.2.1 hCi'.2.2.2.2.2.2.2.2.2.2.1
    hCi.2.2.2.2.2.2.2.2.2.2.2.2.1 hCi'.2.2.2.2.2.2.2.2.2.2.2.2.1
    hCi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCi'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun x => ∃ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, x = single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a))
    (fun x hx => hx.elim fun a ha => ?_) (fun x hx => hx.elim fun a ha => ?_)
    hSi.fst hSi.snd hSi'.fst hSi'.snd hh hh' hhW hhW'
  · rw [ha.2]
    have hm : (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (dat i).chart :=
      (Set.ext_iff.mp hz _).mpr ⟨_, Subalgebra.algebraMap_mem _ a, rfl⟩
    exact (Algebra.mem_inf.mp hm).1
  · rw [ha.2]
    have hm : (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (dat i').chart :=
      (Set.ext_iff.mp hz' _).mpr ⟨_, Subalgebra.algebraMap_mem _ a, rfl⟩
    exact (Algebra.mem_inf.mp hm).1

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairSkeletons
