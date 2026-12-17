import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.RootChain
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.RadicalCuts
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.SquareClosedness
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
namespace Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.UniformizerDivisibility
universe u

section

open AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ} {A : Type u} [CommRing A] [Algebra A K]

private theorem mem_radical_span_of_pow_eq_mul {Rc : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Rc)
    {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ Rc) (hd : ∃ (N : ℕ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), h ∈ Rc ∧ x ^ N = single n c * h) :
    (⟨x, hx⟩ : Rc) ∈ (Ideal.span {(⟨_, hg⟩ : Rc)}).radical := by
  obtain ⟨N, h, hh, he⟩ := hd
  refine ⟨N, Ideal.mem_span_singleton'.mpr ⟨⟨h, hh⟩, Subtype.ext ?_⟩⟩
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  rw [he]
  exact mul_comm _ _

private theorem dvdPow_of_span_eq_radical {Rc : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Sj : Ideal A} {cπ : K} {nπ : Fin r → ℤ}
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Rc)
    (hspan : Ideal.span {(⟨_, hπ⟩ : Rc)} =
      (Ideal.span {x : Rc | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (algebraMap A K a)}).radical)
    {c : K} {n : Fin r → ℤ} (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Rc)
    (hdiv : ∀ a ∈ Sj, ∃ (N : ℕ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), h ∈ Rc ∧
      (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = single n c * h) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower Rc c n cπ nπ := by
  have hle : Ideal.span {x : Rc | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (algebraMap A K a)} ≤
      (Ideal.span {(⟨_, hg⟩ : Rc)}).radical := by
    rw [Ideal.span_le]
    rintro x ⟨a, ha, hx⟩
    exact mem_radical_span_of_pow_eq_mul hg x.2 (by rw [hx]; exact hdiv a ha)
  have hmem : (⟨_, hπ⟩ : Rc) ∈ (Ideal.span {(⟨_, hg⟩ : Rc)}).radical := by
    have h1 : (⟨_, hπ⟩ : Rc) ∈ Ideal.span {(⟨_, hπ⟩ : Rc)} := Ideal.mem_span_singleton_self _
    rw [hspan] at h1
    have h2 := Ideal.radical_mono hle h1
    rwa [Ideal.radical_idem] at h2
  obtain ⟨N, hN⟩ := hmem
  obtain ⟨h, he⟩ := Ideal.mem_span_singleton'.mp hN
  refine ⟨N, h, h.2, ?_⟩
  have e := congrArg Subtype.val he
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at e
  rw [← e]
  exact mul_comm _ _

private theorem dvdPow_of_mem_radical_of_le {Y Rc : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hYR : Y ≤ Rc) {Sj : Ideal A}
    (hSY : ∀ a ∈ Sj, (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y) {c : K} {n : Fin r → ℤ}
    (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Rc)
    (hdiv : ∀ a (ha : a ∈ Sj), (⟨_, hYR (hSY a ha)⟩ : Rc) ∈ (Ideal.span {(⟨_, hg⟩ : Rc)}).radical)
    {c' : K} {n' : Fin r → ℤ} (hrad : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical Y Sj c' n') : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower Rc c n c' n' := by
  obtain ⟨N, hN⟩ := hrad.2
  have key : ∀ J : Ideal Rc, (∀ a (ha : a ∈ Sj), (⟨_, hYR (hSY a ha)⟩ : Rc) ∈ J) →
      ∀ y ∈ Submodule.span Y ((fun s => (single 0 (algebraMap A K s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (Sj : Set A)),
      ∃ h : y ∈ Rc, (⟨y, h⟩ : Rc) ∈ J := by
    intro J hdiv y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨hYR (hSY s hs), hdiv s hs⟩
    | zero => exact ⟨Rc.zero_mem, Ideal.zero_mem _⟩
    | add x w _ _ hx hw =>
      obtain ⟨h1, h2⟩ := hx
      obtain ⟨h3, h4⟩ := hw
      exact ⟨Rc.add_mem h1 h3, Ideal.add_mem _ h2 h4⟩
    | smul c x _ hx =>
      obtain ⟨h1, h2⟩ := hx
      have hm : (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ∈ Rc := Rc.mul_mem (hYR c.2) h1
      refine ⟨by rw [Subalgebra.smul_def]; exact hm, ?_⟩
      have := Ideal.mul_mem_left _ (⟨c, hYR c.2⟩ : Rc) h2
      convert this using 1
  obtain ⟨h1, h2⟩ := key _ hdiv _ hN
  obtain ⟨M, hM⟩ := h2
  obtain ⟨h, he⟩ := Ideal.mem_span_singleton'.mp hM
  refine ⟨N * M, h, h.2, ?_⟩
  have e := congrArg Subtype.val he
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at e
  rw [pow_mul, ← e]
  exact mul_comm _ _

private theorem hasUniformizerDivisibility_of_constructed {Cn : Subalgebra A K} (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k r) {Sj : Ideal A} (hl : ∀ D, d.boundaryEquation D ≠ 0)
    (hFr : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra d.baseAlgebra) (hgn : (single d.firstDegree d.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.firstGenerators) (hGnY : d.firstGenerators ⊆ d.laurentChart)
    (hgJ : (single d.secondDegree d.secondCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.secondGenerators) (hGJ : d.secondGenerators ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree)
    (hdn : ∀ a ∈ Sj, ∃ (N : ℕ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), h ∈ d.blowupChart ∧
      (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = single d.firstDegree d.firstCoeff * h)
    (hdJ : ∀ a ∈ Sj, ∃ (N : ℕ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), h ∈ d.blowupChart ∧
      (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = single d.secondDegree d.secondCoeff * h)
    (hc' : d.baseUniformizerCoeff ≠ 0)
    (hπ : ∃ hπ : (single d.uniformizerDegree d.uniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.chart, Ideal.span {(⟨_, hπ⟩ : d.chart)} =
      (Ideal.span {x : d.chart | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (algebraMap A K a)}).radical)
    (hπ'Y : (single d.baseUniformizerDegree d.baseUniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.laurentChart) (hrad : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical d.laurentChart Sj d.baseUniformizerCoeff d.baseUniformizerDegree) (hGO : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter d.baseAlgebra d.boundaryEquation Sj)
    (hCn : IsIntegrallyClosed Cn ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra Cn) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.HasUniformizerDivisibility Cn d := by
  obtain ⟨hπc, hspan⟩ := hπ
  have hYW : d.laurentChart ≤ d.blowupChart := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_le_iteratedNormalizedBlowupChart _ _ _ _ _ _ _ _
  have hWc : d.blowupChart ≤ d.chart := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hYc : d.laurentChart ≤ d.chart := hYW.trans hWc
  have hnW : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree ≤ d.blowupChart := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup _ _ _ _
  have hsq := _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.squareClosedOff_of_regularOffCenter hl hFr hGO hc' hπ'Y hrad
  obtain ⟨hIC, hS, hlO, -⟩ := hGO
  have hICin : IsIntegrallyClosedIn d.baseAlgebra K :=
    isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, hIC x hx⟩, rfl⟩⟩
  have hz0 := (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_properties k K r d.baseAlgebra d.boundaryEquation hl hlO).2.2 hICin
  have hSY : ∀ a ∈ Sj, (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.laurentChart := fun a ha => (hz0 _).mpr (hS a ha)
  have hgnW : (single d.firstDegree d.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.blowupChart := hYW (hGnY hgn)
  have hgJW : (single d.secondDegree d.secondCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.blowupChart := hnW (hGJ hgJ)
  refine ⟨hsq, dvdPow_of_mem_radical_of_le hYW hSY hgnW (fun a ha => mem_radical_span_of_pow_eq_mul hgnW _ (hdn a ha)) hrad,
    dvdPow_of_mem_radical_of_le hYW hSY hgJW (fun a ha => mem_radical_span_of_pow_eq_mul hgJW _ (hdJ a ha)) hrad,
    dvdPow_of_mem_radical_of_le hYc hSY hπc (fun a ha => Ideal.le_radical (by
      rw [hspan]; exact Ideal.le_radical (Ideal.subset_span ⟨a, ha, rfl⟩))) hrad,
    dvdPow_of_span_eq_radical hπc hspan (hYc hπ'Y) ?_, hCn.1, hCn.2⟩
  intro a ha
  obtain ⟨N, x, hx, he⟩ := hrad.1 a ha
  exact ⟨N, x, hYc hx, he⟩

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

private theorem chainChart_isIntegrallyClosed (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ) (i : ℕ) :
    IsIntegrallyClosed (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 5 i) ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 5 i) :=
  ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.normalizedBlowup_isIntegrallyClosed _ _ _, fun z hz => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_integrallyClosed (A := A) _ _ _ z hz⟩

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.uniformizer_divisibility_of_construction : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.UniformizerDivisibilityOfConstruction.{u} := by
  intro k _ _ p _ _ s j R W w G
  intro C La Ls Lb Le N e _ mc gens par dat hB i hi
  letI := G.isDomain
  have hc := hB.2.2.2.2.2.1 i hi
  exact hasUniformizerDivisibility_of_constructed (dat i) hc.2.2.1 hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (chainChart_isIntegrallyClosed gens par i)

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.uniformizer_divisibility_of_construction : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.UniformizerDivisibilityOfConstruction.{u} := _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.uniformizer_divisibility_of_construction

end

end Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.UniformizerDivisibility
