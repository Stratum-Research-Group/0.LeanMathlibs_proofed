import Desingularization.WeakFactorization.ToroidalFans.SimplicialComplexes
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.SncBlowups.MulInvIdealOfCutOutByBoundary
import Desingularization.SemistableReduction.SchemeModels.GradedFrames.InitialFrameOfModel
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasics
import Desingularization.SemistableReduction.LogChartAlgebra.LogBlowupLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChart
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChartAdjoin
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupDomination
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.Properties
import Desingularization.SemistableReduction.SeriesFamilies.CoeffSpanOverFields
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.WeakFactorization.MonomialFans.MonomialElements
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_finite_subset_of_mem_adjoin {R T : Set K} {x : K} (hx : x ∈ Algebra.adjoin k (R ∪ T)) :
    ∃ T1 ⊆ T, T1.Finite ∧ x ∈ Algebra.adjoin k (R ∪ T1) := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨∅, Set.empty_subset _, Set.finite_empty, Algebra.subset_adjoin (Or.inl hx)⟩
    · exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.finite_singleton x,
        Algebra.subset_adjoin (Or.inr rfl)⟩
  | algebraMap r =>
    exact ⟨∅, Set.empty_subset _, Set.finite_empty, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨A, hA, hAf, hxA⟩ := ihx
    obtain ⟨B, hB, hBf, hyB⟩ := ihy
    have hmA : Algebra.adjoin k (R ∪ A) ≤ Algebra.adjoin k (R ∪ (A ∪ B)) :=
      Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_left)
    have hmB : Algebra.adjoin k (R ∪ B) ≤ Algebra.adjoin k (R ∪ (A ∪ B)) :=
      Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_right)
    exact ⟨A ∪ B, Set.union_subset hA hB, hAf.union hBf, add_mem (hmA hxA) (hmB hyB)⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨A, hA, hAf, hxA⟩ := ihx
    obtain ⟨B, hB, hBf, hyB⟩ := ihy
    have hmA : Algebra.adjoin k (R ∪ A) ≤ Algebra.adjoin k (R ∪ (A ∪ B)) :=
      Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_left)
    have hmB : Algebra.adjoin k (R ∪ B) ≤ Algebra.adjoin k (R ∪ (A ∪ B)) :=
      Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_right)
    exact ⟨A ∪ B, Set.union_subset hA hB, hAf.union hBf, mul_mem (hmA hxA) (hmB hyB)⟩

theorem isUnitAt_one (S : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn S 1 := by
  refine ⟨S.one_mem, one_ne_zero, ?_⟩
  rw [inv_one]; exact S.one_mem

theorem isUnitAt_mul {S : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn S a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn S b) : _root_.Desingularization.LogRegularModels.IsUnitIn S (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]; exact mul_mem ha3 hb3

theorem exists_fraction_of_mem_adjoin {B S : Subalgebra k K} {G : Set K}
    (hG : ∀ g ∈ G, ∃ c ∈ B, ∃ d ∈ B, _root_.Desingularization.LogRegularModels.IsUnitIn S d ∧ g = c / d) {y : K} (hy : y ∈ Algebra.adjoin k G) :
    ∃ c ∈ B, ∃ d ∈ B, _root_.Desingularization.LogRegularModels.IsUnitIn S d ∧ y = c / d := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap r =>
    exact ⟨algebraMap k K r, B.algebraMap_mem r, 1, B.one_mem, isUnitAt_one S, (div_one _).symm⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨c, hc, d, hd, hdu, rfl⟩ := ihx
    obtain ⟨c', hc', d', hd', hdu', rfl⟩ := ihy
    refine ⟨c * d' + c' * d, add_mem (mul_mem hc hd') (mul_mem hc' hd), d * d', mul_mem hd hd',
      isUnitAt_mul hdu hdu', ?_⟩
    rw [div_add_div _ _ hdu.2.1 hdu'.2.1]; ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨c, hc, d, hd, hdu, rfl⟩ := ihx
    obtain ⟨c', hc', d', hd', hdu', rfl⟩ := ihy
    exact ⟨c * c', mul_mem hc hc', d * d', mul_mem hd hd', isUnitAt_mul hdu hdu', div_mul_div_comm _ _ _ _⟩

theorem exists_finite_of_mem_spec_adjoin (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R S : Subalgebra k K} (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S) {T : Set K}
    (hST : S ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ T))) :
    ∃ T1 ⊆ T, T1.Finite ∧ S ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ T1)) := by
  classical
  obtain ⟨hSloc, hSle, hSfrac⟩ := (hB.1).mp hST
  obtain ⟨C, hC, hSC⟩ := hS
  obtain ⟨t, ht⟩ := hC.1
  have hCS : C ≤ S := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hSC
  have key : ∀ g ∈ (t : Set K), ∃ T1 ⊆ T, T1.Finite ∧ ∃ a ∈ Algebra.adjoin k ((R : Set K) ∪ T1),
      ∃ b ∈ Algebra.adjoin k ((R : Set K) ∪ T1), _root_.Desingularization.LogRegularModels.IsUnitIn S b ∧ g = a / b := by
    intro g hg
    have hgC : g ∈ C := by rw [← ht]; exact Algebra.subset_adjoin hg
    obtain ⟨a, ha, b, hb, hbu, hgab⟩ := hSfrac g (hCS hgC)
    obtain ⟨TA, hTA, hTAf, haA⟩ := exists_finite_subset_of_mem_adjoin ha
    obtain ⟨TB, hTB, hTBf, hbB⟩ := exists_finite_subset_of_mem_adjoin hb
    have hmA : Algebra.adjoin k ((R : Set K) ∪ TA) ≤ Algebra.adjoin k ((R : Set K) ∪ (TA ∪ TB)) :=
      Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_left)
    have hmB : Algebra.adjoin k ((R : Set K) ∪ TB) ≤ Algebra.adjoin k ((R : Set K) ∪ (TA ∪ TB)) :=
      Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_right)
    exact ⟨TA ∪ TB, Set.union_subset hTA hTB, hTAf.union hTBf, a, hmA haA, b, hmB hbB, hbu, hgab⟩
  choose! T1f hT1fT hT1ff a ha b hb hbu hgab using key
  refine ⟨⋃ g ∈ (t : Set K), T1f g, Set.iUnion₂_subset fun g hg => hT1fT g hg,
    t.finite_toSet.biUnion fun g hg => hT1ff g hg, ?_⟩
  set B := Algebra.adjoin k ((R : Set K) ∪ ⋃ g ∈ (t : Set K), T1f g) with hBdef
  have hmono : ∀ g ∈ (t : Set K), Algebra.adjoin k ((R : Set K) ∪ T1f g) ≤ B := fun g hg =>
    Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.subset_biUnion_of_mem (u := T1f) hg))
  have hgen : ∀ g ∈ (t : Set K), ∃ c ∈ B, ∃ d ∈ B, _root_.Desingularization.LogRegularModels.IsUnitIn S d ∧ g = c / d :=
    fun g hg => ⟨a g, hmono g hg (ha g hg), b g, hmono g hg (hb g hg), hbu g hg, hgab g hg⟩
  have hCfrac : ∀ y ∈ C, ∃ c ∈ B, ∃ d ∈ B, _root_.Desingularization.LogRegularModels.IsUnitIn S d ∧ y = c / d := by
    intro y hy
    rw [← ht] at hy
    exact exists_fraction_of_mem_adjoin hgen hy
  have hBT : B ≤ Algebra.adjoin k ((R : Set K) ∪ T) :=
    Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.iUnion₂_subset fun g hg => hT1fT g hg))
  refine (hB.1).mpr ⟨hSloc, le_trans hBT hSle, fun x hx => ?_⟩
  obtain ⟨-, -, hCfr⟩ := (hB.1).mp hSC
  obtain ⟨p, hp, q, hq, hqu, rfl⟩ := hCfr x hx
  obtain ⟨c1, hc1, d1, hd1, hd1u, rfl⟩ := hCfrac p hp
  obtain ⟨c2, hc2, d2, hd2, hd2u, hq2⟩ := hCfrac q hq
  have hd20 : d2 ≠ 0 := hd2u.2.1
  have hc2e : c2 = q * d2 := by rw [hq2]; field_simp
  have hc2u : _root_.Desingularization.LogRegularModels.IsUnitIn S c2 := by
    rw [hc2e]; exact isUnitAt_mul hqu hd2u
  refine ⟨c1 * d2, mul_mem hc1 hd2, d1 * c2, mul_mem hd1 hc2, isUnitAt_mul hd1u hc2u, ?_⟩
  rw [hq2, div_div_div_eq]

theorem one_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  refine ⟨R.one_mem, one_ne_zero, ?_⟩
  intro f hf
  refine ⟨hπ hf, 1, ?_⟩
  rw [pow_one]
  show f ∈ (Submodule.span R {(1 : K)} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨f, hπ hf⟩, by simp [Subalgebra.smul_def]⟩

theorem mul_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    m * m' ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  obtain ⟨hmR, hm0, hmr⟩ := hm
  obtain ⟨hmR', hm0', hmr'⟩ := hm'
  refine ⟨mul_mem hmR hmR', mul_ne_zero hm0 hm0', ?_⟩
  intro f hf
  obtain ⟨hfR, a, ha⟩ := hmr hf
  obtain ⟨-, b, hb⟩ := hmr' hf
  refine ⟨hfR, a + b, ?_⟩
  change f ^ a ∈ (Submodule.span R {m} : Set K) at ha
  change f ^ b ∈ (Submodule.span R {m'} : Set K) at hb
  show f ^ (a + b) ∈ (Submodule.span R {m * m'} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at ha hb ⊢
  obtain ⟨r, hr⟩ := ha
  obtain ⟨r', hr'⟩ := hb
  refine ⟨r * r', ?_⟩
  rw [pow_add, ← hr, ← hr']
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
  ring

theorem prod_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ _root_.Desingularization.LogRegularModels.monomials π R) : (∏ i ∈ s, f i) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_monomials hπ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_monomials (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exists_blowupChart_of_mem_spec (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K} (hπ : π R ⊆ R) (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S)
    (hRS : R ≤ S) {T : Set K} (hT : T ⊆ {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.monomials π R, ∃ b ∈ _root_.Desingularization.LogRegularModels.monomials π R, f = a / b})
    (hST : S ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ T))) :
    ∃ T0 ⊆ _root_.Desingularization.LogRegularModels.monomials π R, T0.Finite ∧ ∃ s ∈ T0, S ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart R T0 s) := by
  classical
  obtain ⟨T1, hT1T, hT1f, hST1⟩ := exists_finite_of_mem_spec_adjoin hB hS hST
  have hc : ∀ t ∈ T1, ∃ a ∈ _root_.Desingularization.LogRegularModels.monomials π R,
      ∃ b ∈ _root_.Desingularization.LogRegularModels.monomials π R, t = a / b := fun t ht => hT (hT1T ht)
  choose! a ha b hb hab using hc
  set fs := hT1f.toFinset with hfs
  set s : K := ∏ t ∈ fs, b t with hs_def
  have hsm : s ∈ _root_.Desingularization.LogRegularModels.monomials π R :=
    prod_mem_monomials hπ fs b (fun t ht => hb t ((Set.Finite.mem_toFinset _).mp ht))
  have hs0 : s ≠ 0 := hsm.2.1
  have hts : ∀ t ∈ T1, t * s ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
    intro t ht
    have hft : t ∈ fs := (Set.Finite.mem_toFinset _).mpr ht
    have hb0 : b t ≠ 0 := (hb t ht).2.1
    have h1 : t * b t = a t := by
      have e := hab t ht
      rw [eq_div_iff hb0] at e
      exact e
    have h2 : t * s = a t * ∏ u ∈ fs.erase t, b u := by
      rw [hs_def, ← Finset.mul_prod_erase fs b hft, ← mul_assoc, h1]
    rw [h2]
    exact mul_mem_monomials (ha t ht) (prod_mem_monomials hπ (fs.erase t) b
      (fun u hu => hb u ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hu))))
  refine ⟨insert s ((fun t => t * s) '' T1), ?_, (hT1f.image _).insert s, s, Set.mem_insert _ _, ?_⟩
  · refine Set.insert_subset_iff.mpr ⟨hsm, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hts t ht
  · set B' := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / s) '' insert s ((fun t => t * s) '' T1)) with hB'
    have hle1 : Algebra.adjoin k ((R : Set K) ∪ T1) ≤ S :=
      Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hST1
    have hBB' : Algebra.adjoin k ((R : Set K) ∪ T1) ≤ B' := by
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
      intro t ht
      refine Algebra.subset_adjoin (Or.inr ⟨t * s, Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩, ?_⟩)
      exact mul_div_cancel_right₀ t hs0
    have hB'S : B' ≤ S := by
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => hRS hx) ?_)
      rintro _ ⟨f, hf, rfl⟩
      rcases hf with rfl | ⟨t, ht, rfl⟩
      · show s / s ∈ (S : Set K)
        rw [div_self hs0]; exact S.one_mem
      · show t * s / s ∈ (S : Set K)
        rw [mul_div_cancel_right₀ t hs0]
        exact hle1 (Algebra.subset_adjoin (Or.inr ht))
    have h1 : S ∈ _root_.Desingularization.LogRegularModels.spec B' := hB.9 hST1 hBB' hB'S
    obtain ⟨C, hC, hSC⟩ := hS
    have hSn := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec (B := C) hC.2.2 hSC
    have hN : _root_.Desingularization.LogRegularModels.normalization B' ≤ S :=
      Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.normalize_le hB hB'S hSn
    show S ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization B')
    exact hB.9 h1 (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize B') hN

variable [Desingularization.PerfectBaseField k]

theorem good_of_blowupChart {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K} (hRp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (hSp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S) (hRS : R ≤ S)
    (hπR : π R ⊆ R) (hπRS : ∀ f ∈ π R, f ∈ π S) (hπS : π S ⊆ _root_.Desingularization.LogRegularModels.spanIn S (π R))
    {T0 : Set K} (hT0 : T0 ⊆ _root_.Desingularization.LogRegularModels.monomials π R) (hf : T0.Finite) {s : K} (hs : s ∈ T0) (hsp : S ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart R T0 s))
    (hgood : _root_.Desingularization.LogRegularModels.IsLogRegular π R) :
    _root_.Desingularization.LogRegularModels.IsLogRegular π S ∧ ∀ A B : Set K, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsTaylorCoeffIdealAt π R A B → Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsTaylorCoeffIdealAt π S (_root_.Desingularization.LogRegularModels.spanIn S A) (_root_.Desingularization.LogRegularModels.spanIn S B) := by
  classical
  have hSA := Desingularization.SemistableReduction.BallFamilies.coeffSpanProperties k
  have hDE := Desingularization.SemistableReduction.BallFamilies.FamilyAxioms.deformationExtensionProperties k
  have hMD := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k
  have hRP := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k
  have hTU := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsUniqueTaylorMapAtPoint k
  have key : ∀ C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R),
      ∃ C' : _root_.Desingularization.LogRegularModels.LogCoordinates S (π S), ∀ τ τ',
        Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsTaylorMap (k := k) C.e C.y C.W 1 τ →
        Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
        ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
          Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsReparametrization S cc ∧
            ∀ f, τ f = subst cc (τ' f) := by
    intro C
    have hdiv : ∀ t ∈ T0, ∃ a ∈ C.Q, _root_.Desingularization.LogRegularModels.IsUnitIn R
        (t / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) :=
      fun t ht => hMD K π R hRp C t (hT0 ht)
    choose! af haf using hdiv
    obtain ⟨q, n, hq, heq⟩ :=
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.normalizedBlowupChart_eq_normalize_adjoin_laurentMonomial
        C hf hs af (fun t ht => haf t ht)
    rw [heq] at hsp
    exact hRP K π R S hRp hSp hπR hπRS hπS C q n hq hsp
  refine ⟨?_, ?_⟩
  · obtain ⟨C⟩ := hgood
    obtain ⟨C', -⟩ := key C
    exact ⟨C'⟩
  · intro A B hAB
    obtain ⟨c, τ, hτ0, hτl, hBeq⟩ := hAB
    obtain ⟨C', hC'⟩ := key c
    obtain ⟨τ', hτ'0, hτ'l, hτ'S⟩ := (hTU K π S hSp C').1 1
    obtain ⟨cc, hcc, hτcc⟩ := hC' τ τ' ⟨hτ0, hτl⟩ ⟨hτ'0, hτ'l⟩
    refine ⟨C', τ', hτ'0, hτ'l, ?_⟩
    have hcoef : ∀ f ∈ S, ∀ d, MvPowerSeries.coeff d (τ' f) ∈ S := fun f hf d => hτ'S S.one_mem f hf d
    have hB' : B = _root_.Desingularization.LogRegularModels.spanIn R {g | ∃ f ∈ A, ∃ d, g = MvPowerSeries.coeff d (τ f)} := hBeq
    show _root_.Desingularization.LogRegularModels.spanIn S B =
      _root_.Desingularization.LogRegularModels.spanIn S {g | ∃ f ∈ _root_.Desingularization.LogRegularModels.spanIn S A, ∃ d, g = MvPowerSeries.coeff d (τ' f)}
    rw [hB', Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.spanIn_spanIn_of_le hRS]
    have h1 := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.coeffSpan_eq_of_isReparametrization
      hSA hDE (S := S) (fun f => τ f) (fun f => τ' f) cc hcc hτcc A
    change _root_.Desingularization.LogRegularModels.spanIn S {g | ∃ f ∈ A, ∃ d, g = MvPowerSeries.coeff d (τ f)} =
      _root_.Desingularization.LogRegularModels.spanIn S {g | ∃ f ∈ A, ∃ d, g = MvPowerSeries.coeff d (τ' f)} at h1
    rw [h1]
    apply Set.Subset.antisymm
    · show ((Submodule.span S _ : Submodule S K) : Set K) ⊆ ((Submodule.span S _ : Submodule S K) : Set K)
      refine Submodule.span_mono ?_
      rintro _ ⟨f, hf, d, rfl⟩
      exact ⟨f, Submodule.subset_span hf, d, rfl⟩
    · show ((Submodule.span S _ : Submodule S K) : Set K) ⊆ ((Submodule.span S _ : Submodule S K) : Set K)
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro _ ⟨f, hf, d, rfl⟩
      change f ∈ Submodule.span S A at hf
      induction hf using Submodule.span_induction generalizing d with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, d, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem (hx d) (hy d)
      | smul r x _ hx =>
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, MvPowerSeries.coeff_mul]
        refine Submodule.sum_mem _ fun p _ => ?_
        have hr : MvPowerSeries.coeff p.1 (τ' (r : K)) ∈ S := hcoef r r.2 p.1
        have := Submodule.smul_mem _ (⟨_, hr⟩ : S) (hx p.2)
        rwa [Subalgebra.smul_def, smul_eq_mul] at this

end

theorem trivialGrading_invariantIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) : (_root_.Desingularization.SemistableReduction.SchemeModels.trivialGrading : _root_.Desingularization.LogRegularModels.TorusGrading k K 0).IsInvariantIdeal X J := by
  intro A hA _ hAX
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAX
  exact ⟨S, hSA, fun f _ => ⟨0, Submodule.mem_top⟩, hJS⟩

theorem trivialGrading_invariantSpace {k K : Type u} [Field k] [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) :
    (_root_.Desingularization.SemistableReduction.SchemeModels.trivialGrading : _root_.Desingularization.LogRegularModels.TorusGrading k K 0).IsCoveredByInvariantCharts X := by
  obtain ⟨⟨s, -, -, hsA, hXs⟩, -⟩ := hX
  intro R hR
  rw [hXs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR
  refine ⟨A, hsA A hA, ?_, hRA, ?_⟩
  · intro x hx
    exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨Submodule.mem_top, hx⟩)
  · rw [hXs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA

end Desingularization.WeakFactorization.MonomialFans.MonomialElements

namespace Desingularization.WeakFactorization.ToroidalFans
universe u
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization.MonomialFans.MonomialElements

theorem monomial_at_points (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.WeakFactorization.ToroidalFans.MonomialAtPoint k := by
  intro K _ _ W D J hW hD hDreg hJ h1 _hreg htor
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hPt := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.valuationPointAxioms k
  have cover_of : ∀ X : _root_.Desingularization.LogRegularModels.Model k K, _root_.Desingularization.LogRegularModels.IsNormalVariety X → ∀ R ∈ X,
      ∃ A, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    intro X hX R hR
    obtain ⟨s, -, -, hsA, hXs⟩ := hX.1
    rw [hXs] at hR ⊢
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR
    exact ⟨A, hsA A hA, hRA, Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA⟩
  have pt_of : ∀ X : _root_.Desingularization.LogRegularModels.Model k K, _root_.Desingularization.LogRegularModels.IsNormalVariety X → ∀ R ∈ X,
      Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := fun X hX R hR => by
    obtain ⟨A, hA, hRA, -⟩ := cover_of X hX R hR
    exact ⟨A, hA, hRA⟩
  have loc_of : ∀ X : _root_.Desingularization.LogRegularModels.Model k K, _root_.Desingularization.LogRegularModels.IsNormalVariety X → ∀ R ∈ X,
      Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := fun X hX R hR => by
    obtain ⟨A, -, hRA, -⟩ := cover_of X hX R hR
    exact ((hB.1).mp hRA).1
  have span_sub : ∀ (R : Subalgebra k K) (S : Set K), S ⊆ R → _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
    intro R S hS x hx
    change x ∈ Submodule.span R S at hx
    show x ∈ R
    induction hx using Submodule.span_induction with
    | mem y hy => exact hS hy
    | zero => exact R.zero_mem
    | add y z _ _ hy hz => exact R.add_mem hy hz
    | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy
  have hsubR : ∀ I : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal W I → ∀ R ∈ W, I R ⊆ R := by
    intro I hI R hR
    obtain ⟨A, hA, hRA, hAW⟩ := cover_of W hW R hR
    obtain ⟨S, -, hSA, -, hIS⟩ := hI A hA hAW
    rw [hIS R hRA]
    exact span_sub R S (fun x hx => Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hRA (hSA hx))
  have pull_self : ∀ I : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal W I → ∀ R ∈ W, _root_.Desingularization.LogRegularModels.pullback W I R = I R := by
    intro I hI R hR
    obtain ⟨A, hA, hRA, hAW⟩ := cover_of W hW R hR
    obtain ⟨S, -, -, -, hIS⟩ := hI A hA hAW
    rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates hB hW hR (loc_of W hW R hR) ⟨le_rfl, fun _ h => h⟩ I, hIS R hRA,
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.spanIn_spanIn_of_le le_rfl]
  have hcos := Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem
    hB hV hW hJ hD h1
  let F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K 0 :=
    { X := W, G := _root_.Desingularization.SemistableReduction.SchemeModels.trivialGrading, π := D, var := hW,
      inv := trivialGrading_invariantSpace hW, idl := hD, πinv := trivialGrading_invariantIdeal hD,
      reg := fun R hR _ => hDreg R hR }
  have hModel : F.IsNormalizedBlowupModel W := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.isModelSelf k K 0 F
  have hOpen : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
    unfold _root_.Desingularization.LogRegularModels.IsOpenSubspace
    exact ⟨subset_rfl, cover_of W hW⟩
  have hCov : F.G.IsCoveredByInvariantCharts W := trivialGrading_invariantSpace hW
  have hJinv : F.G.IsInvariantIdeal W J := trivialGrading_invariantIdeal hJ
  have hJadm : F.IsAdmissibleIdeal W J := by
    unfold _root_.Desingularization.LogRegularModels.TorusInvariantPair.IsAdmissibleIdeal
    refine ⟨hJ, hJinv, fun R hR => ?_⟩
    show _root_.Desingularization.LogRegularModels.pullback W D R ⊆ _root_.Desingularization.LogRegularModels.radical R (J R)
    rw [pull_self D hD R hR]
    exact hcos R hR
  have hLR : ∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R := by
    intro R hR
    show Nonempty (_root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback W D R))
    rw [pull_self D hD R hR]
    exact hDreg R hR
  obtain ⟨MI, hMIadm, hMIprop, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.taylorCoeffIdealMonomial k K 0 F W W J hModel hOpen hCov hLR hJadm
  have hMIcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W MI := by
    unfold _root_.Desingularization.LogRegularModels.TorusInvariantPair.IsAdmissibleIdeal at hMIadm
    exact hMIadm.1
  refine ⟨MI, hMIcoh, fun R hR => ?_, ?_⟩
  · have hm := (hMIprop R hR).2
    have hmon : _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback W D) R = _root_.Desingularization.LogRegularModels.monomials D R := by
      unfold _root_.Desingularization.LogRegularModels.monomials
      rw [pull_self D hD R hR]
    unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at hm ⊢
    change MI R = _root_.Desingularization.LogRegularModels.spanIn R (MI R ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback W D) R) at hm
    rw [hmon] at hm
    exact hm
  · refine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureEqOfNormEq k K 0 F W W MI J hModel hOpen hMIcoh hJ ?_).2
    intro w hw
    obtain ⟨hwR, h1w, Rc, hRc, hcRc⟩ := hw
    obtain ⟨hW'v, -, hprinc, -, huniq⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIsVariety k K 0 F W J hW hCov hJ hJinv
    obtain ⟨R', ⟨hR'W', hcR'⟩, -⟩ := huniq w ⟨Rc, hRc, hcRc⟩ ⟨w.R, hwR, rfl, h1 w.R hwR h1w⟩
    obtain ⟨R0, hR0, hdom⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR'W'
    have hR'loc := loc_of _ hW'v R' hR'W'
    have hpJ : _root_.Desingularization.LogRegularModels.pullback W J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R0) := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates hB hW hR0 hR'loc hdom J
    have hpMI : _root_.Desingularization.LogRegularModels.pullback W MI R' = _root_.Desingularization.LogRegularModels.spanIn R' (MI R0) := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates hB hW hR0 hR'loc hdom MI
    have hpD : _root_.Desingularization.LogRegularModels.pullback W D R' = _root_.Desingularization.LogRegularModels.spanIn R' (D R0) := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates hB hW hR0 hR'loc hdom D
    have hR0R' : R0 ≤ R' := hdom.1
    obtain ⟨g, hg⟩ := hprinc R' hR'W'
    have hgR' : g ∈ R' := by
      have hgm : g ∈ _root_.Desingularization.LogRegularModels.spanIn R' (J R0) := by
        rw [← hpJ, hg]; exact Submodule.subset_span rfl
      exact span_sub R' (J R0) (fun x hx => hR0R' (hsubR J hJ R0 hR0 hx)) hgm
    have hg0 : g ≠ 0 := by
      intro hg0
      obtain ⟨A, hA, hR0A, hAW⟩ := cover_of W hW R0 hR0
      obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A hA hAW
      have hfJ : f ∈ J R0 := by rw [hJS R0 hR0A]; exact Submodule.subset_span hfS
      have hf' : f ∈ _root_.Desingularization.LogRegularModels.spanIn R' {g} := by rw [← hg, hpJ]; exact Submodule.subset_span hfJ
      rw [hg0] at hf'
      change f ∈ Submodule.span R' {(0 : K)} at hf'
      rw [Submodule.span_singleton_eq_bot.mpr rfl] at hf'
      exact hf0 ((Submodule.mem_bot _).mp hf')
    have hclaim : _root_.Desingularization.LogRegularModels.spanIn R' (MI R0) = _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
      obtain ⟨T, hT, hST, -⟩ := htor R' hR'W' R0 hR0 hdom
      have hDR0 : D R0 ⊆ R0 := hsubR D hD R0 hR0
      obtain ⟨T0, hT0, hT0f, s, hs, hsp⟩ :=
        exists_blowupChart_of_mem_spec hB hDR0 (pt_of _ hW'v R' hR'W') hR0R' hT hST
      have hpD0 := pull_self D hD R0 hR0
      have hmon : _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback W D) R0 = _root_.Desingularization.LogRegularModels.monomials D R0 := by
        unfold _root_.Desingularization.LogRegularModels.monomials
        rw [hpD0]
      obtain ⟨hlogR', htrans⟩ := good_of_blowupChart (π := _root_.Desingularization.LogRegularModels.pullback W D) (pt_of W hW R0 hR0)
        (pt_of _ hW'v R' hR'W') hR0R' (by rw [hpD0]; exact hDR0)
        (by rw [hpD0, hpD]; intro f hf; exact Submodule.subset_span hf)
        (by rw [hpD, hpD0])
        (by rw [hmon]; exact hT0) hT0f hs hsp
        (by show Nonempty (_root_.Desingularization.LogRegularModels.LogCoordinates R0 (_root_.Desingularization.LogRegularModels.pullback W D R0)); rw [hpD0]; exact hDreg R0 hR0)
      have hTay := htrans (J R0) (MI R0) (hMIprop R0 hR0).1
      rw [← hpJ, hg] at hTay
      have hgmon : ({g} : Set K) ⊆ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R' := by
        rw [Set.singleton_subset_iff]
        refine ⟨hgR', hg0, ?_⟩
        show _root_.Desingularization.LogRegularModels.pullback W D R' ⊆ _root_.Desingularization.LogRegularModels.radical R' {g}
        rw [hpD]
        apply Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.spanIn_subset_radical
        intro f hf
        obtain ⟨hfR0, n, hn⟩ := hcos R0 hR0 hf
        refine ⟨hR0R' hfR0, n, ?_⟩
        rw [← hg, hpJ]
        exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.spanIn_subset_spanIn_of_le hR0R' (J R0) hn
      exact (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialIdealBoundsTaylor k K 0 F (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) R' {g}
        ⟨J, hJadm, rfl⟩ hR'W' hlogR' hgmon).1 _ hTay
    have hLies : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) W :=
      fun R'' hR'' => Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR''
    have e1 := hPt.norm_pull hW hW'v hLies hJ ⟨R', hR'W', hcR'⟩
    have e2 := hPt.norm_pull hW hW'v hLies hMIcoh ⟨R', hR'W', hcR'⟩
    have hgs : ({g} : Set K) ⊆ R' := Set.singleton_subset_iff.mpr hgR'
    obtain ⟨g1, hg1, e3⟩ := (hPt.norm (J := _root_.Desingularization.LogRegularModels.pullback W J) hW'v hR'W' hcR' (Set.finite_singleton g)
      (Set.singleton_nonempty g) hgs hg).1
    obtain ⟨g2, hg2, e4⟩ := (hPt.norm (J := _root_.Desingularization.LogRegularModels.pullback W MI) hW'v hR'W' hcR' (Set.finite_singleton g)
      (Set.singleton_nonempty g) hgs (hpMI.trans hclaim)).1
    rw [← e2, ← e1, e4, e3, Set.mem_singleton_iff.mp hg1, Set.mem_singleton_iff.mp hg2]

end Desingularization.WeakFactorization.ToroidalFans
