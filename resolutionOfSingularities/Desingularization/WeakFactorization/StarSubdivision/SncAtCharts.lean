import Desingularization.WeakFactorization.StarSubdivision.RaysAndCoordinates
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma mul_mem_spanIn_singleton {R : Subalgebra k K} {p y : K} (hp : p ∈ R) :
    p * y ∈ _root_.Desingularization.LogRegularModels.spanIn R {y} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  have h := Submodule.smul_mem (Submodule.span R ({y} : Set K)) (⟨p, hp⟩ : R)
    (Submodule.subset_span (Set.mem_singleton y))
  rwa [Subalgebra.smul_def] at h

theorem one_mem_monomials_of_subset {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, ?_⟩⟩
  rw [pow_one, ← mul_one f]
  exact mul_mem_spanIn_singleton (h hf)

private lemma eq_zero_of_isUnitIn_one_div_zpow {ζ : Subalgebra k K} {g : K} (hg : g ∈ ζ)
    (hgu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ζ g) {n : ℤ}
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (1 / g ^ n)) : n = 0 := by
  by_contra hn
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h.2.1 (by rw [zero_zpow n hn, div_zero])
  have hinv : (g ^ n.natAbs)⁻¹ ∈ ζ := by
    rcases Int.natAbs_eq n with hn' | hn'
    · have h3 := h.1
      rw [hn', zpow_natCast, one_div] at h3
      exact h3
    · have h3 := h.2.2
      rw [hn', zpow_neg, zpow_natCast, one_div, inv_inv] at h3
      exact h3
  obtain ⟨M, hM⟩ : ∃ M, n.natAbs = M + 1 := ⟨n.natAbs - 1, by have := Int.natAbs_pos.mpr hn; omega⟩
  rw [hM] at hinv
  apply hgu
  refine ⟨hg, hg0, ?_⟩
  have h4 : g⁻¹ = g ^ M * (g ^ (M + 1))⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg0), one_mul]
  rw [h4]
  exact ζ.mul_mem (ζ.pow_mem hg _) hinv

theorem order_one {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ζ : Subalgebra k K} (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ζ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ζ 1 = 0 := by
  unfold ord
  split_ifs with hex
  · obtain ⟨g, hgM, hgu, -, hu⟩ := hex.choose_spec
    exact eq_zero_of_isUnitIn_one_div_zpow hgM.1 hgu hu
  · rfl

theorem order_prod_pow {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ζ : Subalgebra k K} (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ζ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ζ) (h1 : π ζ ⊆ ζ)
    {r : ℕ} (e : Fin r → K) (he : ∀ i, e i ∈ _root_.Desingularization.LogRegularModels.monomials π ζ) (a : Fin r → ℕ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ζ (∏ i, e i ^ a i) = ∑ i, (a i : ℤ) * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ζ (e i) := by
  classical
  have P := MonomialGenerators.ord_properties_of_isBoundaryComponent K π ζ hp hc
  have h1m : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π ζ :=
    one_mem_monomials_of_subset h1
  have hpow : ∀ y ∈ _root_.Desingularization.LogRegularModels.monomials π ζ, ∀ n : ℕ,
      y ^ n ∈ _root_.Desingularization.LogRegularModels.monomials π ζ ∧ ord π ζ (y ^ n) = (n : ℤ) * ord π ζ y := by
    intro y hy n
    induction n with
    | zero => simpa using ⟨h1m, order_one hc⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ]
        exact mul_mem_monomials ih.1 hy
      · rw [pow_succ, (P.1 _ ih.1 _ hy).1, ih.2]
        push_cast
        ring
  have key : ∀ s : Finset (Fin r), (∏ i ∈ s, e i ^ a i) ∈ _root_.Desingularization.LogRegularModels.monomials π ζ ∧
      ord π ζ (∏ i ∈ s, e i ^ a i) = ∑ i ∈ s, (a i : ℤ) * ord π ζ (e i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ⟨h1m, order_one hc⟩
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      have hj' := hpow (e j) (he j) (a j)
      exact ⟨mul_mem_monomials hj'.1 ih.1, by rw [(P.1 _ hj'.1 _ ih.1).1, hj'.2, ih.2]⟩
  exact (key Finset.univ).2

theorem add_le_sum_of_ne {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ s, 0 ≤ f i) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : f i + f j ≤ ∑ l ∈ s, f l := by
  have hsub : ({i, j} : Finset ι) ⊆ s := by
    intro l hl
    rw [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hi
    · exact hj
  calc f i + f j = ∑ l ∈ ({i, j} : Finset ι), f l := by rw [Finset.sum_pair hij]
    _ ≤ ∑ l ∈ s, f l := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l hl _ => hf l hl)

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

private lemma spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro y hy
  unfold _root_.Desingularization.LogRegularModels.spanIn at hy
  rw [SetLike.mem_coe] at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact h hz
  | zero => exact R.zero_mem
  | add z z' _ _ hz hz' => exact R.add_mem hz hz'
  | smul r z _ hz =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem r.2 hz

private lemma exists_chart_of_mem {V : _root_.Desingularization.LogRegularModels.Model k K}
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ A, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧
      _root_.Desingularization.LogRegularModels.spec A ⊆ V ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A := by
  obtain ⟨⟨s, -, -, hs, hVs⟩, -⟩ := hV
  subst hVs
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA, hRA⟩

private lemma isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {u : K}
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) :
    _root_.Desingularization.LogRegularModels.IsUnitIn S u :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

theorem pullback_subset {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : AdmissibleModel X D V) {R : Subalgebra k K} (hR : R ∈ V) : _root_.Desingularization.LogRegularModels.pullback X D R ⊆ R := by
  have hX := hV.goodSet.1
  have hDc := hV.goodSet.2.1
  unfold _root_.Desingularization.LogRegularModels.pullback
  apply spanIn_subset_of_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  obtain ⟨A, hA, hAX, hR₀A⟩ := exists_chart_of_mem hX hR₀
  obtain ⟨S, -, hSA, -, hDS⟩ := hDc A hA hAX
  rw [hDS R₀ hR₀A] at hf
  exact hdom.1 (spanIn_subset_of_subset (fun y hy => le_of_mem_spec hR₀A (hSA hy)) hf)

theorem snc_at_chart (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m} (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀)
    (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)) {R₀ : Subalgebra k K}
    {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R' := by
  classical
  have hL := local_toric_charts k
  have hR' := w.mem_toricModel
  rw [hL.snc K X D _ hV.goodSet R' hR']
  unfold monomialLattice
  have hfin := hL.fin K X D _ hV.goodSet R' hR'
  haveI : Finite (components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
      (_root_.Desingularization.LogRegularModels.pullback X D) R') := hfin.to_subtype
  haveI := Fintype.ofFinite (components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
      (_root_.Desingularization.LogRegularModels.pullback X D) R')
  obtain ⟨b, hb⟩ := Δ.unimodular σ w.cone_mem
  have hsingle : ∀ ζ₀ : components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
      (_root_.Desingularization.LogRegularModels.pullback X D) R',
      Pi.single ζ₀ (1 : ℤ) ∈ AddSubgroup.closure
        (tropicalization (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
          (_root_.Desingularization.LogRegularModels.pullback X D) R' ''
          _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R') := by
    intro ζ₀
    obtain ⟨g, hg, hg₀, -⟩ := exists_ray hD hS hF hr hp hV w hx ζ₀.2
    apply AddSubgroup.subset_closure
    refine ⟨_, coordinate_mem_pullback_monomials hS w hx hb hg, ?_⟩
    funext ζ
    unfold tropicalization
    rw [order_coordinate hD hS hF hr hp hV w hx hb ζ₀.2 hg hg₀ ζ.2, Pi.single_apply]
    simp only [Subtype.coe_inj]
  rw [eq_top_iff]
  intro f _
  rw [← Finset.univ_sum_single f]
  refine AddSubgroup.sum_mem _ (fun ζ _ => ?_)
  have hf : (Pi.single (M := fun _ => ℤ) ζ (f ζ)) = (f ζ) • Pi.single (M := fun _ => ℤ) ζ (1 : ℤ) := by
    funext η
    simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hf]
  exact AddSubgroup.zsmul_mem _ (hsingle ζ) _

theorem snc_ingredients : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k := by
  open SemistableReduction.SingularLocusIdeals in
  exact sncLogCoordProperties_of_isNormal (sncLogCoordIsNormal_of_perfectBaseField k)
    (LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
    (LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (LogCharts.LogChartProperties.logChartTaylorExistsUnique k)
    (LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)

theorem essentialPoint_of_mem {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R := by
  obtain ⟨A, hA, -, hRA⟩ := exists_chart_of_mem hV hR
  exact ⟨A, hA.1, hA.2.1, hRA⟩

theorem log_coordinate_mem_pullback_monomials {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : AdmissibleModel X D V) {R' : Subalgebra k K} (hR' : R' ∈ V)
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R' (_root_.Desingularization.LogRegularModels.pullback X D R')) (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) (i : Fin C.r) : (C.e i : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R' := by
  classical
  have hE := essentialPoint_of_mem hV.isVariety hR'
  obtain ⟨hnu, -, -, -, hrad⟩ := (snc_ingredients (k := k)).mem C hE hC
  have hsub := pullback_subset hV hR'
  refine ⟨(hnu i).1, Units.ne_zero _, fun f hf => ?_⟩
  have h1 : f ∈ _root_.Desingularization.LogRegularModels.radical R'
      (_root_.Desingularization.LogRegularModels.pullback X D R') := by
    refine ⟨hsub hf, 1, ?_⟩
    rw [pow_one]
    exact Submodule.subset_span hf
  rw [hrad] at h1
  refine radical_subset_of_mem_span ?_ h1
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (C.e j : K)) (Finset.mem_univ i), mul_comm]
  exact mul_mem_spanIn_singleton (Subalgebra.prod_mem _ (fun j _ => (hnu j).1))

open Classical in
theorem coordinate_order_eq (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m} (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀)
    (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)) {R₀ : Subalgebra k K}
    {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)} (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b)
    {ζ₀ : Subalgebra k K} (h₀ : ζ₀ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R') {g : Fin m → ℤ} (hg : g ∈ σ)
    (hg₀ : ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ₀ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a)
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R' (_root_.Desingularization.LogRegularModels.pullback X D R')) (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) :
    ∃ j, _root_.Desingularization.LogRegularModels.IsUnitIn R' (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b g) / C.e j) := by
  classical
  have hL := local_toric_charts k
  have hR' := w.mem_toricModel
  have hG := hV.goodSet
  have hc := coordinate_mem_pullback_monomials hS w hx hb hg
  have h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R' :=
    one_mem_monomials_of_subset (pullback_subset hV hR')
  have hE := essentialPoint_of_mem hV.isVariety hR'
  have hSP := snc_ingredients (k := k)
  obtain ⟨a, ha⟩ := hSP.mono C hE hC _ hc.1 hc.2.1 hc.2.2
  have hcomp : ∀ ζ ∈ components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
      (_root_.Desingularization.LogRegularModels.pullback X D) R',
      IsPoint ζ ∧ IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X D) ζ ∧ R' ≤ ζ := by
    rintro ζ ⟨hζV, hle, hbc⟩
    obtain ⟨A, hA, -, hζA⟩ := exists_chart_of_mem hV.isVariety hζV
    exact ⟨⟨A, hA, hζA⟩, hbc, hle⟩
  have hord := fun ζ (hζ : ζ ∈ components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
      (_root_.Desingularization.LogRegularModels.pullback X D) R') =>
    order_coordinate hD hS hF hr hp hV w hx hb h₀ hg hg₀ hζ
  obtain ⟨hp₀, hc₀, hle₀⟩ := hcomp ζ₀ h₀
  have hcnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R'
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b g)) := by
    intro hu
    have h2 := (MonomialGenerators.ord_properties_of_isBoundaryComponent K _ ζ₀ hp₀ hc₀).2 _
      (isUnitIn_mono hle₀ hu) 1
    rw [mul_one, order_one hc₀, hord ζ₀ h₀, if_pos rfl] at h2
    exact one_ne_zero h2
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra hcon
    have ha0 : a = 0 := funext fun i => by_contra fun h => hcon ⟨i, h⟩
    apply hcnu
    simpa [ha0] using ha
  refine ⟨j, ?_⟩
  have hej := log_coordinate_mem_pullback_monomials hV hR' C hC j
  have hdiv := hL.div K X D _ hG R' hR'
  have he0 : ∀ i, (C.e i : K) ≠ 0 := fun i => Units.ne_zero _
  have hcej : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b g) / C.e j ∈ R' := by
    have hP : (∏ i, (C.e i : K) ^ a i) =
        (C.e j : K) ^ (a j - 1) * (C.e j : K) * ∏ i ∈ Finset.univ.erase j, (C.e i : K) ^ a i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (C.e i : K) ^ a i) (Finset.mem_univ j), ← pow_succ,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)]
    have hQ : (∏ i ∈ Finset.univ.erase j, (C.e i : K) ^ a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (he0 i))
    have heq : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b g) / C.e j =
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b g) / ∏ i, (C.e i : K) ^ a i) *
          ((C.e j : K) ^ (a j - 1) * ∏ i ∈ Finset.univ.erase j, (C.e i : K) ^ a i) := by
      rw [hP]
      field_simp [he0 j, hQ, pow_ne_zero (a j - 1) (he0 j)]
    rw [heq]
    have hnuR := ((hSP.mem C hE hC).1)
    exact R'.mul_mem ha.1 (R'.mul_mem (R'.pow_mem (hnuR j).1 _)
      (Subalgebra.prod_mem _ (fun i _ => R'.pow_mem (hnuR i).1 _)))
  have hle1 := (hdiv _ hej _ hc).1 hcej
  have hge0 := (hdiv _ h1 _ hej).1 (by rw [div_one]; exact hej.1)
  have hnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (C.e j : K) :=
    ((hSP.mem C hE hC).1 j).2
  have hval : ∀ ζ ∈ components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
      (_root_.Desingularization.LogRegularModels.pullback X D) R',
      0 ≤ ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (C.e j) ∧
        ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (C.e j) ≤ if ζ = ζ₀ then 1 else 0 := by
    intro ζ hζ
    have a1 := hge0 ζ hζ
    have a2 := hle1 ζ hζ
    rw [order_one (hcomp ζ hζ).2.1] at a1
    rw [hord ζ hζ] at a2
    exact ⟨a1, a2⟩
  have hone : ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ₀ (C.e j) = 1 := by
    by_contra hne
    apply hnu
    have hz : ∀ ζ ∈ components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
        (_root_.Desingularization.LogRegularModels.pullback X D) R',
        ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (C.e j) ≤
          ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ 1 := by
      intro ζ hζ
      rw [order_one (hcomp ζ hζ).2.1]
      have := hval ζ hζ
      by_cases hζ₀ : ζ = ζ₀
      · subst hζ₀
        rw [if_pos rfl] at this
        omega
      · rw [if_neg hζ₀] at this
        omega
    have hinv := (hdiv _ hej _ h1).2 hz
    exact ⟨hej.1, he0 j, by rw [← one_div]; exact hinv⟩
  have heqo : ∀ ζ ∈ components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
      (_root_.Desingularization.LogRegularModels.pullback X D) R',
      ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ
          (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b g)) ≤
        ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (C.e j) := by
    intro ζ hζ
    rw [hord ζ hζ]
    have := hval ζ hζ
    by_cases hζ₀ : ζ = ζ₀
    · subst hζ₀
      rw [if_pos rfl, hone]
    · rw [if_neg hζ₀]
      exact this.1
  have hcej' := (hdiv _ hc _ hej).2 heqo
  exact ⟨hcej, div_ne_zero hc.2.1 (he0 j), by rw [inv_div]; exact hcej'⟩

end
end Desingularization.WeakFactorization.StarSubdivision
