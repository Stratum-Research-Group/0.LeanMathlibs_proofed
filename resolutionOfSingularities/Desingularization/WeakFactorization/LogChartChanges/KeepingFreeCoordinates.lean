import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfRegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralReparametrization
import Desingularization.SemistableReduction.LogChartAlgebra.MulIntegralUnitSeries
import Desingularization.LogResolution.RegularSystemMonomials.FreenessOfLogChartNonUnits
import Desingularization.Statements
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

open Desingularization.LogResolution.RegularSystemMonomials

open Desingularization.LogRegularModels in
private def relabelBoundary {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}
    {P P' : Set K} (C : LogCoordinates R P) (h : radical R P = radical R P') : LogCoordinates R P' :=
  { C with
    bdry := by
      obtain ⟨a₀, ha₀, hn, hr⟩ := C.bdry
      exact ⟨a₀, ha₀, hn, h.symm.trans hr⟩ }

open Desingularization.LogRegularModels in
private theorem prod_pow_mem_pow_sum {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K}
    (M : Submodule S K) {ι : Type} [DecidableEq ι] (f : ι → K) (hf : ∀ i, f i ∈ M) (a : ι → ℕ) (s : Finset ι) :
    ∏ i ∈ s, f i ^ a i ∈ M ^ (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Submodule.mem_one.mpr ⟨1, map_one _⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow M (hf i) (a i)) ih

open Desingularization.LogRegularModels in
private theorem pow_le_sq_of_le_one {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K}
    (M : Submodule S K) (hM : M ≤ 1) (n : ℕ) (hn : 2 ≤ n) : M ^ n ≤ M * M := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hj : M ^ j ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      calc M ^ j * M ≤ 1 * 1 := mul_le_mul' (ih (by omega)) hM
        _ = 1 := one_mul 1
  calc M ^ (2 + j) = (M * M) * M ^ j := by rw [pow_add, sq]
    _ ≤ (M * M) * 1 := mul_le_mul' le_rfl hj
    _ = M * M := mul_one _

open Desingularization.LogRegularModels in
private theorem exists_injective_boundary_assoc {k K : Type u} [Field k] [Field K] [Algebra k K]
    (hP : SncLogCoordProperties k) {S : Subalgebra k K} {P : Set K} (hE : IsEssentiallyFiniteType S)
    (hPS : P ⊆ S) (C D : LogCoordinates S P) (hC : IsSncLogCoord C) (hD : IsSncLogCoord D) :
    ∃ σ : Fin D.r → Fin C.r, Function.Injective σ ∧
      ∀ j, ∃ u, IsUnitIn S u ∧ (D.e j : K) = u * (C.e (σ j) : K) := by
  classical
  obtain ⟨hCe, -, -, -, -⟩ := hP.mem C hE hC
  obtain ⟨hDe, -, -, -, hDrad⟩ := hP.mem D hE hD
  set M : Submodule S K := Submodule.span S (nonUnits S) with hMdef
  have hone : (1 : K) ∉ nonUnits S := fun h => h.2 ⟨one_mem _, one_ne_zero, by simpa using one_mem S⟩
  have hM1 : M ≤ 1 := by
    rw [hMdef, Submodule.span_le]
    intro x hx
    exact Submodule.mem_one.mpr ⟨⟨x, hx.1⟩, rfl⟩
  
  have hnotsq : ∀ j, (D.e j : K) ∉ ((M * M : Submodule S K) : Set K) := by
    intro j hj
    have := (hP.indep D hE hD (Pi.single j 1) 0
      (fun i => by
        by_cases h : i = j
        · subst h; simpa using one_mem S
        · simp [Pi.single_apply, h, zero_mem])
      (fun l => by simp [zero_mem]) (by simpa [Pi.single_apply] using hj)).1 j
    exact hone (by simpa using this)
  have hassoc : ∀ j, ∃ i, ∃ u, IsUnitIn S u ∧ (D.e j : K) = u * (C.e i : K) := by
    intro j
    have hmS : (D.e j : K) ∈ S := (hDe j).1
    have hπ : P ⊆ radical S {(D.e j : K)} := by
      intro f hf
      have hfP : f ∈ radical S P := ⟨hPS hf, 1, by
        simpa [spanIn] using (Submodule.subset_span hf : f ∈ Submodule.span S P)⟩
      rw [hDrad] at hfP
      obtain ⟨hfS, n, hn⟩ := hfP
      refine ⟨hfS, n, ?_⟩
      have hprod : (∏ i, (D.e i : K)) ∈ Submodule.span S {(D.e j : K)} := by
        rw [Submodule.mem_span_singleton]
        refine ⟨⟨∏ i ∈ Finset.univ.erase j, (D.e i : K), Subalgebra.prod_mem _ fun i _ => (hDe i).1⟩, ?_⟩
        rw [Subalgebra.smul_def]
        exact Finset.prod_erase_mul _ _ (Finset.mem_univ j)
      have hle : Submodule.span S {∏ i, (D.e i : K)} ≤ Submodule.span S {(D.e j : K)} :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hprod)
      exact hle hn
    obtain ⟨a, hu⟩ := hP.mono C hE hC (D.e j) hmS (D.e j).ne_zero hπ
    have hprod0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (C.e i).ne_zero
    set u := (D.e j : K) / ∏ i, (C.e i : K) ^ a i with hudef
    have hDu : (D.e j : K) = u * ∏ i, (C.e i : K) ^ a i := by
      rw [hudef, div_mul_cancel₀ _ hprod0]
    have hsum_ne : ∑ i, a i ≠ 0 := by
      intro h0
      have ha0 : ∀ i, a i = 0 := fun i => (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      have : (D.e j : K) = u := by simp [hDu, ha0]
      exact (hDe j).2 (by rw [this]; exact hu)
    have hsum_lt : ∑ i, a i < 2 := by
      by_contra hge
      push Not at hge
      have hmem : (∏ i, (C.e i : K) ^ a i) ∈ M ^ (∑ i, a i) :=
        prod_pow_mem_pow_sum M (fun i => (C.e i : K)) (fun i => Submodule.subset_span (hCe i)) a _
      have hmem2 : (∏ i, (C.e i : K) ^ a i) ∈ M * M := pow_le_sq_of_le_one M hM1 _ hge hmem
      apply hnotsq j
      rw [hDu]
      have := Submodule.smul_mem (M * M) (⟨u, hu.1⟩ : S) hmem2
      simpa [Subalgebra.smul_def] using this
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    have hai : a i = 1 := by omega
    have hrest : ∀ i' ∈ Finset.univ.erase i, a i' = 0 :=
      Finset.sum_eq_zero_iff.mp (by omega)
    refine ⟨i, u, hu, ?_⟩
    rw [hDu, Finset.prod_eq_single i (fun b hb hbi => by
      rw [hrest b (Finset.mem_erase.mpr ⟨hbi, hb⟩), pow_zero]) (by simp), hai, pow_one]
  choose σ u hu hσ using hassoc
  refine ⟨σ, fun j j' hjj' => ?_, fun j => ⟨u j, hu j, hσ j⟩⟩
  by_contra hne
  obtain ⟨hu'S, hu'0, hu'inv⟩ := hu j'
  set v : K := u j * (u j')⁻¹ with hvdef
  have hvS : v ∈ S := mul_mem (hu j).1 hu'inv
  have hrel : (D.e j : K) = v * (D.e j' : K) := by
    rw [hσ j, hσ j', hjj', hvdef]
    field_simp
  let a : Fin D.r → K := fun i => if i = j then 1 else if i = j' then -v else 0
  have haS : ∀ i, a i ∈ S := by
    intro i
    simp only [a]
    split_ifs
    · exact one_mem S
    · exact neg_mem hvS
    · exact zero_mem S
  have h0 : ∑ i, a i * (D.e i : K) = 0 := by
    have hsplit : ∀ i, a i * (D.e i : K) =
        (if i = j then (D.e j : K) else 0) + (if i = j' then -v * (D.e j' : K) else 0) := by
      intro i
      simp only [a]
      by_cases h1 : i = j
      · subst h1; simp [hne]
      · by_cases h2 : i = j'
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), hrel]
    ring
  have := (hP.indep D hE hD a 0 haS (fun l => by simp [zero_mem])
    (by simp [h0, zero_mem])).1 j
  exact hone (by simpa [a] using this)

theorem exists_logCoordinates_keeping_free_coordinates (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (A S : Subalgebra k K) (r c d c' : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) (a₀ : Fin r → ℤ) (b : Fin c' ↪ Fin c) (hch : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀) (hS : S ∈ _root_.Desingularization.LogRegularModels.spec A)
    {πS : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates S πS) (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) (hradS : _root_.Desingularization.LogRegularModels.radical S πS = _root_.Desingularization.LogRegularModels.radical S {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀})
    (hyN : ∀ l, y (b l) ∈ _root_.Desingularization.LogRegularModels.nonUnits S) :
    ∃ C' : _root_.Desingularization.LogRegularModels.LogCoordinates S πS, Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C' ∧ ∃ (h1 : C'.r = C.r), (∀ i, (C'.e i : K) = ((C.e (Fin.cast h1 i) : Kˣ) : K)) ∧
      ∃ b' : Fin c' ↪ Fin C'.c, ∀ l, C'.y (b' l) = y (b l) := by
  classical
  open Desingularization.LogRegularModels in
  open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts in
  have hP : SncLogCoordProperties k :=
    sncLogCoordProperties_of_isNormal (sncLogCoordIsNormal_of_perfectBaseField k)
      (LogChartProperties.dimensionFormulaAtPoint (k := k))
      (LogChartProperties.existsLogChartNearPoint (k := k))
      (LogChartProperties.logChartTaylorExistsUnique (k := k))
      (LogChartProperties.monomialDivisorUnitTimesMonomial (k := k))
  open Desingularization.LogRegularModels in
  open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts in
  · have hch0 := hch
    unfold IsEtaleLogChart at hch0
    obtain ⟨hAff, hfg, hsat, hgen, ⟨hle, het⟩, hlin, ha₀, hdom, -⟩ := hch0
    have hE : IsEssentiallyFiniteType S := ⟨A, hAff.1, hAff.2.1, hS⟩
    set m₀ : K := laurentMonomial e a₀ with hm₀def
    have hm₀S : m₀ ∈ S := by
      have h1 : m₀ ∈ monomialSubalgebra (k := k) e Q y W :=
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨a₀, ha₀, rfl⟩))
      obtain ⟨p, -, hp⟩ := hS
      rw [hp]
      exact Algebra.subset_adjoin (Or.inl (hle h1))
    let π' : IdealSheaf k K := fun _ => ({m₀} : Set K)
    have hch' : IsEtaleLogChart π' A e Q y W a₀ := by
      unfold IsEtaleLogChart
      exact ⟨hAff, hfg, hsat, hgen, ⟨hle, het⟩, hlin, ha₀, hdom, fun _ _ => rfl⟩
    let Cb : LogCoordinates S {m₀} := relabelBoundary C hradS
    have hCb : IsSncLogCoord Cb := hC
    have hreg : IsRegularWithNormalCrossings π' S := ⟨Cb, hCb⟩
    have hπ'S : π' S ⊆ S := Set.singleton_subset_iff.mpr hm₀S
    have hext := freeOfLogChartNonUnits k K π' A S r c d c' e Q y W a₀ b hch' hS hπ'S hreg hyN
    unfold ExtendsToLogCoordinates at hext
    obtain ⟨C1, b1, hC1, hyb⟩ := hext
    obtain ⟨σ, hσinj, hσ⟩ := exists_injective_boundary_assoc hP hE (Set.singleton_subset_iff.mpr hm₀S) Cb C1 hCb hC1
    obtain ⟨τ, hτinj, -⟩ := exists_injective_boundary_assoc hP hE (Set.singleton_subset_iff.mpr hm₀S) C1 Cb hC1 hCb
    have hr : C1.r = C.r := by
      have h1 := Fintype.card_le_of_injective σ hσinj
      have h2 := Fintype.card_le_of_injective τ hτinj
      simp only [Fintype.card_fin] at h1 h2
      exact le_antisymm h1 h2
    obtain ⟨hCe, -, -, -, hCrad⟩ := hP.mem C hE hC
    obtain ⟨-, hC1y, -, hC1max, -⟩ := hP.mem C1 hE hC1
    have hmax : nonUnits S = spanIn S (Set.range (fun i => (C.e i : K)) ∪ Set.range C1.y) := by
      apply Set.Subset.antisymm
      · rw [hC1max]
        unfold spanIn
        apply SetLike.coe_subset_coe.mpr
        apply Submodule.span_le.mpr
        rintro x (⟨j, rfl⟩ | ⟨l, rfl⟩)
        · obtain ⟨u, hu, he⟩ := hσ j
          show ((C1.e j : Kˣ) : K) ∈ _
          rw [he]
          have := Submodule.smul_mem (Submodule.span S (Set.range (fun i => (C.e i : K)) ∪ Set.range C1.y))
            (⟨u, hu.1⟩ : S) (Submodule.subset_span (Or.inl ⟨σ j, rfl⟩))
          rw [Subalgebra.smul_def] at this
          exact this
        · exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
      · have hsub : Set.range (fun i => (C.e i : K)) ∪ Set.range C1.y ⊆ nonUnits S := by
          rintro x (⟨i, rfl⟩ | ⟨l, rfl⟩)
          · exact hCe i
          · exact hC1y l
        rw [hC1max] at hsub ⊢
        unfold spanIn at hsub ⊢
        exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hsub)
    have hdim : Algebra.trdeg k K = (C.r + C1.c + C1.d : ℕ) := by
      rw [C1.dim, hr]
    obtain ⟨C', hC', h1, h2, he', hy'⟩ :=
      exists_isSncLogCoord_of_regularParameters (R := S) (πR := πS) C.e C1.y C1.W hmax C1.res C1.sep hdim hCrad
    refine ⟨C', hC', h1, fun i => he' i, ⟨fun l => Fin.cast h2.symm (b1 l),
      (Fin.cast_injective _).comp b1.injective⟩, fun l => ?_⟩
    simp only [Function.Embedding.coeFn_mk]
    rw [hy', Fin.cast_cast, Fin.cast_eq_self, hyb]

end Desingularization.WeakFactorization.LogChartChanges
