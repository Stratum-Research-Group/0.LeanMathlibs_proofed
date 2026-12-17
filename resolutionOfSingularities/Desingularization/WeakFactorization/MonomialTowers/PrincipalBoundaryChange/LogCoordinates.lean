import Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange.Radicals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialTowers
open scoped BigOperators

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_span_singleton {R : Subalgebra k K} {p q : K} (hq : q ∈ R) : q * p ∈ _root_.Desingularization.LogRegularModels.spanIn R {p} := by
  show q * p ∈ ((Submodule.span R ({p} : Set K) : Submodule R K) : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨q, hq⟩, rfl⟩

private theorem spanIn_subset_spanIn {R : Subalgebra k K} {A B : Set K}
    (h : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B) :
    _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B :=
  SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h)

theorem radical_eq_of_isUnit_div {R : Subalgebra k K} {g m : K} (hgR : g ∈ R) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (g / m)) :
    _root_.Desingularization.LogRegularModels.radical R {g} = _root_.Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hu, hu0, hui⟩ := hu
  have hm : m ≠ 0 := fun h => hu0 (by rw [h, div_zero])
  have hg : g ≠ 0 := fun h => hu0 (by rw [h, zero_div])
  have h1 : g ∈ _root_.Desingularization.LogRegularModels.spanIn R {m} := by
    have := mul_mem_span_singleton (p := m) hu
    rwa [div_mul_cancel₀ g hm] at this
  have h2 : m ∈ _root_.Desingularization.LogRegularModels.spanIn R {g} := by
    have := mul_mem_span_singleton (p := g) hui
    rwa [inv_div, div_mul_cancel₀ m hg] at this
  have hs : _root_.Desingularization.LogRegularModels.spanIn R {g} = _root_.Desingularization.LogRegularModels.spanIn R {m} :=
    Set.Subset.antisymm (spanIn_subset_spanIn (Set.singleton_subset_iff.mpr h1))
      (spanIn_subset_spanIn (Set.singleton_subset_iff.mpr h2))
  unfold _root_.Desingularization.LogRegularModels.radical
  rw [hs]

private theorem radical_subset_of_pow_mem {R : Subalgebra k K} {a b : K} (N : ℕ)
    (hN : a ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn R {b}) :
    _root_.Desingularization.LogRegularModels.radical R {a} ⊆ _root_.Desingularization.LogRegularModels.radical R {b} := by
  rintro f ⟨hfR, n, hn⟩
  refine ⟨hfR, n * N, ?_⟩
  change _ ∈ ((Submodule.span R ({b} : Set K) : Submodule R K) : Set K)
  change _ ∈ ((Submodule.span R ({a} : Set K) : Submodule R K) : Set K) at hn
  change _ ∈ ((Submodule.span R ({b} : Set K) : Submodule R K) : Set K) at hN
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hn hN ⊢
  obtain ⟨t, ht⟩ := hn
  obtain ⟨s, hs⟩ := hN
  refine ⟨t ^ N * s, ?_⟩
  rw [pow_mul, ← ht]
  simp only [Subalgebra.smul_def, smul_eq_mul] at hs ⊢
  rw [mul_pow, ← hs]
  push_cast
  ring

theorem radical_monomial_eq_radical_support {R : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, ((e i : Kˣ) : K) ∈ R)
    (a : Fin r → ℕ) :
    _root_.Desingularization.LogRegularModels.radical R {∏ i, ((e i : Kˣ) : K) ^ a i} =
      _root_.Desingularization.LogRegularModels.radical R {∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((e i : Kˣ) : K)} := by
  classical
  have hM : ∏ i, ((e i : Kˣ) : K) ^ a i = ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((e i : Kˣ) : K) ^ a i := by
    refine (Finset.prod_filter_of_ne fun i _ h => ?_).symm
    intro h0
    rw [h0, pow_zero] at h
    exact h rfl
  have hMS : ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((e i : Kˣ) : K) ^ a i =
      (∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((e i : Kˣ) : K) ^ (a i - 1)) *
        ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((e i : Kˣ) : K) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have : a i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr this)]
  have hSN : (∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((e i : Kˣ) : K)) ^ (∑ j, a j) =
      (∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((e i : Kˣ) : K) ^ ((∑ j, a j) - a i)) *
        ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((e i : Kˣ) : K) ^ a i := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i))]
  apply Set.Subset.antisymm
  · apply radical_subset_of_pow_mem 1
    rw [pow_one, hM, hMS]
    exact mul_mem_span_singleton (prod_mem fun i _ => pow_mem (he i) _)
  · apply radical_subset_of_pow_mem (∑ j, a j)
    rw [hSN, hM]
    exact mul_mem_span_singleton (prod_mem fun i _ => pow_mem (he i) _)

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem snc_criterion_field : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k := by
  exact sncLogCoordProperties_of_isNormal (sncLogCoordIsNormal_of_perfectBaseField k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartTaylorExistsUnique k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)

private theorem nonneg_orthant_fg (n : ℕ) : (AddSubmonoid.nonneg (Fin n → ℤ)).FG := by
  classical
  let G := Finset.univ.image (fun j => (Pi.single j 1 : Fin n → ℤ))
  refine (AddSubmonoid.fg_iff _).2 ⟨(G : Set (Fin n → ℤ)), le_antisymm ?_ ?_, G.finite_toSet⟩ <;>
    dsimp only [G]
  · rw [AddSubmonoid.closure_le]
    intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    rw [SetLike.mem_coe, AddSubmonoid.mem_nonneg]
    intro i
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · intro x hx
    rw [AddSubmonoid.mem_nonneg] at hx
    have hx' : x = ∑ j, (x j).toNat • (Pi.single j 1 : Fin n → ℤ) := by
      ext i
      have hxi : 0 ≤ x i := hx i
      simp [Finset.sum_apply, Pi.single_apply, hxi]
    rw [hx']
    refine AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ?_) _
    simp

private theorem nonneg_orthant_closure (n : ℕ) :
    AddSubgroup.closure ((AddSubmonoid.nonneg (Fin n → ℤ) : Set (Fin n → ℤ))) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin n → ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _
  rw [SetLike.mem_coe, AddSubmonoid.mem_nonneg]
  intro i
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private theorem nonneg_orthant_sat (n : ℕ) (a : Fin n → ℤ) (m : ℕ) (hm : 0 < m)
    (h : m • a ∈ AddSubmonoid.nonneg (Fin n → ℤ)) : a ∈ AddSubmonoid.nonneg (Fin n → ℤ) := by
  rw [AddSubmonoid.mem_nonneg] at h ⊢
  intro i
  have hi := h i
  simp only [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul] at hi
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg hm' hneg
  linarith

private theorem nonneg_orthant_absorb (n : ℕ) (b : Fin n → ℤ) (hb : b ∈ AddSubmonoid.nonneg (Fin n → ℤ)) :
    ∃ N : ℕ, N • (fun _ => (1 : ℤ)) - b ∈ AddSubmonoid.nonneg (Fin n → ℤ) := by
  rw [AddSubmonoid.mem_nonneg] at hb
  refine ⟨∑ j, (b j).toNat, ?_⟩
  rw [AddSubmonoid.mem_nonneg]
  intro i
  have h1 : (b i).toNat ≤ ∑ j, (b j).toNat :=
    Finset.single_le_sum (f := fun j => (b j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ((b i).toNat : ℤ) = b i := Int.toNat_of_nonneg (hb i)
  have h3 : ((b i).toNat : ℤ) ≤ ((∑ j, (b j).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  show (0 : ℤ) ≤ (∑ j, (b j).toNat) • (1 : ℤ) - b i
  rw [nsmul_eq_mul, mul_one]
  linarith

private theorem mul_mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x m : K} (hx : x ∈ R) (hm : m ∈ S) :
    x * m ∈ _root_.Desingularization.LogRegularModels.spanIn R S :=
  Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) (Submodule.subset_span hm)

private theorem coe_prod_zpow_mem {R : Subalgebra k K} {n : ℕ} (f : Fin n → Kˣ)
    (hf : ∀ j, ((f j : Kˣ) : K) ∈ R) (b : Fin n → ℤ) (hb : ∀ j, 0 ≤ b j) :
    ((∏ j, f j ^ b j : Kˣ) : K) ∈ R := by
  rw [Units.coe_prod]
  refine prod_mem fun j _ => ?_
  rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg (hb j), zpow_natCast]
  exact pow_mem (hf j) _

private theorem coe_prod_zpow_mem_spanIn {R : Subalgebra k K} {n : ℕ} (f : Fin n → Kˣ)
    (hf : ∀ j, ((f j : Kˣ) : K) ∈ R) (b : Fin n → ℤ) (hb : ∀ j, 0 ≤ b j) (hb0 : b ≠ 0) :
    ((∏ j, f j ^ b j : Kˣ) : K) ∈
      _root_.Desingularization.LogRegularModels.spanIn R (Set.range fun j => ((f j : Kˣ) : K)) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hb0 (funext h)
  have hone : (∏ i, f i ^ (Pi.single j (1 : ℤ) : Fin n → ℤ) i : Kˣ) = f j := by
    rw [Fintype.prod_eq_single j (fun i hi => by rw [Pi.single_eq_of_ne hi, zpow_zero])]
    rw [Pi.single_eq_same, zpow_one]
  have hsplit : (∏ i, f i ^ b i : Kˣ) = (∏ i, f i ^ (b - (Pi.single j (1 : ℤ) : Fin n → ℤ)) i) * f j := by
    rw [← hone, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add]
    congr 1
    simp
  rw [hsplit, Units.val_mul]
  refine mul_mem_spanIn_of_mem (coe_prod_zpow_mem f hf _ fun i => ?_) ⟨j, rfl⟩
  by_cases h : i = j
  · subst h
    have := hb i
    simp only [Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [Pi.single_eq_of_ne h, hb i]

theorem exists_logCoord_of_principal_boundary {R : Subalgebra k K} {πR DR : Set K} (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hsnc : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (hess : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R)
    {g : K} (hDR : DR = _root_.Desingularization.LogRegularModels.spanIn R {g}) (hgR : g ∈ R) (hg0 : g ≠ 0) (hgπ : πR ⊆ _root_.Desingularization.LogRegularModels.radical R {g}) :
    ∃ C' : _root_.Desingularization.LogRegularModels.LogCoordinates R DR, Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C' ∧
      Set.range (fun i => ((C'.e i : Kˣ) : K)) ∪ Set.range C'.y =
        Set.range (fun i => ((Cd.e i : Kˣ) : K)) ∪ Set.range Cd.y := by
  classical
  have hS := snc_criterion_field (k := k)
  obtain ⟨a, ha⟩ := hS.mono Cd hess hsnc g hgR hg0 hgπ
  obtain ⟨heN, -, -, hmax, -⟩ := hS.mem Cd hess hsnc
  have heR : ∀ i, ((Cd.e i : Kˣ) : K) ∈ R := fun i => (heN i).1
  obtain ⟨r', ⟨σ⟩⟩ : ∃ n, Nonempty ({i // a i ≠ 0} ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨c₀, ⟨τ⟩⟩ : ∃ n, Nonempty ({i // a i = 0} ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  have hcard : c₀ + r' = Cd.r := by
    have := Fintype.card_congr ((τ.sumCongr σ).symm.trans (Equiv.sumCompl (fun i => a i = 0)))
    simpa [Fintype.card_sum, Fintype.card_fin] using this
  have hrad : _root_.Desingularization.LogRegularModels.radical R DR =
      _root_.Desingularization.LogRegularModels.radical R
        {∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((Cd.e i : Kˣ) : K)} := by
    rw [hDR, ← radical_monomial_eq_radical_support Cd.e heR a, ← radical_eq_of_isUnit_div hgR ha]
    unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
  have hprod : ((∏ j, (Cd.e (σ.symm j).1) ^ ((fun _ => (1 : ℤ)) j) : Kˣ) : K) =
      ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ((Cd.e i : Kˣ) : K) := by
    simp only [zpow_one, Units.coe_prod]
    rw [Equiv.prod_comp σ.symm (fun x => ((Cd.e x.1 : Kˣ) : K))]
    exact (Finset.prod_subtype (Finset.univ.filter fun i => a i ≠ 0) (p := fun i => a i ≠ 0) (fun i => by simp) (fun i => ((Cd.e i : Kˣ) : K))).symm
  refine ⟨{ r := r', c := Cd.c + c₀, d := Cd.d, e := fun j => Cd.e (σ.symm j).1,
            Q := AddSubmonoid.nonneg (Fin r' → ℤ),
            y := Fin.append Cd.y (fun j => ((Cd.e (τ.symm j).1 : Kˣ) : K)), W := Cd.W,
            fg := nonneg_orthant_fg r', sat := nonneg_orthant_sat r', gen := nonneg_orthant_closure r',
            maxl := ?_, res := Cd.res, sep := Cd.sep, dim := ?_, bdry := ?_ }, ?_, ?_⟩
  · rw [hmax]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn
      rintro x (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · by_cases hi : a i = 0
        · apply Submodule.subset_span
          right
          exact ⟨Fin.natAdd Cd.c (τ ⟨i, hi⟩), by simp [Fin.append_right]⟩
        · apply Submodule.subset_span
          left
          refine ⟨Pi.single (σ ⟨i, hi⟩) 1, ?_, ?_, ?_⟩
          · rw [AddSubmonoid.mem_nonneg]
            intro j
            by_cases h : j = σ ⟨i, hi⟩
            · subst h; simp
            · simp [Pi.single_eq_of_ne h]
          · exact fun h => by simpa using congrFun h (σ ⟨i, hi⟩)
          · rw [Fintype.prod_eq_single (σ ⟨i, hi⟩) (fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])]
            simp
      · apply Submodule.subset_span
        right
        exact ⟨Fin.castAdd c₀ l, by simp [Fin.append_left]⟩
    · apply spanIn_subset_spanIn
      rintro x (⟨b, hb, hb0, rfl⟩ | ⟨l, rfl⟩)
      · have hsub : (Set.range fun j => ((Cd.e (σ.symm j).1 : Kˣ) : K)) ⊆
            (Set.range fun i => ((Cd.e i : Kˣ) : K)) ∪ Set.range Cd.y := by
          rintro _ ⟨j, rfl⟩
          exact Or.inl ⟨_, rfl⟩
        rw [AddSubmonoid.mem_nonneg] at hb
        exact Submodule.span_mono hsub
          (coe_prod_zpow_mem_spanIn (fun j => Cd.e (σ.symm j).1) (fun j => heR _) b (fun j => hb j) hb0)
      · induction l using Fin.addCases with
        | left l =>
          apply Submodule.subset_span
          right
          exact ⟨l, by simp [Fin.append_left]⟩
        | right j =>
          apply Submodule.subset_span
          left
          exact ⟨(τ.symm j).1, by simp [Fin.append_right]⟩
  · rw [Cd.dim]
    congr 1
    omega
  · refine ⟨fun _ => 1, ?_, fun b hb => nonneg_orthant_absorb r' b hb, ?_⟩
    · rw [AddSubmonoid.mem_nonneg]
      intro i
      simp
    · show _ = _root_.Desingularization.LogRegularModels.radical R
        {((∏ j, (Cd.e (σ.symm j).1) ^ ((fun _ => (1 : ℤ)) j) : Kˣ) : K)}
      rw [hprod, hrad]
  · intro b
    rw [AddSubmonoid.mem_nonneg]
    exact Iff.rfl
  · ext x
    simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨l, rfl⟩)
      · exact Or.inl ⟨_, rfl⟩
      · induction l using Fin.addCases with
        | left l => exact Or.inr ⟨l, by simp [Fin.append_left]⟩
        | right j => exact Or.inl ⟨(τ.symm j).1, by simp [Fin.append_right]⟩
    · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · by_cases hi : a i = 0
        · exact Or.inr ⟨Fin.natAdd Cd.c (τ ⟨i, hi⟩), by simp [Fin.append_right]⟩
        · exact Or.inl ⟨σ ⟨i, hi⟩, by simp⟩
      · exact Or.inr ⟨Fin.castAdd c₀ l, by simp [Fin.append_left]⟩

theorem permissible_of_principal_boundary {X : _root_.Desingularization.LogRegularModels.Model k K} {π D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D)
    (hpr : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D R) (hO : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π D) (hC : IsPermissibleCenter X π C) : IsPermissibleCenter X D C := by
  classical
  obtain ⟨hreg, hCp⟩ := hC
  refine ⟨hreg, fun R hR h1 => ?_⟩
  obtain ⟨Cd, hsnc, S, T, hCR⟩ := hCp R hR h1
  obtain ⟨g, hg⟩ := hpr R hR
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX.is_variety
  have hR' : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXs ▸ hR
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hR'
  have hA := hs A hAs
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hAs
  have hAR : A ≤ R := by
    obtain ⟨p, -, hp⟩ := hRA
    rw [hp]
    intro x hx
    exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hess : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R :=
    ⟨A, hA.1, hA.2.1, hRA⟩
  obtain ⟨S0, -, hS0A, ⟨f, hfS, hf0⟩, hDS⟩ := hD A hA hAX
  have hDR := hDS R hRA
  have hgR : g ∈ R := by
    have hgD : g ∈ D R := by
      rw [hg]
      simpa using mul_mem_span_singleton (p := g) R.one_mem
    rw [hDR] at hgD
    have hsub : ∀ x ∈ Submodule.span R S0, x ∈ R := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hAR (hS0A hy)
      | zero => exact R.zero_mem
      | add y z _ _ hy hz => exact R.add_mem hy hz
      | smul t y _ hy => exact R.mul_mem t.2 hy
    exact hsub g hgD
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R {(0 : K)} := by
      rw [← hg, hDR]
      exact Submodule.subset_span hfS
    change f ∈ ((Submodule.span R ({0} : Set K) : Submodule R K) : Set K) at hf
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hf
    obtain ⟨t, ht⟩ := hf
    exact hf0 (by rw [← ht, smul_zero])
  have hgπ := boundary_subset_radical_generator hX.is_variety hX.is_ideal hD hO hR hg
  obtain ⟨C', hsnc', hrange⟩ := exists_logCoord_of_principal_boundary Cd hsnc hess hg hgR hg0 hgπ
  refine ⟨C', hsnc', Finset.univ.filter (fun j => ((C'.e j : Kˣ) : K) ∈
      (fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r)) ∪ Cd.y '' (T : Set (Fin Cd.c))),
    Finset.univ.filter (fun j => C'.y j ∈
      (fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r)) ∪ Cd.y '' (T : Set (Fin Cd.c))), ?_⟩
  rw [hCR]
  congr 1
  ext x
  constructor
  · intro hx
    have hx' : x ∈ Set.range (fun i => ((C'.e i : Kˣ) : K)) ∪ Set.range C'.y := by
      rw [hrange]
      rcases hx with ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨l, rfl⟩
    rcases hx' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨j, by simpa using hx, rfl⟩
    · exact Or.inr ⟨j, by simpa using hx, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2

end Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange
