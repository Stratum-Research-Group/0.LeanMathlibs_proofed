import Desingularization.WeakFactorization.LogChartChanges.BlowupByLogCoordinate
import Desingularization.Statements
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials Desingularization.SemistableReduction.Cubes
universe u

theorem logCoordinates_mem_nonUnits {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) (i : Fin C.r) : ((C.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  have hmem : Pi.single i 1 ∈ C.Q := (hC _).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  have hprod : ((∏ j, C.e j ^ (Pi.single i (1 : ℤ) : Fin C.r → ℤ) j : Kˣ) : K) = ((C.e i : Kˣ) : K) := by
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, hj]
    · simp
  rw [C.maxl]
  apply Submodule.subset_span
  left
  exact ⟨Pi.single i 1, hmem, fun h => by simpa using congrFun h i, hprod.symm⟩

theorem eq_none_of_eq_mul_unit {k K : Type u} [Field k] [Field K] [Algebra k K] {R' : Subalgebra k K} {πT : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R' πT) (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) {g u : K} (o : Option (Fin C.r)) (hg : g ≠ 0) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' u)
    (h : g = g * u * (match o with | none => 1 | some i' => ((C.e i' : Kˣ) : K))) : o = none := by
  cases o with
  | none => rfl
  | some i' =>
    exfalso
    simp only at h
    have h1 : u * ((C.e i' : Kˣ) : K) = 1 := by
      have := h.symm
      rw [mul_assoc] at this
      exact (mul_right_eq_self₀.mp this).resolve_right hg
    have hmem := logCoordinates_mem_nonUnits C hC i'
    obtain ⟨hR, hnot⟩ := hmem
    apply hnot
    obtain ⟨huR, hu0, huinv⟩ := hu
    refine ⟨hR, Units.ne_zero _, ?_⟩
    have : ((C.e i' : Kˣ) : K)⁻¹ = u := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right h1]
    rw [this]; exact huR

private def orthant (n : ℕ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' ha hb i := add_nonneg (ha i) (hb i)
  zero_mem' _ := le_refl 0

private theorem single_mem_orthant {n : ℕ} (j : Fin n) : (Pi.single j 1 : Fin n → ℤ) ∈ orthant n := by
  intro i
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_apply, h]

private theorem orthant_eq_closure (n : ℕ) :
    orthant n = AddSubmonoid.closure (Set.range fun i : Fin n => (Pi.single i 1 : Fin n → ℤ)) := by
  apply le_antisymm
  · intro a ha
    have h : a = ∑ i, (a i).toNat • (Pi.single i 1 : Fin n → ℤ) := by
      funext j
      have hj : 0 ≤ a j := ha j
      simp [Finset.sum_apply, Pi.single_apply, hj]
    rw [h]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  · rw [AddSubmonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact single_mem_orthant i

private theorem orthant_fg (n : ℕ) : (orthant n).FG := by
  exact (AddSubmonoid.fg_iff _).2 ⟨_, (orthant_eq_closure n).symm, Set.finite_range _⟩

private theorem closure_orthant (n : ℕ) : AddSubgroup.closure (orthant n : Set (Fin n → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have h : a = (fun i => max (a i) 0) - (fun i => max (-a i) 0) := by
    funext i
    simp only [Pi.sub_apply]
    omega
  rw [h]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure fun i => le_max_right _ _)
    (AddSubgroup.subset_closure fun i => le_max_right _ _)

private theorem orthant_saturated (n : ℕ) :
    ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ orthant n → a ∈ orthant n := by
  intro a m hm ha i
  have h := ha i
  simp only [Pi.smul_apply, nsmul_eq_mul] at h
  by_contra hc
  have : (m : ℤ) * a i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hm) (not_le.mp hc)
  linarith

private theorem laurentMonomial_snoc {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (v : Kˣ)
    (a : Fin (r + 1) → ℤ) :
    LogCharts.laurentMonomial (Fin.snoc (α := fun _ => Kˣ) e v) a
      = LogCharts.laurentMonomial e (Fin.init a) * (v : K) ^ a (Fin.last r) := by
  unfold LogCharts.laurentMonomial
  rw [Fin.prod_univ_castSucc]
  simp [Fin.init, Units.val_mul, Units.val_zpow_eq_zpow_val]

private theorem laurentMonomial_zero {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) :
    LogCharts.laurentMonomial e 0 = 1 := by
  unfold LogCharts.laurentMonomial
  simp

private theorem isEtaleLogChart_free_as_log {k K : Type u} [Field k] [Field K] [Algebra k K]
    {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin (c + 1) → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hL : LogCharts.IsEtaleLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i) (t0 : Fin (c + 1)) (hy0 : y t0 ≠ 0) :
    LogCharts.IsEtaleLogChart
      (Desingularization.SemistableReduction.Cubes.principalIdeal (k := k)
        (LogCharts.laurentMonomial (Fin.snoc (α := fun _ => Kˣ) e (Units.mk0 (y t0) hy0)) (Fin.snoc (α := fun _ => ℤ) a₀ 1)))
      A (Fin.snoc (α := fun _ => Kˣ) e (Units.mk0 (y t0) hy0)) (orthant (r + 1)) (fun s => y (t0.succAbove s)) W
      (Fin.snoc (α := fun _ => ℤ) a₀ 1) := by
  obtain ⟨hA, -, -, -, ⟨hle, het⟩, hLI, ha₀, hdom, -⟩ := hL
  set e' : Fin (r + 1) → Kˣ := Fin.snoc (α := fun _ => Kˣ) e (Units.mk0 (y t0) hy0) with he'
  have hlm : ∀ a : Fin (r + 1) → ℤ,
      LogCharts.laurentMonomial e' a = LogCharts.laurentMonomial e (Fin.init a) * y t0 ^ a (Fin.last r) := fun a => by
    rw [he', laurentMonomial_snoc]; rfl
  have hmono : LogCharts.monomialSubalgebra (k := k) e' (orthant (r + 1)) (fun s => y (t0.succAbove s)) W
      = LogCharts.monomialSubalgebra (k := k) e Q y W := by
    unfold LogCharts.monomialSubalgebra
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x ((⟨a, ha, rfl⟩ | ⟨s, rfl⟩) | ⟨j, rfl⟩)
      · rw [hlm]
        have hinit : Fin.init a ∈ Q := (hQ _).2 fun i => ha _
        have hlast : 0 ≤ a (Fin.last r) := ha _
        rw [← Int.toNat_of_nonneg hlast, zpow_natCast]
        apply Subalgebra.mul_mem
        · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hinit, rfl⟩))
        · apply Subalgebra.pow_mem
          exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨t0, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨t0.succAbove s, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    · apply Algebra.adjoin_le
      rintro x ((⟨a, ha, rfl⟩ | ⟨t, rfl⟩) | ⟨j, rfl⟩)
      · have hmem : Fin.snoc (α := fun _ => ℤ) a 0 ∈ orthant (r + 1) := fun i => by
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simpa using (hQ a).1 ha i
        have h : LogCharts.laurentMonomial e a = LogCharts.laurentMonomial e' (Fin.snoc (α := fun _ => ℤ) a 0) := by
          rw [hlm]; simp [Fin.init_snoc]
        rw [h]
        exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hmem, rfl⟩))
      · rcases eq_or_ne t t0 with rfl | ht
        · have h : y t = LogCharts.laurentMonomial e' (Pi.single (Fin.last r) 1) := by
            rw [hlm]
            have h0 : Fin.init (Pi.single (Fin.last r) (1 : ℤ) : Fin (r + 1) → ℤ) = 0 := by
              funext i; simp [Fin.init, Pi.single_apply, Fin.castSucc_ne_last]
            rw [h0, laurentMonomial_zero]
            simp
          rw [h]
          exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, single_mem_orthant _, rfl⟩))
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq ht
          exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨s, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  have hLI' : LogCharts.MonomialsLinearIndependent (k := k) e' (orthant (r + 1)) (fun s => y (t0.succAbove s)) W := by
    unfold LogCharts.MonomialsLinearIndependent at hLI ⊢
    let φ : (orthant (r + 1)) × ((Fin c ⊕ Fin d) →₀ ℕ) → Q × ((Fin (c + 1) ⊕ Fin d) →₀ ℕ) := fun t =>
      (⟨Fin.init (t.1 : Fin (r + 1) → ℤ), (hQ _).2 fun i => t.1.2 _⟩,
        Finsupp.mapDomain (Sum.map t0.succAbove id) t.2
          + Finsupp.single (Sum.inl t0) ((t.1 : Fin (r + 1) → ℤ) (Fin.last r)).toNat)
    have hnot : ∀ m : (Fin c ⊕ Fin d) →₀ ℕ,
        Finsupp.mapDomain (Sum.map t0.succAbove id) m (Sum.inl t0) = 0 := by
      intro m
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, hi⟩
      cases i with
      | inl s => exact Fin.succAbove_ne t0 s (Sum.inl.inj hi)
      | inr j => cases hi
    have hφ : Function.Injective φ := by
      rintro ⟨⟨a, ha⟩, m⟩ ⟨⟨b, hb⟩, m'⟩ h
      simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have h3 : (a (Fin.last r)).toNat = (b (Fin.last r)).toNat := by
        have := congrArg (fun f => f (Sum.inl t0)) h2
        simpa [hnot] using this
      have hab : a = b := by
        funext i
        induction i using Fin.lastCases with
        | last => have := ha (Fin.last r); have := hb (Fin.last r); omega
        | cast i => exact congrFun h1 i
      subst hab
      have h4 : Finsupp.mapDomain (Sum.map t0.succAbove id) m
          = Finsupp.mapDomain (Sum.map t0.succAbove id) m' := add_right_cancel h2
      have hm : m = m' := Finsupp.mapDomain_injective
        (Sum.map_injective.2 ⟨Fin.succAbove_right_injective, Function.injective_id⟩) h4
      subst hm; rfl
    have hcomp := hLI.comp φ hφ
    convert hcomp using 1
    funext t
    obtain ⟨⟨a, ha⟩, m⟩ := t
    simp only [Function.comp, φ]
    rw [hlm, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun x n => Sum.elim y W x ^ n) (pow_zero _)]
    have hlast : 0 ≤ a (Fin.last r) := ha _
    have hz : y t0 ^ a (Fin.last r) = y t0 ^ (a (Fin.last r)).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hlast]
    rw [hz]
    have hp : (m.prod fun i n => Sum.elim (fun s => y (t0.succAbove s)) W i ^ n)
        = m.prod fun i n => Sum.elim y W (Sum.map t0.succAbove id i) ^ n := by
      apply Finsupp.prod_congr
      intro i _
      cases i <;> rfl
    rw [hp]
    simp only [Sum.elim_inl]
    ring
  have hpos : ∀ j, 1 ≤ a₀ j := by
    intro j
    obtain ⟨n, hn⟩ := hdom _ ((hQ _).2 (single_mem_orthant j))
    have h1 := (hQ _).1 hn j
    have h2 := (hQ _).1 ha₀ j
    simp at h1
    have : (0 : ℤ) ≤ n := by positivity
    nlinarith
  have hpos' : ∀ i, 1 ≤ (Fin.snoc (α := fun _ => ℤ) a₀ 1 : Fin (r + 1) → ℤ) i := fun i => by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hpos i
  refine ⟨hA, orthant_fg _, orthant_saturated _, closure_orthant _, ?_, hLI', fun i => by linarith [hpos' i], ?_, ?_⟩
  · rw [hmono]; exact ⟨hle, het⟩
  · intro a ha
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, a i ≤ N := ⟨∑ i, (a i).toNat, fun i => by
      have h1 : (a i).toNat ≤ ∑ j, (a j).toNat :=
        Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : a i = ((a i).toNat : ℤ) := (Int.toNat_of_nonneg (ha i)).symm
      rw [h2]; exact_mod_cast h1⟩
    refine ⟨N, fun i => ?_⟩
    have h1 := hpos' i
    have h2 := hN i
    have h0 : (0 : ℤ) ≤ N := by positivity
    simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    nlinarith
  · intro R _
    have hspan : ∀ f : K, _root_.Desingularization.LogRegularModels.spanIn R
        (_root_.Desingularization.LogRegularModels.spanIn R {f})
        = _root_.Desingularization.LogRegularModels.spanIn R {f} := fun f => by
      unfold _root_.Desingularization.LogRegularModels.spanIn
      rw [Submodule.span_eq]
    show _root_.Desingularization.LogRegularModels.radical R
      (_root_.Desingularization.LogRegularModels.spanIn R {_}) = _
    unfold _root_.Desingularization.LogRegularModels.radical
    rw [hspan]

theorem coordinate_change_of_blowup_by_free_coordinate (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {A R R' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (S : Finset (Fin r)) (T : Finset (Fin c)) (t0 : Fin c) (ht0 : t0 ∈ T) (hy0 : y t0 ≠ 0)
    (he : ∀ i, (e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hy : ∀ t, y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (hR'D : R' ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / y t0) ''
          ((fun i => (e i : K)) '' (S : Set (Fin r)) ∪ y '' (T : Set (Fin c)))))))
    {πT : Set K} (hrad : _root_.Desingularization.LogRegularModels.radical R' πT = _root_.Desingularization.LogRegularModels.radical R' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀ * y t0}) :
    HasBlowupChartCoordinates R' πT (fun i => (e i : K)) y S T (y t0) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := t0.pos; omega⟩
  have hL' := isEtaleLogChart_free_as_log hL hQ t0 hy0
  set e' : Fin (r + 1) → Kˣ := Fin.snoc (α := fun _ => Kˣ) e (Units.mk0 (y t0) hy0) with he'
  set y' : Fin c' → K := fun s => y (t0.succAbove s) with hy'
  set a₀' : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) a₀ 1 with ha₀'
  have hlast : ((e' (Fin.last r) : Kˣ) : K) = y t0 := by simp [he']
  have hcast : ∀ i, ((e' (Fin.castSucc i) : Kˣ) : K) = (e i : K) := fun i => by simp [he']
  set S' : Finset (Fin (r + 1)) := insert (Fin.last r) (S.map Fin.castSuccEmb) with hS'
  set T' : Finset (Fin c') := Finset.univ.filter fun s => t0.succAbove s ∈ T with hT'
  have hlS : Fin.last r ∈ S' := Finset.mem_insert_self _ _
  have hmemS : ∀ i, Fin.castSucc i ∈ S' ↔ i ∈ S := by
    intro i
    simp [hS', Fin.castSucc_ne_last]
  have hmemT : ∀ s, s ∈ T' ↔ t0.succAbove s ∈ T := by
    intro s
    simp [hT']
  have he'' : ∀ i, ((e' i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [hlast]; exact hy t0
    | cast i => rw [hcast]; exact he i
  have hset : (fun i => ((e' i : Kˣ) : K)) '' (S' : Set (Fin (r + 1))) ∪ y' '' (T' : Set (Fin c'))
      = (fun i => (e i : K)) '' (S : Set (Fin r)) ∪ y '' (T : Set (Fin (c' + 1))) := by
    ext x
    simp only [Set.mem_union, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨s, hs, rfl⟩)
      · induction j using Fin.lastCases with
        | last => exact Or.inr ⟨t0, ht0, hlast.symm⟩
        | cast i => exact Or.inl ⟨i, (hmemS i).1 hj, (hcast i).symm⟩
      · exact Or.inr ⟨_, (hmemT s).1 hs, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Or.inl ⟨_, (hmemS i).2 hi, hcast i⟩
      · rcases eq_or_ne t t0 with rfl | htt
        · exact Or.inl ⟨Fin.last r, hlS, hlast⟩
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq htt
          exact Or.inr ⟨s, (hmemT s).2 ht, rfl⟩
  have hR'D' : R' ∈ _root_.Desingularization.LogRegularModels.spec
      (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((A : Set K) ∪
        (fun f => f / ((e' (Fin.last r) : Kˣ) : K)) ''
          ((fun i => ((e' i : Kˣ) : K)) '' (S' : Set (Fin (r + 1))) ∪ y' '' (T' : Set (Fin c')))))) := by
    rw [hset, hlast]; exact hR'D
  have hrad' : _root_.Desingularization.LogRegularModels.radical R' πT
      = _root_.Desingularization.LogRegularModels.radical R'
        {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' a₀'} := by
    rw [hrad, he', ha₀', laurentMonomial_snoc]
    simp [Fin.init_snoc]
  have key := coordinate_change_of_blowup_by_log_coordinate k hL' (fun _ => Iff.rfl) S' T' (Fin.last r) hlS
    he'' hdom hR'D' hrad'
  unfold HasBlowupChartCoordinates at key ⊢
  obtain ⟨Cd, i₀, ζ, fe', fy', ue', uy', hsnc, hζ, hg, hue, huy, hE, hY, hS, hYl, hcov, hfe0, hfy0,
    hie, hiy, hdis⟩ := key
  have hfe_last : fe' (Fin.last r) = none := by
    have h := hE (Fin.last r)
    rw [if_pos hlS] at h
    simp only [hlast] at h
    exact eq_none_of_eq_mul_unit Cd hsnc _ hy0 (hue _) h
  refine ⟨Cd, i₀, ζ, fun i => fe' (Fin.castSucc i),
    Fin.insertNth (α := fun _ => Option (Fin Cd.r ⊕ Fin Cd.c)) t0 none fy',
    fun i => ue' (Fin.castSucc i), Fin.insertNth (α := fun _ => K) t0 1 uy',
    hsnc, hζ, ?_, fun i => hue _, ?_, ?_, ?_, ?_, ?_, ?_, fun i => hfe0 _, ?_, ?_, ?_, ?_⟩
  · rw [← hlast]; exact hg
  · intro t
    rcases eq_or_ne t t0 with rfl | ht
    · simp only [Fin.insertNth_apply_same]
      exact isUnitIn_one R'
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq ht
      simp only [Fin.insertNth_apply_succAbove]
      exact huy s
  · intro i
    have h := hE (Fin.castSucc i)
    simp only [hcast, hlast, hmemS] at h
    exact h
  · intro t
    rcases eq_or_ne t t0 with rfl | ht
    · simp [ht0]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq ht
      have h := hY s
      simp only [hmemT, hlast] at h
      simpa only [Fin.insertNth_apply_succAbove] using h
  · intro i hi
    exact hS _ (by rw [hmemS]; exact hi)
  · intro t i'
    rcases eq_or_ne t t0 with rfl | ht
    · simp
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq ht
      simpa only [Fin.insertNth_apply_succAbove] using hYl s i'
  · intro i'
    rcases hcov i' with h | ⟨j, hj⟩
    · exact Or.inl h
    · right
      induction j using Fin.lastCases with
      | last => rw [hfe_last] at hj; cases hj
      | cast i => exact ⟨i, hj⟩
  · intro t
    rcases eq_or_ne t t0 with rfl | ht
    · simp
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq ht
      simpa only [Fin.insertNth_apply_succAbove] using hfy0 s
  · intro i j h hn
    exact Fin.castSucc_injective _ (hie _ _ h hn)
  · intro t s h hn
    rcases eq_or_ne t t0 with rfl | ht
    · simp at hn
    · obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq ht
      rcases eq_or_ne s t0 with rfl | hs
      · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h hn
        exact absurd h hn
      · obtain ⟨s', rfl⟩ := Fin.exists_succAbove_eq hs
        simp only [Fin.insertNth_apply_succAbove] at h hn
        rw [hiy _ _ h hn]
  · intro i t i' hi
    rcases eq_or_ne t t0 with rfl | ht
    · simp
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq ht
      simpa only [Fin.insertNth_apply_succAbove] using hdis _ s i' hi
end Desingularization.WeakFactorization.LogChartChanges
