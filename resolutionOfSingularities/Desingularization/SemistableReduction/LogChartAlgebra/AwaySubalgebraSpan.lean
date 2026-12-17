import Desingularization.SemistableReduction.LogChartAlgebra.LogChartResidueField
import Desingularization.SemistableReduction.LogChartAlgebra.ExponentProjection
import Desingularization.SemistableReduction.LogChartAlgebra.LogCoordinatesAtPrime
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialSpans
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem add_mem_spanIn {R : Subalgebra k K} {T : Set K} {x z : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) (hz : z ∈ Desingularization.LogRegularModels.spanIn R T) :
    x + z ∈ Desingularization.LogRegularModels.spanIn R T := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at *; exact add_mem hx hz

theorem sub_mem_spanIn {R : Subalgebra k K} {T : Set K} {x z : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) (hz : z ∈ Desingularization.LogRegularModels.spanIn R T) :
    x - z ∈ Desingularization.LogRegularModels.spanIn R T := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at *; exact sub_mem hx hz

theorem zero_mem_spanIn (R : Subalgebra k K) (T : Set K) : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R T := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]; exact zero_mem _

theorem smul_mem_spanIn {R : Subalgebra k K} {T : Set K} (a : k) {x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) :
    a • x ∈ Desingularization.LogRegularModels.spanIn R T := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at *; exact Submodule.smul_of_tower_mem _ a hx

theorem spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') {x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) :
    x ∈ Desingularization.LogRegularModels.spanIn R T' := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at *; exact Submodule.span_mono h hx

def awaySubalgebra (L : Subalgebra k K) {u : K} (hu : u ∈ L) : Subalgebra k K where
  carrier := {x | ∃ n : ℕ, u ^ n * x ∈ L}
  mul_mem' := by
    rintro x z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : u ^ (n + m) * (x * z) = (u ^ n * x) * (u ^ m * z) := by ring
    rw [this]; exact L.mul_mem hn hm
  one_mem' := ⟨0, by simpa using L.one_mem⟩
  add_mem' := by
    rintro x z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : u ^ (n + m) * (x + z) = u ^ m * (u ^ n * x) + u ^ n * (u ^ m * z) := by ring
    rw [this]; exact L.add_mem (L.mul_mem (L.pow_mem hu m) hn) (L.mul_mem (L.pow_mem hu n) hm)
  zero_mem' := ⟨0, by simpa using L.zero_mem⟩
  algebraMap_mem' c := ⟨0, by simpa using L.algebraMap_mem c⟩

theorem le_awaySubalgebra (L : Subalgebra k K) {u : K} (hu : u ∈ L) : L ≤ awaySubalgebra L hu :=
  fun x hx => ⟨0, by simpa using hx⟩

theorem zpow_mem_of_inv_mem (M : Subalgebra k K) {x : K} (h1 : x ∈ M) (h2 : x⁻¹ ∈ M) (n : ℤ) : x ^ n ∈ M := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem h1 n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem h2 _

theorem laurentMonomial_sum_zsmul_mem {r s : ℕ} (e : Fin r → Kˣ) (g : Fin s → Fin r → ℤ) (M : Subalgebra k K)
    (hM : ∀ l, laurentMonomial e (g l) ∈ M ∧ (laurentMonomial e (g l))⁻¹ ∈ M) (m : Fin s → ℤ) :
    laurentMonomial e (∑ l, m l • g l) ∈ M := by
  rw [← LogCoordinates.laurentMonomial_prod_zpow]
  unfold laurentMonomial
  rw [Units.coe_prod]
  refine Subalgebra.prod_mem _ fun j _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  have h := hM j
  unfold laurentMonomial at h
  exact zpow_mem_of_inv_mem M h.1 h.2 (m j)
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d s : ℕ}
variable {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExponentProjection

theorem sub_exponentProjection_mem_spanIn_and_mem (hL : LinearIndependent k (monomialFamily e Q y W)) {R : Subalgebra k K} (hPR : monomialSubalgebra (k := k) e Q y W ≤ R)
    (M : Subalgebra k K) (hM : ∀ t : Q × ((Fin c ⊕ Fin d) →₀ ℕ), Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e (t.1 : Fin r → ℤ)) →
      monomialFamily e Q y W t ∈ M) {z : K} (hz : z ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    z - exponentProjection hL {a | IsUnitIn R (laurentMonomial e a)} z ∈
        Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ Q, ¬ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) ∧ f = laurentMonomial e a} ∧
      exponentProjection hL {a | IsUnitIn R (laurentMonomial e a)} z ∈ M := by
  induction hz using Submodule.span_induction with
  | mem x hm =>
    obtain ⟨t, rfl⟩ := hm
    by_cases ht : (t.1 : Fin r → ℤ) ∈ {a | IsUnitIn R (laurentMonomial e a)}
    · rw [exponentProjection_monomialFamily_of_mem hL _ t ht, sub_self]
      exact ⟨zero_mem_spanIn _ _, hM t ht⟩
    · rw [exponentProjection_monomialFamily_of_not_mem hL _ t ht, sub_zero]
      refine ⟨?_, M.zero_mem⟩
      have h1 : monomialFamily e Q y W t = (t.2.prod fun i n => Sum.elim y W i ^ n) * laurentMonomial e (t.1 : Fin r → ℤ) := by
        rw [monomialFamily, mul_comm]
      rw [h1]
      exact LogCoordinates.mul_mem_spanIn (hPR (prod_pow_coord_mem_monomialSubalgebra k e Q y W t.2)) ⟨t.1, t.1.2, ht, rfl⟩
  | zero =>
    rw [exponentProjection_zero, sub_zero]; exact ⟨zero_mem_spanIn _ _, M.zero_mem⟩
  | add x z hx hz ihx ihz =>
    rw [exponentProjection_add hL _ hx hz]
    refine ⟨?_, M.add_mem ihx.2 ihz.2⟩
    have : x + z - (exponentProjection hL {a | IsUnitIn R (laurentMonomial e a)} x + exponentProjection hL {a | IsUnitIn R (laurentMonomial e a)} z) =
      (x - exponentProjection hL {a | IsUnitIn R (laurentMonomial e a)} x) + (z - exponentProjection hL {a | IsUnitIn R (laurentMonomial e a)} z) := by ring
    rw [this]; exact add_mem_spanIn ihx.1 ihz.1
  | smul a x hx ih =>
    rw [exponentProjection_smul hL _ a hx, ← smul_sub]
    exact ⟨smul_mem_spanIn a ih.1, Subalgebra.smul_mem _ ih.2 a⟩

theorem mem_spanIn_nonUnits_monomials_of_mem_nonUnits (hL : LinearIndependent k (monomialFamily e Q y W)) {R : Subalgebra k K} (hPR : monomialSubalgebra (k := k) e Q y W ≤ R)
    (hloc : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) = Desingularization.LogRegularModels.nonUnits R) (g : Fin s → Fin r → ℤ) (hg : ∀ l, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e (g l)))
    (hgen : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) → ∃ m : Fin s → ℤ, a = ∑ l, m l • g l)
    {z : K} (hz : z ∈ monomialSubalgebra (k := k) e Q y W) (hzN : z ∈ Desingularization.LogRegularModels.nonUnits R) :
    z ∈ Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ Q, ¬ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) ∧ f = laurentMonomial e a} ∪
      {x | x ∈ Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W) ∧
        x ∈ Desingularization.LogRegularModels.nonUnits R}) := by
  set L := Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W) with hLdef
  set u : K := ∏ l, laurentMonomial e (g l) with hudef
  have hgL : ∀ l, laurentMonomial e (g l) ∈ L := fun l => Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩))
  have huL : u ∈ L := Subalgebra.prod_mem _ fun l _ => hgL l
  set M := awaySubalgebra L huL
  have hLM := le_awaySubalgebra L huL
  have hMg : ∀ l, laurentMonomial e (g l) ∈ M ∧ (laurentMonomial e (g l))⁻¹ ∈ M := by
    intro l
    refine ⟨hLM (hgL l), 1, ?_⟩
    have h0 := FaceProjection.laurentMonomial_ne_zero e (g l)
    rw [pow_one, hudef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), mul_comm (laurentMonomial e (g l)), mul_assoc,
      mul_inv_cancel₀ h0, mul_one]
    exact Subalgebra.prod_mem _ fun l' _ => hgL l'
  have hfam : ∀ t : Q × ((Fin c ⊕ Fin d) →₀ ℕ), Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e (t.1 : Fin r → ℤ)) → monomialFamily e Q y W t ∈ M := by
    intro t ht
    obtain ⟨m, hm⟩ := hgen _ t.1.2 ht
    refine M.mul_mem (by rw [hm]; exact laurentMonomial_sum_zsmul_mem e g M hMg m) ?_
    refine Subalgebra.prod_mem _ fun i _ => pow_mem ?_ _
    cases i with
    | inl j => exact hLM (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
    | inr j => exact hLM (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  obtain ⟨h1, ⟨n, hn⟩⟩ := sub_exponentProjection_mem_spanIn_and_mem hL hPR M hfam (mem_span_monomialFamily_of_mem k e Q y W hz)
  set pz := exponentProjection hL {a | IsUnitIn R (laurentMonomial e a)} z
  have hT1 : {f | ∃ a ∈ Q, ¬ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) ∧ f = laurentMonomial e a} ⊆ Desingularization.LogRegularModels.nonUnits R := by
    rintro _ ⟨a, ha, hna, rfl⟩
    exact ⟨hPR (laurentMonomial_mem_monomialSubalgebra k e Q y W ha), hna⟩
  have hd : z - pz ∈ Desingularization.LogRegularModels.nonUnits R := by rw [← hloc]; exact spanIn_mono hT1 h1
  have hpz : pz ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [← hloc]
    have : pz = z - (z - pz) := by ring
    rw [this]; rw [← hloc] at hd hzN
    exact sub_mem_spanIn hzN hd
  have huR : u ∈ R := Subalgebra.prod_mem _ fun l _ => (hg l).1
  have huiR : u⁻¹ ∈ R := by
    rw [hudef, ← Finset.prod_inv_distrib]; exact Subalgebra.prod_mem _ fun l _ => (hg l).2.2
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => FaceProjection.laurentMonomial_ne_zero e (g l)
  have hw : u ^ n * pz ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [← hloc]
    exact LogCoordinates.mul_mem_spanIn (R.pow_mem huR n) hpz
  have hzsplit : z = (z - pz) + (u⁻¹) ^ n * (u ^ n * pz) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]; ring
  rw [hzsplit]
  exact add_mem_spanIn (spanIn_mono Set.subset_union_left h1)
    (LogCoordinates.mul_mem_spanIn (R.pow_mem huiR n) (Or.inr ⟨hn, hw⟩))
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialSpans
