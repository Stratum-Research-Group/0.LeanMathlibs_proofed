import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LocalStructureOfLogBlowups
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogCoordinateReparametrization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogTranslationSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.TaylorCoeffSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem toFun_zero (w : GlobalPrincipalization.SeminormPoint vk K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 fun h => h.2.1 rfl

theorem span_mono {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ T) : span R S ⊆ span R T :=
  fun _ hx => Submodule.span_mono h hx

theorem toFun_mul_le_of_mem_span (w : GlobalPrincipalization.SeminormPoint vk K) {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {T : Set K} (hT : T ⊆ R) {a c : ℝ}
    (ha : 0 ≤ a) (hc0 : 0 ≤ c) (h : ∀ t ∈ T, w.v t * a ≤ c) : ∀ y ∈ span R T, w.v y * a ≤ c := by
  intro y hy
  change y ∈ Submodule.span R T at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [toFun_zero, zero_mul]; exact hc0
  | add x y hx hy ihx ihy =>
    have hxR : x ∈ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.span_subset_of_subset hT hx
    have hyR : y ∈ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.span_subset_of_subset hT hy
    have h1 := w.add x (hc.1 hxR) y (hc.1 hyR)
    calc w.v (x + y) * a ≤ max (w.v x) (w.v y) * a := mul_le_mul_of_nonneg_right h1 ha
      _ = max (w.v x * a) (w.v y * a) := max_mul_of_nonneg _ _ ha
      _ ≤ c := max_le ihx ihy
  | smul b x hx ih =>
    have hxR : x ∈ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.span_subset_of_subset hT hx
    have e : b • x = (b : K) * x := by simp [Algebra.smul_def]
    rw [e, w.mul _ (hc.1 b.2) _ (hc.1 hxR)]
    have hb := (hc.2 b b.2).1
    have hx0 : 0 ≤ w.v x * a := mul_nonneg (w.nonneg x) ha
    calc w.v b * w.v x * a = w.v b * (w.v x * a) := by ring
      _ ≤ 1 * (w.v x * a) := mul_le_mul_of_nonneg_right hb hx0
      _ ≤ c := by rw [one_mul]; exact ih

abbrev SpanFG (R : Subalgebra vk.integer K) (E : Set K) : Prop := ∃ T' : Set K, T'.Finite ∧ span R T' = span R E

theorem exists_finite_subset_span_eq (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} {E : Set K} (hN : SpanFG R E) (hE : E ⊆ R)
    (h0 : (0 : K) ∈ E) : ∃ T ⊆ E, T.Finite ∧ T.Nonempty ∧ span R T = span R E := by
  obtain ⟨T, hTE, hTf, hTs⟩ := hB.fin_span hN hE
  refine ⟨insert 0 T, Set.insert_subset h0 hTE, hTf.insert 0, Set.insert_nonempty _ _, ?_⟩
  apply Set.Subset.antisymm (span_mono (Set.insert_subset h0 hTE))
  rw [← hTs]; exact span_mono (Set.subset_insert _ _)

theorem exists_mem_forall_mem_span_toFun_le (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (w : GlobalPrincipalization.SeminormPoint vk K) (hc : w.HasCenter R)
    {E : Set K} (hN : SpanFG R E) (hE : E ⊆ R) (h0 : (0 : K) ∈ E) : ∃ x ∈ E, ∀ y ∈ span R E, w.v y ≤ w.v x := by
  obtain ⟨T, hTE, hTf, hTn, hTs⟩ := exists_finite_subset_span_eq hB hN hE h0
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image T w.v hTf hTn
  refine ⟨x, hTE hx, fun y hy => ?_⟩
  rw [← hTs] at hy
  have := toFun_mul_le_of_mem_span w hc (hTE.trans hE) zero_le_one (w.nonneg x) (fun t ht => by rw [mul_one]; exact hmax t ht) y hy
  rwa [mul_one] at this

theorem exists_forall_span_subset_span (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} {E : ℕ → Set K} (hN : SpanFG R (⋃ n, E n))
    (hmono : ∀ n m, n ≤ m → E n ⊆ E m) (hE : ∀ n, E n ⊆ R) :
    ∃ D, ∀ m, span R (E m) ⊆ span R (E D) := by
  obtain ⟨T, hTE, hTf, hTs⟩ := hB.fin_span (S := ⋃ n, E n) hN (Set.iUnion_subset hE)
  have hex : ∀ t ∈ T, ∃ n, t ∈ E n := fun t ht => Set.mem_iUnion.mp (hTE ht)
  choose! nf hnf using hex
  obtain ⟨D, hD⟩ := (hTf.image nf).bddAbove
  refine ⟨D, fun m => ?_⟩
  have h1 : span R (E m) ⊆ span R (⋃ n, E n) := span_mono (Set.subset_iUnion E m)
  rw [← hTs] at h1
  exact h1.trans (span_mono fun t ht => hmono _ _ (hD ⟨t, ht, rfl⟩) (hnf t ht))

theorem exists_mem_forall_mem_span_toFun_mul_pow_le (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (w : GlobalPrincipalization.SeminormPoint vk K) (hc : w.HasCenter R)
    {E : ℕ → Set K} (hN : SpanFG R (⋃ n, E n)) (hNn : ∀ n, SpanFG R (E n)) (hmono : ∀ n m, n ≤ m → E n ⊆ E m) (hE : ∀ n, E n ⊆ R) (h0 : ∀ n, (0 : K) ∈ E n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ m, ∃ x ∈ E m, ∀ m', ∀ y ∈ span R (E m'), w.v y * r ^ m' ≤ w.v x * r ^ m := by
  obtain ⟨D, hD⟩ := exists_forall_span_subset_span hB hN hmono hE
  have hex : ∀ m, ∃ T ⊆ E m, T.Finite ∧ T.Nonempty ∧ span R T = span R (E m) :=
    fun m => exists_finite_subset_span_eq hB (hNn m) (hE m) (h0 m)
  choose T hTE hTf hTn hTs using hex
  let P : Set (ℕ × K) := ⋃ m ∈ Finset.range (D + 1), (fun x => (m, x)) '' T m
  have hPf : P.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => (hTf m).image _
  have hPn : P.Nonempty := by
    obtain ⟨x, hx⟩ := hTn 0
    exact ⟨(0, x), Set.mem_biUnion (x := 0) (by simp) ⟨x, hx, rfl⟩⟩
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image P (fun p => w.v p.2 * r ^ p.1) hPf hPn
  have hmemP : ∀ q ∈ P, q.1 ≤ D ∧ q.2 ∈ T q.1 := by
    intro q hq
    obtain ⟨m, hm, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hq
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), hx⟩
  obtain ⟨hpD, hpT⟩ := hmemP p hp
  refine ⟨p.1, p.2, hTE _ hpT, fun m' y hy => ?_⟩
  have hB0 : 0 ≤ w.v p.2 * r ^ p.1 := mul_nonneg (w.nonneg _) (pow_nonneg hr0 _)
  have hm'' : span R (E m') ⊆ span R (E (min m' D)) := by
    rcases le_total m' D with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; exact hD m'
  have hy' := hm'' hy
  rw [← hTs] at hy'
  refine toFun_mul_le_of_mem_span w hc ((hTE _).trans (hE _)) (pow_nonneg hr0 _) hB0 (fun t ht => ?_) y hy'
  have hq : ((min m' D, t) : ℕ × K) ∈ P :=
    Set.mem_biUnion (x := min m' D) (by simp) ⟨t, ht, rfl⟩
  have h1 := hmax _ hq
  have h2 : r ^ m' ≤ r ^ (min m' D) := pow_le_pow_of_le_one hr0 hr1 (min_le_left _ _)
  calc w.v t * r ^ m' ≤ w.v t * r ^ (min m' D) := mul_le_mul_of_nonneg_left h2 (w.nonneg _)
    _ ≤ _ := h1

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.TaylorCoeffSpan
