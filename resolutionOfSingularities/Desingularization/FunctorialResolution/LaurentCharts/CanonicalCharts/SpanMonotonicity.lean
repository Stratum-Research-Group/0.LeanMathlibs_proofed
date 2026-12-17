import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
universe u

section

section

variable {B L : Type u} [CommRing B] [Field L] [Algebra B L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le {R R' : Subalgebra B L} (h : R ≤ R') {S : Set L} :
    (Submodule.span R S : Set L) ⊆ Submodule.span R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : (c • a : L) = (⟨c, h c.2⟩ : R') • a := rfl
    rw [e]
    exact Submodule.smul_mem _ _ ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le_of_subset_span {R R' : Subalgebra B L} (h : R ≤ R') {S S' : Set L}
    (hS : S ⊆ Submodule.span R' S') : (Submodule.span R S : Set L) ⊆ Submodule.span R' S' := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : (c • a : L) = (⟨c, h c.2⟩ : R') • a := rfl
    rw [e]
    exact Submodule.smul_mem _ _ ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra {R : Subalgebra B L} {S : Set L} {c z : L} (hc : c ∈ R) (hz : z ∈ Submodule.span R S) :
    c * z ∈ Submodule.span R S := by
  have e : c * z = (⟨c, hc⟩ : R) • z := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.smul_mem_span_of_forall_generators {R R' : Subalgebra B L} (h : R ≤ R') {S S' : Set L} (s : B)
    (hs : ∀ y ∈ S, s • y ∈ Submodule.span R' S') : ∀ z ∈ Submodule.span R S, s • z ∈ Submodule.span R' S' := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : s • (c • a : L) = (c : L) * (s • a) := by
      simp only [Algebra.smul_def]
      rw [show (algebraMap R L c) = (c : L) from rfl]; ring
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (h c.2) ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinInverse_mono {R R' : Subalgebra B L} (h : R ≤ R') (e : L) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R e ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R' e :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le (h.trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R' e))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv R' e)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse {R : Subalgebra B L} {e : L} (he : e ∈ R) (he0 : e ≠ 0) {S : Set L} {z : L}
    (hz : z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R e) S) :
    ∃ n : ℕ, e ^ n * z ∈ Submodule.span R S := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨n + m, ?_⟩
    have e1 : e ^ (n + m) * (a + b) = e ^ m * (e ^ n * a) + e ^ n * (e ^ m * b) := by ring
    rw [e1]
    exact Submodule.add_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (R.pow_mem he _) hn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (R.pow_mem he _) hm)
  | smul c a _ ha =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨y, hy, m, hym⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff he he0).1 c.2
    refine ⟨m + n, ?_⟩
    have e1 : e ^ (m + n) * (c • a) = y * (e ^ n * a) := by
      rw [Subalgebra.smul_def, smul_eq_mul, hym, inv_pow, pow_add]
      field_simp
    rw [e1]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra hy hn

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_partition_of_unity {R : Subalgebra B L} {S : Set L} {m : ℕ} (e a : Fin m → L)
    (he : ∀ i, e i ∈ R) (ha : ∀ i, a i ∈ R) (hsum : ∑ i, a i * e i = 1) (z : L)
    (hz : ∀ i, ∃ n : ℕ, e i ^ n * z ∈ Submodule.span R S) : z ∈ Submodule.span R S := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_of_pow_smul_mem_of_sum_eq_one (Submodule.span R S) (fun i => (⟨e i, he i⟩ : R)) (fun i => ⟨a i, ha i⟩) ?_ z
    (fun i => ?_)
  · apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact hsum
  · obtain ⟨n, hn⟩ := hz i
    exact ⟨n, by
      have e1 : ((⟨e i, he i⟩ : R) ^ n) • z = e i ^ n * z := rfl
      rw [e1]; exact hn⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.smul_mem_span_of_local_transfer {m : ℕ} (R : Subalgebra B L) (X₁ X₂ g₁ g₂ : Fin m → Set L)
    (W : Set L) (z : L) (e₁ a₁ e₂ a₂ : Fin m → L)
    (he₁ : ∀ i, e₁ i ∈ R) (ha₁ : ∀ i, a₁ i ∈ R) (hs₁ : ∑ i, a₁ i * e₁ i = 1) (he₁0 : ∀ i, e₁ i ≠ 0)
    (he₂ : ∀ i, e₂ i ∈ R) (ha₂ : ∀ i, a₂ i ∈ R) (hs₂ : ∑ i, a₂ i * e₂ i = 1) (he₂0 : ∀ i, e₂ i ≠ 0)
    (hX₁ : ∀ i, X₁ i ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₁ i))
    (hX₂ : ∀ i, X₂ i ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₂ i))
    (hz : ∀ i, z ∈ Submodule.span (Algebra.adjoin B ((R : Set L) ∪ X₁ i)) (g₁ i)) (s : B)
    (hcan : ∀ i i', ∀ y ∈ g₁ i, s • y ∈ Submodule.span (Algebra.adjoin B (X₁ i ∪ X₂ i')) (g₂ i'))
    (hloc : ∀ i', ∀ y ∈ g₂ i', y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₂ i')) W) :
    s • z ∈ Submodule.span R W := by
  have hU : ∀ i', s • z ∈ Submodule.span (Algebra.adjoin B ((R : Set L) ∪ X₂ i')) (g₂ i') := by
    intro i'
    set U := Algebra.adjoin B ((R : Set L) ∪ X₂ i')
    have hRU : R ≤ U := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_partition_of_unity e₁ a₁ (fun i => hRU (he₁ i)) (fun i => hRU (ha₁ i)) hs₁ _ (fun i => ?_)
    have hV : Algebra.adjoin B ((R : Set L) ∪ X₁ i ∪ X₂ i') ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv U (e₁ i) := by
      refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
      · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv U _ (hRU hx)
      · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinInverse_mono hRU _ (hX₁ i hx)
      · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv U _ (Algebra.subset_adjoin (Or.inr hx))
    have h1 : s • z ∈ Submodule.span (Algebra.adjoin B ((R : Set L) ∪ X₁ i ∪ X₂ i')) (g₂ i') :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.smul_mem_span_of_forall_generators (Algebra.adjoin_mono (Set.subset_union_left)) s
        (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le (Algebra.adjoin_mono (Set.union_subset_union_left _
          Set.subset_union_right)) (hcan i i' y hy)) z (hz i)
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse (hRU (he₁ i)) (he₁0 i) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le hV h1)
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_of_partition_of_unity e₂ a₂ he₂ ha₂ hs₂ _ (fun i' => ?_)
  have hUl : Algebra.adjoin B ((R : Set L) ∪ X₂ i') ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (e₂ i') :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R _ hx) (hX₂ i'))
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse (he₂ i') (he₂0 i') (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le_of_subset_span hUl (hloc i') (hU i'))

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
