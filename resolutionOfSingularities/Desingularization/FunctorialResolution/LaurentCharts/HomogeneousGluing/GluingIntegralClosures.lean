import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingIntegralClosures
universe u

section

open Polynomial

variable {L : Type u} [Field L]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring (S : Set L) : Subring L := (integralClosure (Algebra.adjoin ℤ S) L).toSubring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet {S : Set L} {a b : L} (ha : a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) (hb : b ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) : a * b ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S :=
  (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S).mul_mem ha hb

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.add_mem_integralClosureSet {S : Set L} {a b : L} (ha : a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) (hb : b ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) : a + b ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S :=
  (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S).add_mem ha hb

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.one_mem_integralClosureSet (S : Set L) : (1 : L) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S).one_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.zero_mem_integralClosureSet (S : Set L) : (0 : L) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S).zero_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.intCast_mem_integralClosureSet (S : Set L) (n : ℤ) : (n : L) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := intCast_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S) n

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_integralClosureSet {S : Set L} {a : L} (ha : a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) (n : ℕ) : a ^ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S).pow_mem ha n

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.sum_mem_integralClosureSet {S : Set L} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) :
    ∑ i ∈ s, f i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S).sum_mem h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_integralClosureSet {S : Set L} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) :
    ∏ i ∈ s, f i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S).prod_mem h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono {S S' : Set L} (h : S ⊆ S') : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S' := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (h hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_idem (S : Set L) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset fun _ h => h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoin_subset_integralClosureSet {A : Type*} [CommRing A] [Algebra A L] {S T : Set L}
    (hA : ∀ a : A, algebraMap A L a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) (hT : T ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) : (Algebra.adjoin A T : Set L) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hT hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.add_mem_integralClosureSet hx hy
  | mul x y _ _ hx hy => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet hx hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) {a b : L} (ha : a ∈ B) (hb : b ∈ B) : a * b ∈ B :=
  hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ ha) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ hb))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.add_mem_of_integralClosureSet_subset {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) {a b : L} (ha : a ∈ B) (hb : b ∈ B) : a + b ∈ B :=
  hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.add_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ ha) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ hb))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_of_integralClosureSet_subset {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) {a : L} (ha : a ∈ B) (n : ℕ) : a ^ n ∈ B :=
  hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ ha) n)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.one_mem_of_integralClosureSet_subset {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) : (1 : L) ∈ B := hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.one_mem_integralClosureSet B)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.zero_mem_of_integralClosureSet_subset {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) : (0 : L) ∈ B := hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.zero_mem_integralClosureSet B)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.intCast_mem_of_integralClosureSet_subset {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) (n : ℤ) : (n : L) ∈ B := hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.intCast_mem_integralClosureSet B n)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.sum_mem_of_integralClosureSet_subset {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ B) :
    ∑ i ∈ s, f i ∈ B := hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.sum_mem_integralClosureSet s f fun i hi => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (h i hi))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_of_integralClosureSet_subset {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ B) :
    ∏ i ∈ s, f i ∈ B := hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_integralClosureSet s f fun i hi => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (h i hi))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_of_le {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) {r z : L} (hr : r ∈ B) {N : ℕ} (h : r ^ N * z ∈ B) (n : ℕ)
    (hn : N ≤ n) : r ^ n * z ∈ B := by
  have e : r ^ n * z = r ^ (n - N) * (r ^ N * z) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
  rw [e]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_of_integralClosureSet_subset hB hr _) h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_adjoin_insert_inv {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) {r : L} (hr : r ∈ B) {z : L}
    (hz : z ∈ Algebra.adjoin ℤ (B ∪ {r⁻¹})) : ∃ N : ℕ, r ^ N * z ∈ B := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
    · rw [Set.mem_singleton_iff] at hx
      refine ⟨1, ?_⟩
      rw [hx, pow_one]
      by_cases h0 : r = 0
      · rw [h0, zero_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.zero_mem_of_integralClosureSet_subset hB
      · rw [mul_inv_cancel₀ h0]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.one_mem_of_integralClosureSet_subset hB
  | algebraMap n => exact ⟨0, by rw [pow_zero, one_mul, eq_intCast]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.intCast_mem_of_integralClosureSet_subset hB n⟩
  | add x y _ _ hx hy =>
    refine hx.elim fun N hN => hy.elim fun N' hN' => ⟨N + N', ?_⟩
    rw [mul_add]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.add_mem_of_integralClosureSet_subset hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_of_le hB hr hN _ (Nat.le_add_right _ _))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_of_le hB hr hN' _ (Nat.le_add_left _ _))
  | mul x y _ _ hx hy =>
    refine hx.elim fun N hN => hy.elim fun N' hN' => ⟨N + N', ?_⟩
    rw [show r ^ (N + N') * (x * y) = (r ^ N * x) * (r ^ N' * y) by rw [pow_add]; ring]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hB hN hN'

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_integralClosureSet_insert_inv {B : Set L} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet B ⊆ B) {r x : L} (hr : r ∈ B) (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (B ∪ {r⁻¹})) :
    ∃ N : ℕ, r ^ N * x ∈ B := by
  obtain ⟨p, hpm, hpe, hpc⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic (Algebra.adjoin ℤ (B ∪ {r⁻¹})) x).1 hx
  choose f hf using fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_adjoin_insert_inv hB hr (hpc i)
  let N := (Finset.range (p.natDegree + 1)).sup f
  refine ⟨N, hB ?_⟩
  show IsIntegral (Algebra.adjoin ℤ B) (r ^ N * x)
  refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic (Algebra.adjoin ℤ B) _).2 ⟨p.scaleRoots (r ^ N), (monic_scaleRoots_iff _).2 hpm, ?_, fun i => ?_⟩
  · rw [scaleRoots_eval_mul, hpe, mul_zero]
  · rw [coeff_scaleRoots]
    refine Algebra.subset_adjoin ?_
    by_cases hi : i < p.natDegree
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hk, show p.coeff i * (r ^ N) ^ (k + 1) = (r ^ N * p.coeff i) * (r ^ N) ^ k by ring]
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hB ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_of_integralClosureSet_subset hB (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_of_integralClosureSet_subset hB hr _) _)
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_of_le hB hr (hf i) _ (Finset.le_sup (f := f) (Finset.mem_range.2 (by omega)))
    · by_cases he : i = p.natDegree
      · rw [he, Nat.sub_self, pow_zero, mul_one, hpm.coeff_natDegree]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.one_mem_of_integralClosureSet_subset hB
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.zero_mem_of_integralClosureSet_subset hB

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_partition_of_unity {S : Set L} {ι : Type*} [Fintype ι] (x b : ι → L) (hx : ∀ i, x i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S)
    (hb : ∀ i, b i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) (h1 : ∑ i, b i * x i = 1) (N : ℕ) :
    ∃ a : ι → L, (∀ i, a i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) ∧ ∑ i, a i * x i ^ N = 1 := by
  let xs : ι → _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S := fun i => ⟨x i, hx i⟩
  have htop : Ideal.span (Set.range xs) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hm : (∑ i, (⟨b i, hb i⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S) * xs i) ∈ Ideal.span (Set.range xs) :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have e : (∑ i, (⟨b i, hb i⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S) * xs i) = 1 := Subtype.ext (by push_cast; exact h1)
    rwa [e] at hm
  have hp := Ideal.span_pow_eq_top _ htop N
  rw [← Set.range_comp] at hp
  have h1' : (1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S) ∈ Ideal.span (Set.range ((fun y : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S => y ^ N) ∘ xs)) := by rw [hp]; trivial
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1'
  refine ⟨fun i => (c i : L), fun i => (c i).2, ?_⟩
  have := congrArg (fun y : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSubring S => (y : L)) hc
  push_cast at this
  exact this

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_uniform_bound {ι : Type*} [Fintype ι] (P : ι → ℕ → Prop) (hmono : ∀ i n, P i n → P i (n + 1))
    (hex : ∀ i, ∃ n, P i n) : ∃ N, ∀ i, ∀ n, N ≤ n → P i n := by
  classical
  choose f hf using hex
  refine ⟨Finset.univ.sup f, fun i n hn => ?_⟩
  have hle : f i ≤ n := le_trans (Finset.le_sup (f := f) (Finset.mem_univ i)) hn
  clear hn
  induction n, hle using Nat.le_induction with
  | base => exact hf i
  | succ m _ ih => exact hmono i m ih

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingIntegralClosures
