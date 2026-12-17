import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.NormalizedBlowupHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorWeightZeroRange
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupNormality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem snoc_add_snoc {j : ℕ} (a b : Fin j → ℤ) (x y : ℤ) :
    (Fin.snoc a x : Fin (j + 1) → ℤ) + Fin.snoc b y = Fin.snoc (a + b) (x + y) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem eq_of_snoc_eq_snoc {j : ℕ} {a b : Fin j → ℤ} {x y : ℤ} (h : (Fin.snoc a x : Fin (j + 1) → ℤ) = Fin.snoc b y) :
    a = b := by
  have h' := congrArg Fin.init h
  simpa using h'

theorem mem_piece_of_algebraMap_mem_piece_snoc_zero {j : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' (j + 1))
    (hK : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    {g : K} {m : Fin j → ℤ} (hg : algebraMap K K' g ∈ G'.pc (Fin.snoc m 0)) : g ∈ G.pc m := by
  classical
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := G.frac g
  obtain ⟨sa, ca, hca, rfl⟩ := TorsorBlowupDescent.exists_finset_sum_eq_of_mem_iSup_piece G ha
  obtain ⟨sb, cb, hcb, rfl⟩ := TorsorBlowupDescent.exists_finset_sum_eq_of_mem_iSup_piece G hb
  obtain ⟨n0, hn0, hc0⟩ : ∃ n0 ∈ sb, cb n0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hb0 (Finset.sum_eq_zero h)
  set g' := algebraMap K K' g with hg'
  set w : Fin (j + 1) → ℤ := Fin.snoc (m + n0) 0 with hw
  set a0 : K := if m + n0 ∈ sa then ca (m + n0) else 0 with ha0
  have heq : g' * ∑ n ∈ sb, algebraMap K K' (cb n) = ∑ n ∈ sa, algebraMap K K' (ca n) := by
    rw [← map_sum, ← map_sum, hg', ← map_mul, hab, div_mul_cancel₀ _ hb0]
  have hx : g' * algebraMap K K' (cb n0) - algebraMap K K' a0 ∈ G'.pc w := by
    refine sub_mem ?_ ?_
    · have hm := G'.mul _ _ _ _ hg (hK _ _ (hcb n0))
      rwa [snoc_add_snoc, add_zero] at hm
    · rw [ha0]
      split_ifs
      · exact hK _ _ (hca _)
      · rw [map_zero]
        exact zero_mem _
  have hz : (∑ n ∈ sb.erase n0, g' * algebraMap K K' (cb n)) -
      (∑ n ∈ sa.filter (fun n => ¬ n = m + n0), algebraMap K K' (ca n)) ∈ ⨆ (e) (_ : e ≠ w), G'.pc e := by
    refine sub_mem (Submodule.sum_mem _ fun n hn => ?_) (Submodule.sum_mem _ fun n hn => ?_)
    · have hne : n ≠ n0 := Finset.ne_of_mem_erase hn
      refine Submodule.mem_iSup_of_mem (Fin.snoc (m + n) 0) (Submodule.mem_iSup_of_mem ?_ ?_)
      · intro h
        exact hne (add_left_cancel (eq_of_snoc_eq_snoc h))
      · have hm := G'.mul _ _ _ _ hg (hK _ _ (hcb n))
        rwa [snoc_add_snoc, add_zero] at hm
    · have hne : ¬ n = m + n0 := (Finset.mem_filter.1 hn).2
      exact Submodule.mem_iSup_of_mem (Fin.snoc n 0)
        (Submodule.mem_iSup_of_mem (fun h => hne (eq_of_snoc_eq_snoc h)) (hK _ _ (hca n)))
  have h1 : g' * algebraMap K K' (cb n0) + ∑ n ∈ sb.erase n0, g' * algebraMap K K' (cb n) =
      g' * ∑ n ∈ sb, algebraMap K K' (cb n) := by
    rw [Finset.mul_sum, Finset.add_sum_erase sb (fun n => g' * algebraMap K K' (cb n)) hn0]
  have ha0' : algebraMap K K' a0 = ∑ n ∈ sa.filter (fun n => n = m + n0), algebraMap K K' (ca n) := by
    rw [Finset.sum_filter, Finset.sum_ite_eq', ha0]
    split_ifs <;> simp
  have h2 : algebraMap K K' a0 + ∑ n ∈ sa.filter (fun n => ¬ n = m + n0), algebraMap K K' (ca n) =
      ∑ n ∈ sa, algebraMap K K' (ca n) := by
    rw [ha0', Finset.sum_filter_add_sum_filter_not]
  have hsum : (g' * algebraMap K K' (cb n0) - algebraMap K K' a0) +
      ((∑ n ∈ sb.erase n0, g' * algebraMap K K' (cb n)) -
      (∑ n ∈ sa.filter (fun n => ¬ n = m + n0), algebraMap K K' (ca n))) = 0 := by
    linear_combination h1 - h2 + heq
  have hx0 := TorsorBlowupDescent.eq_zero_of_add_eq_zero_of_iSupIndep G'.indep w hx hz hsum
  have hgc : g * cb n0 = a0 := by
    apply (algebraMap K K').injective
    rw [map_mul, ← hg']
    exact sub_eq_zero.1 hx0
  have hge : g = a0 * (cb n0)⁻¹ := by
    rw [← hgc, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
  rw [hge, ha0]
  split_ifs
  · have hm := G.mul _ _ _ _ (hca (m + n0)) (G.inv _ _ (hcb n0))
    rwa [add_neg_cancel_right] at hm
  · rw [zero_mul]
    exact zero_mem _

theorem isHomogeneous_comapBase (hG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) [FaithfulSMul k K'] {j : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' (j + 1))
    (hK : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hW0 : ∀ (l : Fin (j + 1) → ℤ) (y : K'), y ∈ G'.pc l → l (Fin.last j) = 0 → ∃ c : K, y = algebraMap K K' c)
    {B : Subalgebra k K'} (hBi : G'.IsHomogeneous B) : G.IsHomogeneous (comapBase (K := K) B) := by
  classical
  intro x hx
  have hy : algebraMap K K' x ∈ B := hx
  obtain ⟨s, c, hc, hsum⟩ := hG.decomp hBi hy
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := G.frac x
  obtain ⟨sa, ca, hca, rfl⟩ := TorsorBlowupDescent.exists_finset_sum_eq_of_mem_iSup_piece G ha
  obtain ⟨sb, cb, hcb, rfl⟩ := TorsorBlowupDescent.exists_finset_sum_eq_of_mem_iSup_piece G hb
  set P0 := ⨆ e ∈ {e : Fin (j + 1) → ℤ | e (Fin.last j) = 0}, G'.pc e with hP0
  set P1 := ⨆ e ∈ {e : Fin (j + 1) → ℤ | e (Fin.last j) ≠ 0}, G'.pc e with hP1
  have hdisj : Disjoint P0 P1 :=
    iSupIndep.disjoint_biSup_biSup G'.indep (Set.disjoint_left.2 fun e h1 h2 => h2 h1)
  have mem0 : ∀ e y, y ∈ G'.pc e → e (Fin.last j) = 0 → y ∈ P0 := fun e y hy he =>
    Submodule.mem_iSup_of_mem e
      (Submodule.mem_iSup_of_mem (show e ∈ {e : Fin (j + 1) → ℤ | e (Fin.last j) = 0} from he) hy)
  have mem1 : ∀ e y, y ∈ G'.pc e → e (Fin.last j) ≠ 0 → y ∈ P1 := fun e y hy he =>
    Submodule.mem_iSup_of_mem e
      (Submodule.mem_iSup_of_mem (show e ∈ {e : Fin (j + 1) → ℤ | e (Fin.last j) ≠ 0} from he) hy)
  have wt : ∀ (l : Fin (j + 1) → ℤ) (n : Fin j → ℤ),
      (l + (Fin.snoc n 0 : Fin (j + 1) → ℤ)) (Fin.last j) = l (Fin.last j) := by
    intro l n
    show l (Fin.last j) + (Fin.snoc n 0 : Fin (j + 1) → ℤ) (Fin.last j) = _
    rw [Fin.snoc_last, add_zero]
  set s0 := s.filter (fun l => l (Fin.last j) = 0)
  set s1 := s.filter (fun l => ¬ l (Fin.last j) = 0)
  have hsplit : ∑ l ∈ s, c l = ∑ l ∈ s0, c l + ∑ l ∈ s1, c l :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hxb : algebraMap K K' x * algebraMap K K' (∑ n ∈ sb, cb n) = algebraMap K K' (∑ n ∈ sa, ca n) := by
    rw [← map_mul, hab, div_mul_cancel₀ _ hb0]
  have hA : (∑ l ∈ s1, c l) * algebraMap K K' (∑ n ∈ sb, cb n) ∈ P1 := by
    rw [map_sum, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun l hl => Submodule.sum_mem _ fun n _ =>
      mem1 _ _ (G'.mul _ _ _ _ (hc l).1 (hK _ _ (hcb n))) ?_
    rw [wt]
    exact (Finset.mem_filter.1 hl).2
  have hB0 : (∑ l ∈ s1, c l) * algebraMap K K' (∑ n ∈ sb, cb n) ∈ P0 := by
    have e : (∑ l ∈ s1, c l) * algebraMap K K' (∑ n ∈ sb, cb n) =
        ∑ n ∈ sa, algebraMap K K' (ca n) - ∑ l ∈ s0, ∑ n ∈ sb, c l * algebraMap K K' (cb n) := by
      rw [← Finset.sum_mul_sum, ← map_sum, ← map_sum]
      have h' := hxb
      rw [hsum, hsplit] at h'
      rw [← h']
      ring
    rw [e]
    refine sub_mem (Submodule.sum_mem _ fun n _ => mem0 _ _ (hK _ _ (hca n)) (Fin.snoc_last _ _))
      (Submodule.sum_mem _ fun l hl => Submodule.sum_mem _ fun n _ =>
        mem0 _ _ (G'.mul _ _ _ _ (hc l).1 (hK _ _ (hcb n))) ?_)
    rw [wt]
    exact (Finset.mem_filter.1 hl).2
  have hz := (Submodule.disjoint_def.1 hdisj) _ hB0 hA
  have hy1 : ∑ l ∈ s1, c l = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact h
    · exact absurd ((map_eq_zero _).1 h) hb0
  have hg : ∀ l ∈ s0, ∃ g : K, c l = algebraMap K K' g ∧ g ∈ G.pc (Fin.init l) := by
    intro l hl
    have hl0 := (Finset.mem_filter.1 hl).2
    obtain ⟨g, hg⟩ := hW0 l (c l) (hc l).1 hl0
    have e : (Fin.snoc (Fin.init l) 0 : Fin (j + 1) → ℤ) = l := by
      have h' := Fin.snoc_init_self l
      rwa [hl0] at h'
    refine ⟨g, hg, mem_piece_of_algebraMap_mem_piece_snoc_zero G G' hK ?_⟩
    rw [e, ← hg]
    exact (hc l).1
  choose! gg hgg using hg
  have hxe : x = ∑ l ∈ s0, gg l := by
    apply (algebraMap K K').injective
    rw [map_sum, hsum, hsplit, hy1, add_zero]
    exact Finset.sum_congr rfl fun l hl => (hgg l hl).1
  rw [hxe]
  refine Submodule.sum_mem _ fun l hl => Submodule.mem_iSup_of_mem (Fin.init l) ⟨(hgg l hl).2, ?_⟩
  show algebraMap K K' (gg l) ∈ B
  rw [← (hgg l hl).1]
  exact (hc l).2
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
