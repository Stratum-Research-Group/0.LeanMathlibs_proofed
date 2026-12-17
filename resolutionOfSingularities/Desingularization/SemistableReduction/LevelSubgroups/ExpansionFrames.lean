import Desingularization.SemistableReduction.LevelSubgroups.SmallSubfields
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

structure Frame {r : ℕ} (h : Fin r → M) where
  D : ℕ
  h' : Fin D → M
  A : Matrix (Fin D) (Fin D) P
  hA : ∀ a l, A a l ∈ S.K'
  orth : IsOrthonormal S.K' (fun t => ∑ l, A t l * η (h' l))
  α : Fin r → Fin D → P
  hα : ∀ s t, α s t ∈ S.K'
  hg : ∀ s, η (h s) = ∑ t, α s t * ∑ l, A t l * η (h' l)

lemma frame_nonempty {r : ℕ} (h : Fin r → M) : Nonempty (S.Frame h) := by
  obtain ⟨D, -, h', A, hA, hx, -, hsp⟩ := S.exists_frame_extending_orthonormal h (d := 0) Fin.elim0
    ⟨fun l => l.elim0, fun _ _ l => l.elim0⟩ (fun k => k.elim0)
  choose α hα hg using hsp
  exact ⟨⟨D, h', A, hA, hx, α, hα, hg⟩⟩

variable [CompleteSpace P]

lemma supNorm_sum_smul_expansion_le_iff {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} {h : Fin r → M} (F : S.Frame h)
    (p : Fin r → P) {C : ℝ} (hC : 0 ≤ C) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, p s • S.ex (h s)) ≤ C ↔ ∀ t, ‖∑ s, p s * F.α s t‖ ≤ C := by
  rw [S.sum_smul_expansion_eq_sum_smul_frameRow hA h F.h' F.A F.hA F.α F.hα F.hg p]
  exact ⟨fun hle t => (S.norm_le_supNorm_sum_smul_frameRow F.h' F.A F.hA F.orth _ t).trans hle,
    fun hq => S.supNorm_sum_smul_frameRow_le hA F.h' F.A F.hA F.orth _ hC hq⟩

theorem supNorm_sum_map_smul_expansion_eq {A : Subfield P} (hA : S.IsSmallSubfield A) (g : P →+* P) (hgn : ∀ x, ‖g x‖ = ‖x‖)
    (hgK : ∀ x ∈ S.K', g x = x) {r : ℕ} (p : Fin r → P) (h : Fin r → M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (p s) • S.ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, p s • S.ex (h s)) := by
  obtain ⟨F⟩ := S.frame_nonempty h
  have key : ∀ t, ‖∑ s, g (p s) * F.α s t‖ = ‖∑ s, p s * F.α s t‖ := fun t => by
    rw [← hgn (∑ s, p s * F.α s t), map_sum]
    simp only [map_mul, hgK _ (F.hα _ t)]
  refine le_antisymm ((S.supNorm_sum_smul_expansion_le_iff hA F _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun t => ?_)
    ((S.supNorm_sum_smul_expansion_le_iff hA F _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun t => ?_)
  · rw [key]; exact ((S.supNorm_sum_smul_expansion_le_iff hA F p (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).1 le_rfl) t
  · rw [← key]; exact ((S.supNorm_sum_smul_expansion_le_iff hA F _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).1 le_rfl) t

lemma exists_eq_sum_smul_expansion_of_mem_span (f : MvPowerSeries (Fin m) P) (hf : f ∈ Submodule.span P (Set.range S.ex)) :
    ∃ (r : ℕ) (p : Fin r → P) (h : Fin r → M), f = ∑ s, p s • S.ex (h s) := by
  classical
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hf
  set e := c.support.equivFin
  refine ⟨c.support.card, fun s => c (e.symm s), fun s => (e.symm s : M), ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (e.symm.sum_comp (fun x : c.support => c x • S.ex x)).symm

theorem exists_frame_X_eq_sum_smul_frameRow {A : Subfield P} (hA : S.IsSmallSubfield A) (l : Fin m) :
    ∃ (r : ℕ) (h : Fin r → M) (F : S.Frame h) (q : Fin F.D → P), (∀ t, ‖q t‖ ≤ 1) ∧
      (X l : MvPowerSeries (Fin m) P) = ∑ t, q t • S.frameRow F.h' F.A t := by
  obtain ⟨r, p, h, hX⟩ := S.exists_eq_sum_smul_expansion_of_mem_span _ (S.coord l)
  obtain ⟨F⟩ := S.frame_nonempty h
  refine ⟨r, h, F, fun t => ∑ s, p s * F.α s t, fun t => ?_, ?_⟩
  · have := S.norm_le_supNorm_sum_smul_frameRow F.h' F.A F.hA F.orth (fun t => ∑ s, p s * F.α s t) t
    rw [← S.sum_smul_expansion_eq_sum_smul_frameRow hA h F.h' F.A F.hA F.α F.hα F.hg p, ← hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X] at this
    exact this
  · rw [hX]; exact S.sum_smul_expansion_eq_sum_smul_frameRow hA h F.h' F.A F.hA F.α F.hα F.hg p

theorem norm_le_supNorm_of_isOrthonormal {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} (h : Fin r → M) {d : ℕ} (a : Fin d → Fin r → P)
    (ha : ∀ k s, a k s ∈ S.K') (hy : IsOrthonormal S.K' (fun k => ∑ s, a k s * η (h s))) (q : Fin d → P) (k : Fin d) :
    ‖q k‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ k, q k • ∑ s, a k s • S.ex (h s)) := by
  classical
  obtain ⟨D, hd, h', Am, hAm, hx, hxy, -⟩ := S.exists_frame_extending_orthonormal h (fun k => ∑ s, a k s * η (h s)) hy
    fun k => ⟨a k, ha k, rfl⟩
  have hrow : ∀ k, ∑ s, a k s • S.ex (h s) = S.frameRow h' Am (Fin.castLE hd k) := fun k => by
    have h0 := S.sum_smul_expansion_eq_zero hA (ι := Fin r ⊕ Fin D)
      (Sum.elim (a k) fun l => -Am (Fin.castLE hd k) l)
      (fun o => by cases o with
        | inl s => exact ha k s
        | inr l => exact S.K'.neg_mem (hAm _ _))
      (Sum.elim h h') (by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
        rw [hxy k]; exact add_neg_cancel _)
    rw [Fintype.sum_sum_type] at h0
    simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib] at h0
    rw [frameRow]; exact eq_of_add_neg_eq_zero h0
  simp_rw [hrow]
  set q' : Fin D → P := fun t => ∑ k, if Fin.castLE hd k = t then q k else 0
  have hsum : ∑ k, q k • S.frameRow h' Am (Fin.castLE hd k) = ∑ t, q' t • S.frameRow h' Am t := by
    simp only [q', Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq]; simp
  rw [hsum]
  have := S.norm_le_supNorm_sum_smul_frameRow h' Am hAm hx q' (Fin.castLE hd k)
  have hq' : q' (Fin.castLE hd k) = q k := by
    simp only [q']
    rw [Finset.sum_eq_single k (fun b _ hb => if_neg fun h => hb (Fin.castLE_injective hd h)) (by simp)]
    simp
  rwa [hq'] at this

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
