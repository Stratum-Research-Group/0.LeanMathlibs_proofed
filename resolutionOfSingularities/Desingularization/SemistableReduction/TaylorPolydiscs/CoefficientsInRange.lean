import Desingularization.SemistableReduction.TaylorPolydiscs.CompositionCancellation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {P : Type u} [NormedField P] (i : P →+* K)

def coeffsInRangeSubring : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) where
  carrier := {f | ∀ I, coeff I f ∈ i.range}
  zero_mem' := fun I => by rw [map_zero]; exact zero_mem _
  one_mem' := fun I => by
    rw [coeff_one]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := fun ha hb I => by rw [map_add]; exact add_mem (ha I) (hb I)
  neg_mem' := fun ha I => by rw [map_neg]; exact neg_mem (ha I)
  mul_mem' := fun ha hb I => by
    rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (ha _) (hb _)

lemma monoS_mem_coeffsInRangeSubring {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K} (h : ∀ m, τ m ∈ coeffsInRangeSubring i) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I ∈ coeffsInRangeSubring i := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod]
  exact prod_mem fun m _ => pow_mem (h m) _

noncomputable def truncDegreeLe (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K := fun I => if I.degree ≤ N then coeff I f else 0

lemma coeff_truncDegreeLe (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (I : Fin j →₀ ℕ) :
    coeff I (truncDegreeLe N f) = if I.degree ≤ N then coeff I f else 0 := rfl

theorem coeff_mem_range_of_coeff_cmp_map_mem_range {ε : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K} (h0 : ∀ m, constantCoeff (ε m) = 0) (H0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hL : (Matrix.of fun x b => coeff (Finsupp.single b 1) (H0 x)).det ≠ 0)
    (he : ∀ x J, coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε (map i (H0 x))) ∈ i.range) : ∀ m J, coeff J (ε m) ∈ i.range := by
  have key : ∀ N m J, J.degree ≤ N → coeff J (ε m) ∈ i.range := by
    intro N
    induction N with
    | zero =>
      intro m J hJ
      rw [Nat.le_zero, Finsupp.degree_eq_zero_iff] at hJ
      rw [hJ, coeff_zero_eq_constantCoeff_apply, h0]; exact zero_mem _
    | succ N ih =>
      intro m J hJ
      by_cases hJ' : J.degree ≤ N
      · exact ih m J hJ'
      have hJe : J.degree = N + 1 := by omega
      set ε' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K := fun m => truncDegreeLe N (ε m) with hε'
      have h0' : ∀ m, constantCoeff (ε' m) = 0 := fun m => by
        rw [← coeff_zero_eq_constantCoeff_apply, hε', coeff_truncDegreeLe, if_pos (by simp),
          coeff_zero_eq_constantCoeff_apply, h0]
      have hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m) := fun m J hJ => by
        rw [map_sub, hε', coeff_truncDegreeLe, if_pos (by omega), sub_self]
      have hrng : ∀ m, ε' m ∈ coeffsInRangeSubring i := fun m I => by
        rw [hε', coeff_truncDegreeLe]; split_ifs with h
        · exact ih m I h
        · exact zero_mem _
      have hw : ∀ x, ∃ w, i w = ∑ b, i (coeff (Finsupp.single b 1) (H0 x)) * coeff J (ε b) := by
        intro x
        have := coeff_cmp_sub_coeff_cmp_of_degree_eq h0 h0' hd (map i (H0 x)) J hJe
        have hz : ∀ b, coeff J (ε b - ε' b) = coeff J (ε b) := fun b => by
          rw [map_sub, hε', coeff_truncDegreeLe, if_neg hJ', sub_zero]
        simp only [hz, coeff_map] at this
        rw [← this]
        refine sub_mem (he x J) ?_
        rw [coeff_cmp_eq_sum_degree_le h0']
        refine sum_mem fun I _ => mul_mem ?_ (monoS_mem_coeffsInRangeSubring i hrng I J)
        rw [coeff_map]; exact RingHom.mem_range_self _ _
      choose w hw using hw
      set L0 : Matrix (Fin j) (Fin j) P := Matrix.of fun x b => coeff (Finsupp.single b 1) (H0 x)
      set c0 := L0⁻¹.mulVec w
      have hc0 : L0.mulVec c0 = w := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL),
          Matrix.one_mulVec]
      have hv : (L0.map i).mulVec (fun b => coeff J (ε b)) = fun x => i (w x) := by
        funext x
        rw [hw x]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, L0, Matrix.of_apply]
      have hv' : (L0.map i).mulVec (fun b => i (c0 b)) = fun x => i (w x) := by
        funext x
        rw [← hc0, RingHom.map_mulVec]
        rfl
      have hdet : (L0.map i).det ≠ 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact (map_ne_zero i).2 hL
      have h00 : (L0.map i).mulVec ((fun b => coeff J (ε b)) - fun b => i (c0 b)) = 0 := by
        rw [Matrix.mulVec_sub, hv, hv', sub_self]
      have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h00) m
      rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      rw [this]; exact RingHom.mem_range_self _ _
  exact fun m J => key J.degree m J le_rfl

end
end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
