import Desingularization.SemistableReduction.OrthonormalFrames.SubfieldCoefficientSeries
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' Kc : Subfield E}
  {A : Subring E} {m d s : ℕ} {w : Fin m → E} {e : Fin d → E} {b : Fin s → E}

theorem exists_tateDecomposition_of_norm_eq_one_mul (hT : TateDivisionWithBounds.{u}) (hK : IsClosed (K' : Set E))
    (hfull : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) (hG : IsGaussVariables K' w)
    (hTKc : ∀ z, MemTateAlgebra K' w z → z ∈ Kc) (hTA : ∀ z, MemTateAlgebra K' w z → z ∈ A) (hKA : K'.toSubring ≤ A)
    (he : ∀ i, ‖e i‖ ≤ 1)
    (horth : ∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖)
    (hb : ∀ i, b i ∈ A)
    (hred : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ c : Fin s → E, (∀ i, Desingularization.SemistableReduction.AffinoidFrames.MemTateAlgebra K' w 1 (c i)) ∧ ‖y - ∑ i, c i * b i‖ < 1)
    {y : E} (hy : y ∈ A) {r : E} (hr1 : ‖r‖ = 1)
    (hcb : ∀ k, ∃ τ : Fin d → E, (∀ i, MemTateAlgebra K' w (τ i)) ∧ r * b k = ∑ i, τ i * e i)
    (hcy : ∃ τ : Fin d → E, (∀ i, MemTateAlgebra K' w (τ i)) ∧ r * y = ∑ i, τ i * e i) :
    ∃ c : Fin s → E, (∀ i, Desingularization.SemistableReduction.AffinoidFrames.MemTateAlgebra K' w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i := by
  classical
  have hw : ∀ i, ‖w i‖ ≤ 1 := hG.1
  have : CompleteSpace K' := hK.completeSpace_coe
  have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr1; exact zero_ne_one hr1
  have hMA : ∀ x, MemTateSpan b y K' w x → x ∈ A := by
    rintro x ⟨cb, c0, hcb', hc0, rfl⟩
    exact A.add_mem (A.sum_mem fun k _ => A.mul_mem (hTA _ (hcb' k)) (hb k)) (A.mul_mem (hTA _ hc0) hy)
  choose τb hτb hτbe using hcb
  obtain ⟨τy, hτy, hτye⟩ := hcy
  have hcoord : ∀ x, MemTateSpan b y K' w x →
      ∃ ξ : Fin d → E, (∀ i, MemTateAlgebra K' w (ξ i)) ∧ r * x = ∑ i, ξ i * e i := by
    rintro x ⟨cb, c0, hcb', hc0, rfl⟩
    refine ⟨fun i => ∑ k, cb k * τb k i + c0 * τy i, fun i => memTateAlgebra_add hw
      (memTateAlgebra_sum hw _ _ fun k _ => memTateAlgebra_mul hw (hcb' k) (hτb k i)) (memTateAlgebra_mul hw hc0 (hτy i)), ?_⟩
    rw [mul_add, Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm, hτbe k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [mul_left_comm, hτye, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hnx : ∀ x (ξ : Fin d → E), (∀ i, MemTateAlgebra K' w (ξ i)) → r * x = ∑ i, ξ i * e i →
      ∀ i, ‖ξ i‖ ≤ ‖x‖ := by
    intro x ξ hξ hx i
    have := horth ξ (fun i => hTKc _ (hξ i)) i
    rwa [← hx, norm_mul, hr1, one_mul] at this
  let Mset : Set (Fin d → MvPowerSeries (Fin m) K') :=
    {X | (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (X i)) ∧ ∃ x, MemTateSpan b y K' w x ∧ r * x = ∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (X i)) * e i}
  have h0 : (0 : Fin d → MvPowerSeries (Fin m) K') ∈ Mset :=
    ⟨fun i => isRestr_zero, 0, memTateSpan_zero b y, by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]⟩
  have hadd : ∀ X ∈ Mset, ∀ X' ∈ Mset, X + X' ∈ Mset := by
    rintro X ⟨hXr, x, hx, hxe⟩ X' ⟨hX'r, x', hx', hx'e⟩
    refine ⟨fun i => isRestricted_add (hXr i) (hX'r i), x + x', memTateSpan_add b y hw hx hx', ?_⟩
    simp only [Pi.add_apply, map_add]
    rw [mul_add, hxe, hx'e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAt_add_of_isRestricted hw (isRestr_mapSubtypeSeries (hXr i)) (isRestr_mapSubtypeSeries (hX'r i)), add_mul]
  have hsmul : ∀ c : MvPowerSeries (Fin m) K', Desingularization.NonarchimedeanAnalysis.IsRestricted c → ∀ X ∈ Mset, c • X ∈ Mset := by
    rintro c hc X ⟨hXr, x, hx, hxe⟩
    refine ⟨fun i => isRestricted_mul hc (hXr i), Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m c) * x,
      memTateSpan_mul_left b y hw ⟨_, memTateAlgebra_evalAt_mapSubtypeSeries hc⟩ hx, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [mul_left_comm, hxe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAt_mul_of_isRestricted hw (isRestr_mapSubtypeSeries hc) (isRestr_mapSubtypeSeries (hXr i)), mul_assoc]
  obtain ⟨t, g, hgM, hdec⟩ := hT K' m d Mset (fun X hX => hX.1) h0 hadd hsmul
  choose xl hxlM hxle using fun l => (hgM l).2
  have hmarg := fun l => exists_norm_sub_sum_le_mul_norm hw hfull hKA hred (hMA _ (hxlM l))
  choose β ρl hρ0 hρ1 hβ hβn using hmarg
  obtain ⟨ε, hε0, hε1, hεl⟩ := exists_bound_lt_one_of_forall_lt_one_fin ρl hρ1
  have hxl_norm : ∀ l, ‖xl l‖ = ‖∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (g l i)) * e i‖ := fun l => by
    rw [← hxle l, norm_mul, hr1, one_mul]
  refine exists_eq_sum_mul_of_contraction hw hK b (MemTateSpan b y K' w) hε0 hε1 ?_ y (memTateSpan_self b y)
  intro x hx
  obtain ⟨ξ, hξ, hxe⟩ := hcoord x hx
  have hξn := hnx x ξ hξ hxe
  have hself : ∀ i, Desingularization.SemistableReduction.AffinoidFrames.MemTateAlgebra K' w ‖ξ i‖ (ξ i) := fun i => memTateAlgebra_norm_self_of_isGaussVariables hG (hξ i).choose_spec
  choose X' hX'r hX'c hX'e using hself
  let X : Fin d → MvPowerSeries (Fin m) K' := fun i => restrictCoeffsToSubfield (X' i) (fun I => (hX'c i I).1)
  have hXl : ∀ i, mapSubtypeSeries K' m (X i) = X' i := fun i => mapSubtypeSeries_restrictCoeffsToSubfield _ _
  have hξX : ∀ i, ξ i = Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (X i)) := fun i => by rw [hXl, hX'e]
  have hXM : X ∈ Mset := ⟨fun i => isRestr_restrictCoeffsToSubfield _ (hX'r i), x, hx, by simp only [← hξX]; exact hxe⟩
  obtain ⟨C, hCr, hXeq, hCn⟩ := hdec X hXM
  have hXsup : (⨆ i', Desingularization.NonarchimedeanAnalysis.supNorm (X i')) ≤ ‖x‖ :=
    Real.iSup_le (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => (hX'c i I).2.trans (hξn i)) (norm_nonneg _)
  let γ : Fin t → E := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (C l))
  have hγ : ∀ l, Desingularization.SemistableReduction.AffinoidFrames.MemTateAlgebra K' w (Desingularization.NonarchimedeanAnalysis.supNorm (C l)) (γ l) := fun l => memTateAlgebra_evalAt_mapSubtypeSeries (hCr l)
  have hbd : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm (C l) * ‖xl l‖ ≤ ‖x‖ := fun l => by
    rw [hxl_norm l]
    refine mul_norm_sum_le_of_forall _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    calc Desingularization.NonarchimedeanAnalysis.supNorm (C l) * (‖Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (g l i))‖ * ‖e i‖) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (C l) * Desingularization.NonarchimedeanAnalysis.supNorm (g l i) := by
          apply mul_le_mul_of_nonneg_left _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
          exact (mul_le_of_le_one_right (norm_nonneg _) (he i)).trans
            (norm_le_of_memTateAlgebra hw (memTateAlgebra_evalAt_mapSubtypeSeries ((hgM l).1 i)))
      _ ≤ _ := (hCn l i).trans hXsup
  have hXi : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (X i)) = ∑ l, γ l * Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (g l i)) := fun i => by
    have h1 := congrFun hXeq i
    rw [h1, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [evalAt_mapSubtypeSeries_sum hw _ _ (fun l _ => isRestricted_mul (hCr l) ((hgM l).1 i))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, evalAt_mul_of_isRestricted hw (isRestr_mapSubtypeSeries (hCr l)) (isRestr_mapSubtypeSeries ((hgM l).1 i))]
  have hid : x = ∑ l, γ l * xl l := by
    apply mul_left_cancel₀ hr0
    rw [hxe, Finset.mul_sum]
    simp only [hξX, hXi, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, hxle l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrew : x - ∑ i, (∑ l, γ l * β l i) * b i = ∑ l, γ l * (xl l - ∑ i, β l i * b i) := by
    conv_lhs => rw [hid]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    congr 1
    exact Finset.sum_comm
  refine ⟨fun i => ∑ l, γ l * β l i, fun i => ?_, ?_, ?_⟩
  · exact memTateAlgebra_sum_of_forall_bound hw _ (norm_nonneg _) _ fun l _ => memTateAlgebra_of_le (memTateAlgebra_mul_bound_mul hw (hγ l) (hβ l i)) (hbd l)
  · rw [hrew]
    exact memTateSpan_sum b y hw _ _ fun l _ => memTateSpan_mul_left b y hw ⟨_, hγ l⟩
      (memTateSpan_sub_sum_mul b y hw (hxlM l) (β l) fun i => ⟨_, hβ l i⟩)
  · rw [hrew]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
    rw [norm_mul]
    calc ‖γ l‖ * ‖xl l - ∑ i, β l i * b i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (C l) * (ρl l * ‖xl l‖) :=
          mul_le_mul (norm_le_of_memTateAlgebra hw (hγ l)) (hβn l) (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ = ρl l * (Desingularization.NonarchimedeanAnalysis.supNorm (C l) * ‖xl l‖) := by ring
      _ ≤ ε * ‖x‖ := mul_le_mul (hεl l) (hbd l) (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_nonneg _)) hε0

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
