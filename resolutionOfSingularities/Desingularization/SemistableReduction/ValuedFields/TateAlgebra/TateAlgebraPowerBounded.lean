import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AffineReductionProperties
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Hull
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RecenteredEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InfiniteResidueField
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ}

lemma norm_eval_le {w : Fin m → H} (hw : ∀ i, ‖w i‖ ≤ 1) (G : MvPolynomial (Fin m) H) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ I, ‖G.coeff I‖ ≤ C) : ‖MvPolynomial.eval w G‖ ≤ C := by
  rw [MvPolynomial.eval_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun I _ => ?_
  rw [norm_mul]
  calc ‖G.coeff I‖ * ‖∏ i ∈ I.support, w i ^ I i‖ ≤ C * 1 := by
        apply mul_le_mul (h I) _ (norm_nonneg _) hC
        rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i)
    _ = C := mul_one C

lemma norm_eval_lt {w : Fin m → H} (hw : ∀ i, ‖w i‖ ≤ 1) (G : MvPolynomial (Fin m) H) {C : ℝ}
    (hC : 0 < C) (h : ∀ I, ‖G.coeff I‖ < C) : ‖MvPolynomial.eval w G‖ < C := by
  classical
  by_cases hs : G.support.Nonempty
  · set D := G.support.sup' hs fun I => ‖G.coeff I‖
    have hD : D < C := (Finset.sup'_lt_iff hs).2 fun I _ => h I
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (Finset.le_sup' (fun I => ‖G.coeff I‖) hs.choose_spec)
    refine lt_of_le_of_lt (norm_eval_le hw G hD0 fun I => ?_) hD
    by_cases hI : I ∈ G.support
    · exact Finset.le_sup' (fun I => ‖G.coeff I‖) hI
    · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]; exact hD0
  · rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hs
    rw [hs, map_zero, norm_zero]; exact hC

variable (P : Subfield H) (w : Fin m → H)

noncomputable def powerSeries : Subring H := (MvPolynomial.eval₂Hom P.subtype w).range

noncomputable def tateAlgebra : Subring H := (powerSeries P w).topologicalClosure

variable {P w}

lemma mem_powerBounded {x : H} : x ∈ powerSeries P w ↔ ∃ A : MvPolynomial (Fin m) P, MvPolynomial.eval₂ P.subtype w A = x :=
  Iff.rfl

lemma C_mem_powerBounded {c : H} (hc : c ∈ P) : c ∈ powerSeries P w :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by simp⟩

lemma X_mem_powerBounded (i : Fin m) : w i ∈ powerSeries P w := ⟨MvPolynomial.X i, by simp⟩

lemma powerBounded_le_tateAlgebra : powerSeries P w ≤ tateAlgebra P w := Subring.le_topologicalClosure _

lemma coe_tateAlgebra : (tateAlgebra P w : Set H) = closure (powerSeries P w : Set H) := rfl

lemma isClosed_tateAlgebra : IsClosed (tateAlgebra P w : Set H) := Subring.isClosed_topologicalClosure _

lemma eval_map_sub (A : MvPolynomial (Fin m) P) :
    MvPolynomial.eval w (MvPolynomial.map P.subtype A) = MvPolynomial.eval₂ P.subtype w A :=
  MvPolynomial.eval_map _ _ _

lemma gaussNorm_polynomial (hG : GaussLemma P w) (A : MvPolynomial (Fin m) P) (I : Fin m →₀ ℕ) :
    ‖((A.coeff I : P) : H)‖ ≤ ‖MvPolynomial.eval₂ P.subtype w A‖ := by
  have := hG.2 (MvPolynomial.map P.subtype A)
    (fun I => by rw [MvPolynomial.coeff_map]; exact (A.coeff I).2) I
  rwa [MvPolynomial.coeff_map, eval_map_sub] at this

lemma evalPolynomial_eq_tsum (A : MvPolynomial (Fin m) P) :
    MvPolynomial.eval₂ P.subtype w A = ∑' I, ((A.coeff I : P) : H) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I := by
  rw [tsum_eq_sum (s := A.support) (fun I hI => by
    rw [MvPolynomial.notMem_support_iff.1 hI]; simp), MvPolynomial.eval₂_eq]
  rfl

lemma powerBounded_le_rational : (powerSeries P w : Set H) ⊆ (Rationality P w : Set H) := by
  rintro _ ⟨A, rfl⟩
  exact MvPolynomial.eval₂_mem (fun I _ => (le_sup_left : P ≤ Rationality P w) (A.coeff I).2)
    (fun i => (le_sup_right : Subfield.closure (Set.range w) ≤ Rationality P w) (Subfield.subset_closure ⟨i, rfl⟩))

lemma tateAlgebra_sub_const {Pc : Subfield H} (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) :
    (tateAlgebra P w : Set H) ⊆ Pc := by
  rw [coe_tateAlgebra, hPc]; exact closure_mono powerBounded_le_rational

lemma rational_eq_div {r : H} (hr : r ∈ Rationality P w) : ∃ a ∈ powerSeries P w, ∃ b ∈ powerSeries P w, a / b = r := by
  have hsub : Subring.closure ((P : Set H) ∪ Set.range w) ≤ powerSeries P w := by
    rw [Subring.closure_le]
    rintro x (hx | ⟨i, rfl⟩)
    · exact C_mem_powerBounded hx
    · exact X_mem_powerBounded i
  have : Rationality P w = Subfield.closure ((P : Set H) ∪ Set.range w) := by
    rw [Subfield.closure_union, Subfield.closure_eq]; rfl
  rw [this, Subfield.mem_closure_iff] at hr
  obtain ⟨a, ha, b, hb, rfl⟩ := hr
  exact ⟨a, hsub ha, b, hsub hb, rfl⟩

variable [CompleteSpace H]

lemma norm_monomial_le_one (hw : ∀ i, ‖w i‖ ≤ 1) (I : Fin m →₀ ℕ) : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I‖ ≤ 1 := by
  simpa using norm_monomial_le zero_le_one hw I

lemma summable_of_isRestricted (hw : ∀ i, ‖w i‖ ≤ 1) {c : MvPowerSeries (Fin m) H} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) :
    Summable fun I => coeff I c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I := by
  refine summable_of_finite_ge fun ε hε => (hc ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  calc ε ≤ ‖coeff I c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I‖ := hI
    _ ≤ ‖coeff I c‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one hw I)

lemma inTateAlgebra_norm_le {ρ : ℝ} {y : H} (hw : ∀ i, ‖w i‖ ≤ 1) (h : MemTateAlgebra P w ρ y) : ‖y‖ ≤ ρ := by
  obtain ⟨c, -, hc, rfl⟩ := h
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hc 0).2
  exact (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.norm_eval_le hw c ⟨ρ, fun I => (hc I).2⟩).trans (supNorm_le h0 fun I => (hc I).2)

lemma mem_tateAlgebra_of_inTateAlgebra (hw : ∀ i, ‖w i‖ ≤ 1) {ρ : ℝ} {y : H} (h : MemTateAlgebra P w ρ y) :
    y ∈ tateAlgebra P w := by
  classical
  obtain ⟨c, hr, hc, rfl⟩ := h
  show evalAt w c ∈ closure (powerSeries P w : Set H)
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  set S := (hr (δ / 2) hδ2).toFinset with hS
  let A : MvPolynomial (Fin m) P := ∑ I ∈ S, MvPolynomial.monomial I ⟨coeff I c, (hc I).1⟩
  refine ⟨MvPolynomial.eval₂ P.subtype w A, ⟨A, rfl⟩, ?_⟩
  have hA : MvPolynomial.eval₂ P.subtype w A = ∑ I ∈ S, coeff I c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I := by
    simp only [A, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]; rfl
  rw [hA, dist_eq_norm, eval_eq_tsum, ← (summable_of_isRestricted hw hr).sum_add_tsum_compl (s := S),
    add_sub_cancel_left]
  refine lt_of_le_of_lt (norm_tsum_le_of_le hδ2.le fun x => ?_) (half_lt_self hδ)
  have hx : ‖coeff (x : Fin m →₀ ℕ) c‖ < δ / 2 := by
    by_contra hle
    push Not at hle
    exact x.2 (Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 hle))
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one hw _)).trans hx.le

lemma inTateAlgebra_of_mem (hP : IsClosed (P : Set H)) (hG : GaussLemma P w) {x : H} (hx : x ∈ tateAlgebra P w) :
    MemTateAlgebra P w ‖x‖ x := by
  classical
  have hw : ∀ i, ‖w i‖ ≤ 1 := hG.1
  have hx' : x ∈ closure (powerSeries P w : Set H) := hx
  rw [Metric.mem_closure_iff] at hx'
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεanti : ∀ n k, n ≤ k → ε k ≤ ε n := fun n k hnk => by
    simp only [ε]; gcongr
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b hb hdist using fun n => hx' (ε n) (hεpos n)
  choose A hA using fun n => RingHom.mem_range.1 (hb n)
  have hA' : ∀ n, MvPolynomial.eval₂ P.subtype w (A n) = b n := fun n => hA n
  have htend : Tendsto b atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [dist_comm]; exact (hdist n).le) hεlim
  have hcoef : ∀ n k I, ‖(((A n).coeff I : P) : H) - (((A k).coeff I : P) : H)‖ ≤ max (ε n) (ε k) := by
    intro n k I
    have h1 := gaussNorm_polynomial hG (A n - A k) I
    rw [MvPolynomial.coeff_sub, MvPolynomial.eval₂_sub, hA', hA'] at h1
    push_cast at h1
    refine h1.trans ?_
    rw [← dist_eq_norm]
    refine (IsUltrametricDist.dist_triangle_max _ x _).trans (max_le_max ?_ ?_)
    · rw [dist_comm]; exact (hdist n).le
    · exact (hdist k).le
  have hcau : ∀ I, CauchySeq fun n => (((A n).coeff I : P) : H) := by
    intro I
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨N, hN⟩ := (hεlim.eventually (gt_mem_nhds hδ)).exists
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ hN⟩
    rw [dist_eq_norm]
    exact (hcoef n N I).trans (max_le (hεanti N n hn) le_rfl)
  choose cl hcl using fun I => cauchySeq_tendsto_of_complete (hcau I)
  let c : MvPowerSeries (Fin m) H := fun I => cl I
  have hcI : ∀ I, coeff I c = cl I := fun I => rfl
  have hbd : ∀ n I, ‖cl I - (((A n).coeff I : P) : H)‖ ≤ ε n := by
    intro n I
    have h2 : Tendsto (fun k => ‖(((A k).coeff I : P) : H) - (((A n).coeff I : P) : H)‖) atTop
        (𝓝 ‖cl I - (((A n).coeff I : P) : H)‖) := ((hcl I).sub_const _).norm
    exact le_of_tendsto h2 (eventually_atTop.2 ⟨n, fun k hk =>
      (hcoef k n I).trans (max_le (hεanti n k hk) le_rfl)⟩)
  have hrestr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c := by
    intro δ hδ
    obtain ⟨n, hn⟩ := (hεlim.eventually (gt_mem_nhds hδ)).exists
    refine ((A n).support.finite_toSet).subset fun I hI => ?_
    by_contra hnot
    have h0 : (A n).coeff I = 0 := MvPolynomial.notMem_support_iff.1 hnot
    have h3 := hbd n I
    rw [h0] at h3
    simp only [ZeroMemClass.coe_zero, sub_zero] at h3
    simp only [Set.mem_ofPred_eq, hcI] at hI
    linarith
  refine ⟨c, hrestr, fun I => ⟨?_, ?_⟩, ?_⟩
  · exact hP.mem_of_tendsto (hcl I) (Eventually.of_forall fun k => ((A k).coeff I).2)
  · exact le_of_tendsto_of_tendsto' (hcl I).norm htend.norm fun k =>
      (gaussNorm_polynomial hG (A k) I).trans (by rw [hA' k])
  · have hev : ∀ n, ‖evalAt w c - b n‖ ≤ ε n := by
      intro n
      have hs2 : Summable fun I => (((A n).coeff I : P) : H) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I :=
        summable_of_ne_finset_zero (s := (A n).support) fun I hI => by
          rw [MvPolynomial.notMem_support_iff.1 hI]; simp
      rw [eval_eq_tsum, ← hA' n, evalPolynomial_eq_tsum, ← (summable_of_isRestricted hw hrestr).tsum_sub hs2]
      refine norm_tsum_le_of_le (hεpos n).le fun I => ?_
      rw [← sub_mul, norm_mul, hcI]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one hw I)).trans (hbd n I)
    have ht2 : Tendsto b atTop (𝓝 (evalAt w c)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun n => dist_nonneg)
        (fun n => by rw [dist_comm, dist_eq_norm]; exact hev n) hεlim
    exact tendsto_nhds_unique ht2 htend

lemma inTateAlgebra_mono {ρ ρ' : ℝ} {y : H} (h : MemTateAlgebra P w ρ y) (hρ : ρ ≤ ρ') : MemTateAlgebra P w ρ' y := by
  obtain ⟨c, hr, hc, hy⟩ := h
  exact ⟨c, hr, fun I => ⟨(hc I).1, (hc I).2.trans hρ⟩, hy⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
