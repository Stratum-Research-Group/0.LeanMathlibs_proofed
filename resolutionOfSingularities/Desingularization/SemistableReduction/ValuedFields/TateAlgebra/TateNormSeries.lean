import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateNormEstimates
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

open Filter Topology

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

lemma exists_geom_lt {C ρ δ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hδ : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → C * ρ ^ n < δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : (0:ℝ) < C + 1)) hρ
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ρ ^ n ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ.le hn
  rw [lt_div_iff₀ (by positivity)] at hN
  nlinarith [pow_nonneg hρ0 n]

lemma tateNorm_tsum (hw : ∀ i, ‖w i‖ ≤ 1) (hK : IsClosed (K' : Set E)) {f : ℕ → E} {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h : ∀ n, MemTateAlgebra K' w (C * ρ ^ n) (f n)) :
    Summable f ∧ MemTateAlgebra K' w C (∑' n, f n) := by
  classical
  have hfn : ∀ n, ‖f n‖ ≤ C * ρ ^ n := fun n => tateNorm_le_norm hw (h n)
  choose γ hγr hγc hγe using h
  have hCn : ∀ n, C * ρ ^ n ≤ C := fun n => mul_le_of_le_one_right hC (pow_le_one₀ hρ0 hρ.le)
  have hnull : ∀ I, IsNull fun n => coeff I (γ n) := fun I => tendsto_geometric_zero hρ0 hρ fun n => (hγc n I).2
  let g : MvPowerSeries (Fin m) E := fun I => ∑' n, coeff I (γ n)
  have hg : ∀ I, coeff I g = ∑' n, coeff I (γ n) := fun I => rfl
  have hF : IsNull fun x : ℕ × (Fin m →₀ ℕ) => coeff x.2 (γ x.1) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w x.2 := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_geom_lt hC hρ0 hρ hδ
    apply (Set.Finite.biUnion (Finset.range N).finite_toSet
      fun n _ => (Set.finite_singleton n).prod (hγr n δ hδ)).subset
    rintro ⟨n, I⟩ hx
    simp only [Set.mem_ofPred_eq, norm_mul] at hx
    have h1 : δ ≤ ‖coeff I (γ n)‖ :=
      hx.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one hw I))
    have hn : n < N := by
      by_contra hge; push Not at hge
      linarith [hN n hge, (hγc n I).2]
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Finset.coe_range, Set.mem_Iio]
    exact ⟨n, hn, rfl, h1⟩
  have hFs := null_summable hF
  have hgr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_geom_lt hC hρ0 hρ hδ
    apply (Set.Finite.biUnion (Finset.range N).finite_toSet fun n _ => hγr n δ hδ).subset
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI
    simp only [Set.mem_iUnion, Finset.coe_range, Set.mem_Iio]
    by_contra hno
    push Not at hno
    have h1 : ‖∑ n ∈ Finset.range N, coeff I (γ n)‖ < δ :=
      norm_sum_lt _ _ hδ fun n hn => lt_of_not_ge fun h' => hno n (Finset.mem_range.1 hn) h'
    have h2 : ‖∑' n, coeff I (γ n) - ∑ n ∈ Finset.range N, coeff I (γ n)‖ ≤ C * ρ ^ N :=
      norm_tsum_sub_sum_le (null_summable (hnull I)) _ (by positivity) fun n hn => by
        have : N ≤ n := by simpa using hn
        exact (hγc n I).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hρ0 hρ.le this) hC)
    have h3 := IsUltrametricDist.norm_add_le_max
      (∑' n, coeff I (γ n) - ∑ n ∈ Finset.range N, coeff I (γ n)) (∑ n ∈ Finset.range N, coeff I (γ n))
    rw [sub_add_cancel] at h3
    rw [hg] at hI
    linarith [max_lt (h2.trans_lt (hN N le_rfl)) h1, h3]
  have hsf : Summable f := null_summable (tendsto_geometric_zero hρ0 hρ hfn)
  refine ⟨hsf, g, hgr, fun I => ⟨?_, ?_⟩, ?_⟩
  · rw [hg]; exact tsum_mem_closed hK fun n => (hγc n I).1
  · rw [hg]; exact norm_tsum_le_of_le hC fun n => (hγc n I).2.trans (hCn n)
  · rw [eval_eq_tsum]
    simp only [hg]
    have e1 : ∀ I, (∑' n, coeff I (γ n)) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I = ∑' n, coeff I (γ n) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I :=
      fun I => (tsum_mul_right).symm
    simp only [e1]
    have e2 : ∀ n, f n = ∑' I, coeff I (γ n) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I := fun n => by rw [← hγe n, eval_eq_tsum]
    simp only [e2]
    have hFs' : Summable (Function.uncurry fun (n : ℕ) (I : Fin m →₀ ℕ) => coeff I (γ n) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I) :=
      hFs
    exact hFs'.tsum_comm

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

lemma margin_iterate (hw : ∀ i, ‖w i‖ ≤ 1) (hK : IsClosed (K' : Set E)) {s : ℕ} (b : Fin s → E)
    (Mp : E → Prop) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hstep : ∀ x, Mp x → ∃ β : Fin s → E, (∀ i, MemTateAlgebra K' w ‖x‖ (β i)) ∧
      Mp (x - ∑ i, β i * b i) ∧ ‖x - ∑ i, β i * b i‖ ≤ ρ * ‖x‖)
    (y : E) (hy : Mp y) : ∃ c : Fin s → E, (∀ i, MemTateAlgebra K' w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i := by
  classical
  choose β hβ hM hn using hstep
  let seq : ℕ → {x // Mp x} := fun n => Nat.rec ⟨y, hy⟩
    (fun _ x => ⟨x.1 - ∑ i, β x.1 x.2 i * b i, hM x.1 x.2⟩) n
  have hs0 : seq 0 = ⟨y, hy⟩ := rfl
  have hsS : ∀ n, (seq (n + 1)).1 = (seq n).1 - ∑ i, β (seq n).1 (seq n).2 i * b i := fun n => rfl
  have hnorm : ∀ n, ‖(seq n).1‖ ≤ ‖y‖ * ρ ^ n := by
    intro n; induction n with
    | zero => simp [hs0]
    | succ n ih =>
      rw [hsS, pow_succ]
      calc _ ≤ ρ * ‖(seq n).1‖ := hn _ _
        _ ≤ ρ * (‖y‖ * ρ ^ n) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ‖y‖ * (ρ ^ n * ρ) := by ring
  let B : ℕ → Fin s → E := fun n i => β (seq n).1 (seq n).2 i
  have hB : ∀ n i, MemTateAlgebra K' w (‖y‖ * ρ ^ n) (B n i) := fun n i => tateNorm_mono (hβ _ _ i) (hnorm n)
  have hsum := fun i => tateNorm_tsum hw hK (norm_nonneg y) hρ0 hρ (fun n => hB n i)
  refine ⟨fun i => ∑' n, B n i, fun i => (hsum i).2, ?_⟩
  have hH : HasSum (fun n => ∑ i, B n i * b i) (∑ i, (∑' n, B n i) * b i) :=
    hasSum_sum fun i _ => ((hsum i).1.hasSum).mul_right (b i)
  have htel : ∀ N, ∑ n ∈ Finset.range N, ∑ i, B n i * b i = y - (seq N).1 := by
    intro N; induction N with
    | zero => simp [hs0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hsS]; ring
  have hlim : Tendsto (fun N => (seq N).1) atTop (𝓝 0) := by
    apply squeeze_zero_norm hnorm
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul ‖y‖
  have h1 := hH.tendsto_sum_nat
  simp only [htel] at h1
  have h2 : Tendsto (fun N => y - (seq N).1) atTop (𝓝 (y - 0)) := tendsto_const_nhds.sub hlim
  rw [sub_zero] at h2
  exact tendsto_nhds_unique h2 h1

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
