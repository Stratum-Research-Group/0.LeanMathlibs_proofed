import Desingularization.LogResolution.AdditivePolynomials.ConstantsProjection
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

lemma exists_common_bound_lt_one {ι : Type*} [Finite ι] (f : ι → ℝ) (h : ∀ i, f i < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ i, f i ≤ c := by
  classical
  have := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨max 0 (f i₀), le_max_left _ _, max_lt one_pos (h i₀),
      fun i => (hi₀ i (Finset.mem_univ _)).trans (le_max_right _ _)⟩
  · exact ⟨0, le_rfl, one_pos, fun i => absurd ⟨i⟩ hne⟩

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma mem_adjoinRangeClosure_of_mem_coeffField {z : P} (hz : z ∈ U.K') : z ∈ U.AA := U.aff.2.2.1 hz

def ofSubfield (g : U.K') : U.AA := ⟨g, mem_adjoinRangeClosure_of_mem_coeffField g.2⟩

lemma norm_coeff_flow_ofSubfield_lt_one (g : U.K') (hg : ‖(g : P)‖ ≤ 1) (n : ℕ) (hn : 0 < n) :
    ‖PowerSeries.coeff n (B.ψ (ofSubfield g))‖ < 1 := by
  by_cases h0 : (ofSubfield g : U.AA) = 0
  · rw [h0, coeff_flow_zero, norm_zero]; exact one_pos
  · exact lt_of_lt_of_le ((B.base (ofSubfield g) g.2 n hn).2 h0) hg

lemma norm_constantsProjection_ofSubfield_sub_lt_one (N : ℕ) (g : U.K') (hg : ‖(g : P)‖ ≤ 1) : ‖(constantsProjection B N (ofSubfield g) : P) - g‖ < 1 := by
  have hq : p ^ N = (p ^ N - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm
  rw [coe_constantsProjection, hq, Finset.sum_range_succ', B.zero, pow_zero, mul_one]
  rw [show ((ofSubfield g : U.AA) : P) = (g : P) from rfl, add_sub_cancel_right]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun n _ => ?_
  rw [norm_mul, norm_pow, norm_neg]
  calc ‖PowerSeries.coeff (n + 1) (B.ψ (ofSubfield g))‖ * ‖(B.b : P)‖ ^ (n + 1)
      ≤ ‖PowerSeries.coeff (n + 1) (B.ψ (ofSubfield g))‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) B.b_le) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact norm_coeff_flow_ofSubfield_lt_one B g hg _ n.succ_pos

lemma closure_baseCoords_union_pow_eq_top (e : ℕ) :
    Subring.closure (Set.range U.u ∪ Set.range fun a : U.K' => a ^ p ^ e) = ⊤ := by
  induction e with
  | zero =>
    refine eq_top_iff.2 fun a _ => Subring.subset_closure (Or.inr ⟨a, by simp⟩)
  | succ e ih =>
    refine eq_top_iff.2 (ih ▸ (Subring.closure_le.2 ?_))
    rintro _ (⟨m, rfl⟩ | ⟨a, rfl⟩)
    · exact Subring.subset_closure (Or.inl ⟨m, rfl⟩)
    · obtain ⟨c, hc⟩ := U.opb.1 a
      show a ^ p ^ e ∈ Subring.closure _
      rw [hc, sum_pow_char_pow]
      have hu : ∀ m, U.u m ∈ Subring.closure (Set.range U.u ∪ Set.range fun a : U.K' => a ^ p ^ (e + 1)) :=
        fun m => Subring.subset_closure (Or.inl ⟨m, rfl⟩)
      refine sum_mem fun I _ => ?_
      rw [mul_pow]
      refine mul_mem (pow_mem (prod_mem fun m _ => pow_mem (hu m) _) _) ?_
      rw [← pow_mul, ← pow_succ']
      exact Subring.subset_closure (Or.inr ⟨c I, rfl⟩)

lemma exists_ringHom_mem_constantsSubring_norm_sub_le (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p) (N : ℕ) :
    ∃ ι : U.K' →+* P, (∀ g, ι g ∈ constantsSubring B N) ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ g : U.K', ‖ι g - g‖ ≤ c * ‖(g : P)‖ := by
  classical
  have hP : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete U.big.sph
  obtain ⟨T, hT1, -⟩ := hT U.K' (Fin j) U.u U.opb
  set z : Fin j → P := fun m => (constantsProjection B N (ofSubfield (U.u m)) : P) - (U.u m : P)
  have hu1 : ∀ m, ‖((U.u m : U.K') : P)‖ ≤ 1 := fun m =>
    (U.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m
  obtain ⟨c, hc0, hc1, hcz⟩ := exists_common_bound_lt_one (fun m => ‖z m‖)
    fun m => norm_constantsProjection_ofSubfield_sub_lt_one B N (U.u m) (hu1 m)
  obtain ⟨-, h2⟩ := hUU U.K' (Fin j) U.u U.opb P U.K'.subtype (fun x => le_rfl)
  obtain ⟨ι, hιu, hιn, hιs⟩ := h2 hP T hT1 z c hc0 hc1 hcz
  have hzA : ∀ m, z m ∈ U.AA := fun m => sub_mem (constantsProjection B N _).2 (mem_adjoinRangeClosure_of_mem_coeffField (U.u m).2)
  have hA : ∀ g, ι g ∈ U.AA := fun g => U.aff.2.1.mem_of_tendsto (hιs g)
    (Filter.Eventually.of_forall fun s => sum_mem fun I _ =>
      mul_mem (mem_adjoinRangeClosure_of_mem_coeffField (MvPowerSeries.coeff I (T g)).2) (prod_mem fun m _ => pow_mem (hzA m) _))
  refine ⟨ι, fun g => ?_, c, hc0, hc1, fun g => hιn g⟩
  have hle : Subring.closure (Set.range U.u ∪ Set.range fun a : U.K' => a ^ p ^ N) ≤
      (constantsSubring B N).comap ι := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨m, rfl⟩ | ⟨a, rfl⟩)
    · show ι (U.u m) ∈ constantsSubring B N
      rw [hιu m]
      have : (U.K'.subtype (U.u m) : P) + z m = constantsProjection B N (ofSubfield (U.u m)) := by simp [z]
      rw [this]; exact constantsProjection_mem_constantsSubring B N _
    · show ι (a ^ p ^ N) ∈ constantsSubring B N
      rw [map_pow]
      exact pow_mem_constantsSubring B N ⟨ι a, hA a⟩
  have := hle (by rw [closure_baseCoords_union_pow_eq_top N]; exact Subring.mem_top g)
  exact this

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
