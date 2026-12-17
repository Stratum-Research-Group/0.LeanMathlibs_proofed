import Desingularization.SemistableReduction.TaylorPolydiscs.LimitEvaluationBound
open scoped Topology
open Filter MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  [∀ a, CompleteSpace (H a)] {U : Ultrafilter ι} (D : Ultralimit H U) {j p : ℕ} {P : Type u} [NormedField P]
  {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ)

lemma norm_coeff_taylor_sub_C_le (a : G.E) (I : Fin j →₀ ℕ) : ‖coeff I (G.taylor a - C a)‖ ≤ ‖a‖ := by
  rw [map_sub, coeff_C]
  split_ifs with h
  · subst h
    rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [sub_zero]
    exact G.norm_coeff_taylor_le a I

lemma norm_coeff_inverseSeries_mul_pow_le {l : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ l) (m : Fin j) (I : Fin j →₀ ℕ) :
    ‖coeff I (L.s m)‖ * l ^ I.degree ≤ γ * (l / γ ^ 2) ^ I.degree := by
  have h := L.s_le m I
  have hl : l ^ I.degree = (l / γ ^ 2) ^ I.degree * γ ^ (2 * I.degree) := by
    rw [pow_mul, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
  rw [hl, ← mul_assoc, mul_comm (‖coeff I (L.s m)‖), mul_assoc]
  rw [mul_comm γ]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (by positivity) _)

theorem Ultralimit.isGraphPoint_toLimit {l : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2)
    (ιf : ∀ a, G.E →+* H a) (hι : ∀ a x, ‖ιf a x‖ = ‖x‖)
    (xf : ∀ a, Fin j → H a) (hx : ∀ a m, ‖xf a m‖ ≤ l)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (ef : ∀ a, Fin j → H a) (he : ∀ a m, ‖ef a m‖ ≤ ρ)
    (Tf : ∀ a, G.E →+* H a) (hT : ∀ a x, ‖Tf a x‖ = ‖x‖)
    (hpt : ∀ a, L.IsGraphPoint (ιf a) (xf a) (ef a) (Tf a)) :
    L.IsGraphPoint (D.φ.comp (D.ofContractingFamily ιf fun a x => (hι a x).le)) (fun m => D.φ (D.vecOfBounded xf l hx m))
      (fun m => D.φ (D.vecOfBounded ef ρ he m)) (D.φ.comp (D.ofContractingFamily Tf fun a x => (hT a x).le)) := by
  have hr0 : 0 ≤ l / γ ^ 2 := by positivity
  have hr1 : l / γ ^ 2 < 1 := (div_lt_one (by positivity)).2 hlγ
  have hισ : ∀ a x, ‖((ιf a).comp L.σ) x‖ = ‖x‖ := fun a x => by
    rw [RingHom.comp_apply, hι]; exact L.sig.1 x
  refine ⟨fun m => lt_of_le_of_lt (D.norm_toLimit_le_of_eventually (Eventually.of_forall fun a => he a m)) hρ,
    fun m => ?_, fun x => ?_⟩
  · set f := G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m))
    have hf : ∀ I, ‖coeff I f‖ * ρ ^ I.degree ≤ ‖G.ψ (L.w m)‖ * ρ ^ I.degree := fun I =>
      mul_le_mul_of_nonneg_right (norm_coeff_taylor_sub_C_le _ I) (pow_nonneg hρ0 _)
    have hbL : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (ef a) (map (ιf a) f)‖ ≤ K :=
      ⟨_, fun a => norm_evalAt_map_le_of_coeff_bound _ (hι a) f (ef a) hρ0 (norm_nonneg _) hρ0 hρ.le (he a) hf⟩
    have hs : ∀ I, ‖coeff I (L.s m)‖ * l ^ I.degree ≤ γ * (l / γ ^ 2) ^ I.degree :=
      norm_coeff_inverseSeries_mul_pow_le L hγ hl0 m
    have hbR : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (xf a) (map ((ιf a).comp L.σ) (L.s m))‖ ≤ K :=
      ⟨_, fun a => norm_evalAt_map_le_of_coeff_bound _ (hισ a) _ (xf a) hl0 hγ.le hr0 hr1.le (hx a) hs⟩
    have hL := D.toLimit_mkBounded_evalAt ιf hι f ef hρ0 (norm_nonneg _) hρ0 hρ he hf hbL
    have hR := D.toLimit_mkBounded_evalAt (fun a => (ιf a).comp L.σ) hισ (L.s m) xf hl0 hγ.le hr0 hr1 hx hs hbR
    calc _ = D.φ (D.mkBounded _ hbL) := hL.symm
      _ = D.φ (D.mkBounded _ hbR) := congrArg D.φ (Subtype.ext (funext fun a => (hpt a).2.1 m))
      _ = _ := hR
  · have hf : ∀ I, ‖coeff I (G.taylor x)‖ * ρ ^ I.degree ≤ ‖x‖ * ρ ^ I.degree := fun I =>
      mul_le_mul_of_nonneg_right (G.norm_coeff_taylor_le x I) (pow_nonneg hρ0 _)
    have hb : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (ef a) (map (ιf a) (G.taylor x))‖ ≤ K :=
      ⟨_, fun a => norm_evalAt_map_le_of_coeff_bound _ (hι a) _ (ef a) hρ0 (norm_nonneg _) hρ0 hρ.le (he a) hf⟩
    have h := D.toLimit_mkBounded_evalAt ιf hι (G.taylor x) ef hρ0 (norm_nonneg _) hρ0 hρ he hf hb
    rw [← h]
    exact congrArg D.φ (Subtype.ext (funext fun a => (hpt a).2.2 x))

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates
