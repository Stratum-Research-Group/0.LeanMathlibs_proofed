import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UniqueNearPoint
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BlockJoin
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

section
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

theorem exists_hom_of_blocks (hTC : tangentComparison k p) {v : Valuation K ℝ≥0} (hV : IsValuedFunctionFieldOverGround k v) (hT : IsBroad k v)
    (hiso : ∀ g, ‖η g‖ = v g) (hP : LargeAction k P) (hj : j ≤ n) (ht : IsSeparatingBasis k t) (S : ChartPredatum p η t j)
    (D : UniqueNearPoint S) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (a : Fin n → P) (ha : IsInDomain a)
    (hga : ∀ h : S.M, g (η h) = evalAt a (S.Φ h)) :
    ∃ θ : (Fin n → P) → (Fin n → P),
      (∀ b, IsInDomain b → IsInDomain (θ b) ∧ ∀ h : S.M, g (evalAt b (S.Φ h)) = evalAt (θ b) (S.Φ h)) ∧
      (∀ b b', IsInDomain b → IsInDomain b' → (∀ h : S.M, g (evalAt b (S.Φ h)) = evalAt b' (S.Φ h)) → b' = θ b) ∧
      ∀ b c, IsInDomain b → IsInDomain c → ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔
        ∀ m, θ b (Fin.castLE hj m) = θ c (Fin.castLE hj m)) := by
  obtain ⟨τ, τu, hτ, hτu, h0, htri, hform⟩ := tangentMap_eq hTC hV hT hiso hP hj ht S g hg a ha hga
  set θ : (Fin n → P) → (Fin n → P) := fun b m => a m + evalAt (fun i => g (b i)) (τ m) with hθ
  have hgb : ∀ b : Fin n → P, IsInDomain b → IsInDomain fun i => g (b i) := fun b hb i => by rw [hg]; exact hb i
  have hin : ∀ b, IsInDomain b → IsInDomain (θ b) := fun b hb m =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (ha m) (mem_domain_eval hτ (hgb b hb) m))
  have hev : ∀ b, IsInDomain b → ∀ h : S.M, g (evalAt b (S.Φ h)) = evalAt (θ b) (S.Φ h) := fun b hb h =>
    evalAt_section_eq_sum hτ h0 ha g hg (hasBoundedCoeffs_Phi S h) (hform h) hb
  have hbase : ∀ b m, θ b (Fin.castLE hj m) =
      a (Fin.castLE hj m) + evalAt (fun i => g (b (Fin.castLE hj i))) (τu m) := by
    intro b m; simp only [hθ]; rw [htri m, evalAt_lift]
  refine ⟨θ, fun b hb => ⟨hin b hb, hev b hb⟩,
    fun b b' hb hb' hbb => D.uniq _ _ hb' (hin b hb) (fun h => (hbb h).symm.trans (hev b hb h)),
    fun b c hb hc => ⟨fun hbc m => ?_, fun hθbc m => ?_⟩⟩
  · rw [hbase, hbase]; congr 2; funext i; rw [hbc i]
  · obtain ⟨σ', hσ, hσ1, -⟩ := SeriesComposition.isAutomorphism_inv hτu
    have hrec : ∀ z : Fin j → P, IsInDomain z → ∀ m, z m = evalAt (fun i => evalAt z (τu i)) (σ' m) := by
      intro z hz m
      rw [← eval_comp hτu hz (hσ.1 m).1.isBounded, hσ1, SeriesComposition.eval_X]
    have hzb : IsInDomain fun i => g (b (Fin.castLE hj i)) := fun i => hgb b hb _
    have hzc : IsInDomain fun i => g (c (Fin.castLE hj i)) := fun i => hgb c hc _
    have heq : (fun i => evalAt (fun i => g (b (Fin.castLE hj i))) (τu i)) =
        fun i => evalAt (fun i => g (c (Fin.castLE hj i))) (τu i) := by
      funext i; have := hθbc i; rw [hbase, hbase] at this; exact add_left_cancel this
    have : g (b (Fin.castLE hj m)) = g (c (Fin.castLE hj m)) := by
      have e1 := hrec _ hzb m; have e2 := hrec _ hzc m
      rw [e1, e2, heq]
    exact g.injective this

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

omit [Algebra k P] in
lemma evalAt_sum_smul {σ : Type} [LinearOrder σ] [Finite σ] {w : σ → P} (hw : ∀ m, ‖w m‖ < 1)
    {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries σ P) (hf : ∀ s, IsBounded (f s)) :
    evalAt w (∑ s, c s • f s) = ∑ s, c s * evalAt w (f s) := by
  simp only [SeriesComposition.eval_eq_tsum, map_sum, coeff_smul, Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum (fun s _ => (SeriesComposition.summable_eval hw (hf s)).mul_left (c s))]
  congr 1; funext s; exact tsum_mul_left

lemma evalAt_block (S : ChartPredatum p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : IsInDomain y) {w : valuationVector n j → P}
    (hw : ∀ v, ‖w v‖ < 1) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    evalAt w (∑ s, c s • fiberAt hj y (S.Φ (h s))) = ∑ s, c s * evalAt (join hj y w) (S.Φ (h s)) := by
  rw [evalAt_sum_smul hw c _ fun s => hasBoundedCoeffs_fiberAt hj hy (hasBoundedCoeffs_Phi S _)]
  congr 1; funext s; rw [evalAt_fiber hj hy hw (hasBoundedCoeffs_Phi S _)]

lemma isBounded_block (S : ChartPredatum p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : IsInDomain y) {r : ℕ} (c : Fin r → P)
    (h : Fin r → S.M) : IsBounded (∑ s, c s • fiberAt hj y (S.Φ (h s))) :=
  SeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => SeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt hj hy (hasBoundedCoeffs_Phi S _))

lemma block_le (S : ChartPredatum p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : IsInDomain y) {w : valuationVector n j → P}
    (hw : ∀ v, ‖w v‖ < 1) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    ‖∑ s, c s * evalAt (join hj y w) (S.Φ (h s))‖ ≤ blockBound S hj y c h := by
  unfold blockBound
  rw [← evalAt_block S hj hy hw c h]
  exact SeriesComposition.norm_eval_le (fun m => (hw m).le) _ (isBounded_block S hj hy c h)

lemma le_block (hP : LargeAction k P) (S : ChartPredatum p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : IsInDomain y) {r : ℕ}
    (c : Fin r → P) (h : Fin r → S.M) {W : ℝ}
    (hW : ∀ w : valuationVector n j → P, (∀ v, ‖w v‖ < 1) → ‖∑ s, c s * evalAt (join hj y w) (S.Φ (h s))‖ ≤ W) :
    blockBound S hj y c h ≤ W := by
  unfold blockBound
  exact supNorm_le_of_forall_evalAt hP (isBounded_block S hj hy c h) fun w hw => by
    rw [evalAt_block S hj hy hw c h]; exact hW w hw

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

omit [CompleteSpace P] in
lemma sum_section (g : P ≃ₐ[k] P) {r : ℕ} (x e : Fin r → P) :
    g (∑ s, x s * e s) = ∑ s, g (x s) * g (e s) := by simp [map_sum, map_mul]

theorem exists_block_decomposition (hP : LargeAction k P) (S : ChartPredatum p η t j) (hj : j ≤ n) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (θ θ' : (Fin n → P) → (Fin n → P))
    (hθ : ∀ b, IsInDomain b → IsInDomain (θ b) ∧ ∀ h : S.M, g (evalAt b (S.Φ h)) = evalAt (θ b) (S.Φ h))
    (hθu : ∀ b b', IsInDomain b → IsInDomain b' → (∀ h : S.M, g (evalAt b (S.Φ h)) = evalAt b' (S.Φ h)) → b' = θ b)
    (hθi : ∀ b c, IsInDomain b → IsInDomain c → ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔
        ∀ m, θ b (Fin.castLE hj m) = θ c (Fin.castLE hj m)))
    (hθ' : ∀ b, IsInDomain b → IsInDomain (θ' b) ∧ ∀ h : S.M, g.symm (evalAt b (S.Φ h)) = evalAt (θ' b) (S.Φ h))
    (b : Fin n → P) (hb : IsInDomain b) (r : ℕ) (x : Fin r → P) (h : Fin r → S.M) :
    blockBound S hj (fun m => θ b (Fin.castLE hj m)) (fun s => g (x s)) h =
      blockBound S hj (fun m => b (Fin.castLE hj m)) x h := by
  have hy : IsInDomain fun m => b (Fin.castLE hj m) := fun m => hb _
  have hy' : IsInDomain fun m => θ b (Fin.castLE hj m) := fun m => (hθ b hb).1 _
  apply le_antisymm
  · apply le_block hP S hj hy'
    intro w' hw'
    set c' := join hj (fun m => θ b (Fin.castLE hj m)) w'
    have hc' : IsInDomain c' := mem_domain_join hj hy' hw'
    obtain ⟨hcs, hevs⟩ := hθ' c' hc'
    set cs := θ' c'
    have hgs : ∀ h : S.M, g (evalAt cs (S.Φ h)) = evalAt c' (S.Φ h) := fun h => by
      rw [← hevs h, AlgEquiv.apply_symm_apply]
    have hθcs : c' = θ cs := hθu cs c' hcs hc' hgs
    have hbase : ∀ m, b (Fin.castLE hj m) = cs (Fin.castLE hj m) :=
      (hθi b cs hb hcs).2 fun m => by
        rw [← hθcs]; exact (join_castLE hj (fun m => θ b (Fin.castLE hj m)) w' m).symm
    have hcsj : cs = join hj (fun m => b (Fin.castLE hj m)) (fun v => cs v.1) := by
      conv_lhs => rw [← join_self hj cs]
      congr 1; funext m; exact (hbase m).symm
    have e : ∑ s, g (x s) * evalAt c' (S.Φ (h s)) = g (∑ s, x s * evalAt cs (S.Φ (h s))) := by
      rw [sum_section]; congr 1; funext s; rw [hgs]
    rw [e, hg]
    have := block_le S hj hy (w := fun v => cs v.1) (fun v => hcs _) x h
    rwa [← hcsj] at this
  · apply le_block hP S hj hy
    intro w hw
    set c := join hj (fun m => b (Fin.castLE hj m)) w
    have hc : IsInDomain c := mem_domain_join hj hy hw
    obtain ⟨hθc, hevc⟩ := hθ c hc
    have hbase : ∀ m, θ c (Fin.castLE hj m) = θ b (Fin.castLE hj m) :=
      (hθi c b hc hb).1 fun m => join_castLE hj (fun m => b (Fin.castLE hj m)) w m
    have hcj : θ c = join hj (fun m => θ b (Fin.castLE hj m)) (fun v => θ c v.1) := by
      conv_lhs => rw [← join_self hj (θ c)]
      congr 1; funext m; exact hbase m
    have e : g (∑ s, x s * evalAt c (S.Φ (h s))) = ∑ s, g (x s) * evalAt (θ c) (S.Φ (h s)) := by
      rw [sum_section]; congr 1; funext s; rw [hevc]
    rw [← hg, e]
    have := block_le S hj hy' (w := fun v => θ c v.1) (fun v => hθc _) (fun s => g (x s)) h
    rwa [← hcj] at this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BlockJoin
