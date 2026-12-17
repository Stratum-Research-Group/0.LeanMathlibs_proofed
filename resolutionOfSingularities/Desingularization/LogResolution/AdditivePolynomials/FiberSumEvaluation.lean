import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.ModelPoints
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

theorem exists_polydisc_map_evalTsum_seriesMap (hTC : TangentModelsDifferByTriangularAut k p) {v : Valuation K ℝ≥0} (G : GroundField p K v) (hV : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1)
    (hT : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v) (hiso : ∀ g, ‖η g‖ = v g) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hj : j ≤ n) (ht : IsSeparatingBasis k t) (S : TangentModelData p η t j)
    (D : ModelPointsCondition S) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hga : ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) :
    ∃ θ : (Fin n → P) → (Fin n → P),
      (∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (θ b) ∧ ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (θ b) (S.Φ h)) ∧
      (∀ b b', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' → (∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h)) → b' = θ b) ∧
      ∀ b c, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔
        ∀ m, θ b (Fin.castLE hj m) = θ c (Fin.castLE hj m)) := by
  obtain ⟨τ, τu, hτ, hτu, h0, htri, hform⟩ := exists_isPolydiscAutomorphism_map_seriesMap hTC G hV hT hiso hsm hP hj ht S g hg a ha hga
  set θ : (Fin n → P) → (Fin n → P) := fun b m => a m + Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b i)) (τ m) with hθ
  have hgb : ∀ b : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (b i) := fun b hb i => by
    rw [hg]; exact hb i
  have hin : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (θ b) := fun b hb m =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (ha m) (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hτ (hgb b hb) m))
  have hev : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (θ b) (S.Φ h) :=
    fun b hb h => map_evalTsum_of_map_eq_subst_comp hτ h0 ha g hg (hasBoundedCoeffs_seriesMap S h) (hform h) hb
  have hbase : ∀ b m, θ b (Fin.castLE hj m) =
      a (Fin.castLE hj m) + Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b (Fin.castLE hj i))) (τu m) := by
    intro b m
    simp only [hθ]
    rw [htri m, evalTsum_baseToAll]
  refine ⟨θ, fun b hb => ⟨hin b hb, hev b hb⟩,
    fun b b' hb hb' hbb => D.uniq _ _ hb' (hin b hb) (fun h => (hbb h).symm.trans (hev b hb h)),
    fun b c hb hc => ⟨fun hbc m => ?_, fun hθbc m => ?_⟩⟩
  · rw [hbase, hbase]
    congr 2
    funext i
    rw [hbc i]
  · obtain ⟨σ', hσ, hσ1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτu
    have hrec : ∀ z : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ m, z m = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (τu i)) (σ' m) := by
      intro z hz m
      rw [← evalTsum_comp hτu hz (hσ.1 m).1.hasBoundedCoeffs, hσ1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hzb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (b (Fin.castLE hj i)) := fun i => hgb b hb _
    have hzc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (c (Fin.castLE hj i)) := fun i => hgb c hc _
    have heq : (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b (Fin.castLE hj i))) (τu i)) =
        fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (c (Fin.castLE hj i))) (τu i) := by
      funext i
      have := hθbc i
      rw [hbase, hbase] at this
      exact add_left_cancel this
    have hgbc : g (b (Fin.castLE hj m)) = g (c (Fin.castLE hj m)) := by
      have e1 := hrec _ hzb m
      have e2 := hrec _ hzc m
      rw [e1, e2, heq]
    exact g.injective hgbc

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

omit [Algebra k P] in
lemma evalTsum_sum_smul {σ : Type} [LinearOrder σ] [Finite σ] {w : σ → P} (hw : ∀ m, ‖w m‖ < 1)
    {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries σ P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (∑ s, c s • f s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum w (f s) := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_sum, coeff_smul, Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum (fun s _ => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hw (hf s)).mul_left (c s))]
  congr 1
  funext s
  exact tsum_mul_left

lemma evalTsum_sum_smul_fiberAt (S : TangentModelData p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P}
    (hw : ∀ v, ‖w v‖ < 1) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (∑ s, c s • restrictToFiberAt hj y (S.Φ (h s))) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (joinCoords hj y w) (S.Φ (h s)) := by
  rw [evalTsum_sum_smul hw c _ fun s => hasBoundedCoeffs_fiberAt hj hy (hasBoundedCoeffs_seriesMap S _)]
  congr 1
  funext s
  rw [evalTsum_fiberAt hj hy hw (hasBoundedCoeffs_seriesMap S _)]

lemma hasBoundedCoeffs_sum_smul_fiberAt (S : TangentModelData p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {r : ℕ} (c : Fin r → P)
    (h : Fin r → S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • restrictToFiberAt hj y (S.Φ (h s))) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt hj hy (hasBoundedCoeffs_seriesMap S _))

lemma norm_sum_mul_evalTsum_joinCoords_le_blockNorm (S : TangentModelData p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P}
    (hw : ∀ v, ‖w v‖ < 1) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (joinCoords hj y w) (S.Φ (h s))‖ ≤ blockNorm S hj y c h := by
  unfold blockNorm
  rw [← evalTsum_sum_smul_fiberAt S hj hy hw c h]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hw m).le) _ (hasBoundedCoeffs_sum_smul_fiberAt S hj hy c h)

lemma blockNorm_le_of_forall_norm_le (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p η t j) (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {r : ℕ}
    (c : Fin r → P) (h : Fin r → S.M) {W : ℝ}
    (hW : ∀ w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P, (∀ v, ‖w v‖ < 1) → ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (joinCoords hj y w) (S.Φ (h s))‖ ≤ W) :
    blockNorm S hj y c h ≤ W := by
  unfold blockNorm
  exact supNorm_le_of_forall_norm_evalTsum_le hP (hasBoundedCoeffs_sum_smul_fiberAt S hj hy c h) fun w hw => by
    rw [evalTsum_sum_smul_fiberAt S hj hy hw c h]
    exact hW w hw

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

omit [CompleteSpace P] in
lemma map_sum_mul (g : P ≃ₐ[k] P) {r : ℕ} (x e : Fin r → P) :
    g (∑ s, x s * e s) = ∑ s, g (x s) * g (e s) := by
  simp [map_sum, map_mul]

theorem blockNorm_image_eq (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : TangentModelData p η t j) (hj : j ≤ n) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (θ θ' : (Fin n → P) → (Fin n → P))
    (hθ : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (θ b) ∧ ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (θ b) (S.Φ h))
    (hθu : ∀ b b', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' → (∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h)) → b' = θ b)
    (hθi : ∀ b c, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔
        ∀ m, θ b (Fin.castLE hj m) = θ c (Fin.castLE hj m)))
    (hθ' : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (θ' b) ∧ ∀ h : S.M, g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (θ' b) (S.Φ h))
    (b : Fin n → P) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (r : ℕ) (x : Fin r → P) (h : Fin r → S.M) :
    blockNorm S hj (fun m => θ b (Fin.castLE hj m)) (fun s => g (x s)) h =
      blockNorm S hj (fun m => b (Fin.castLE hj m)) x h := by
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => b (Fin.castLE hj m) := fun m => hb _
  have hy' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => θ b (Fin.castLE hj m) := fun m => (hθ b hb).1 _
  apply le_antisymm
  · apply blockNorm_le_of_forall_norm_le hP S hj hy'
    intro w' hw'
    set c' := joinCoords hj (fun m => θ b (Fin.castLE hj m)) w'
    have hc' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c' := norm_joinCoords_lt_one hj hy' hw'
    obtain ⟨hcs, hevs⟩ := hθ' c' hc'
    set cs := θ' c'
    have hgs : ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum cs (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (S.Φ h) := fun h => by
      rw [← hevs h, AlgEquiv.apply_symm_apply]
    have hθcs : c' = θ cs := hθu cs c' hcs hc' hgs
    have hbase : ∀ m, b (Fin.castLE hj m) = cs (Fin.castLE hj m) :=
      (hθi b cs hb hcs).2 fun m => by
        rw [← hθcs]
        exact (joinCoords_castLE hj (fun m => θ b (Fin.castLE hj m)) w' m).symm
    have hcsj : cs = joinCoords hj (fun m => b (Fin.castLE hj m)) (fun v => cs v.1) := by
      conv_lhs => rw [← joinCoords_self hj cs]
      congr 1
      funext m
      exact (hbase m).symm
    have e : ∑ s, g (x s) * Desingularization.NonarchimedeanAnalysis.evalTsum c' (S.Φ (h s)) = g (∑ s, x s * Desingularization.NonarchimedeanAnalysis.evalTsum cs (S.Φ (h s))) := by
      rw [map_sum_mul]
      congr 1
      funext s
      rw [hgs]
    rw [e, hg]
    have hle := norm_sum_mul_evalTsum_joinCoords_le_blockNorm S hj hy (w := fun v => cs v.1) (fun v => hcs _) x h
    rwa [← hcsj] at hle
  · apply blockNorm_le_of_forall_norm_le hP S hj hy
    intro w hw
    set c := joinCoords hj (fun m => b (Fin.castLE hj m)) w
    have hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c := norm_joinCoords_lt_one hj hy hw
    obtain ⟨hθc, hevc⟩ := hθ c hc
    have hbase : ∀ m, θ c (Fin.castLE hj m) = θ b (Fin.castLE hj m) :=
      (hθi c b hc hb).1 fun m => joinCoords_castLE hj (fun m => b (Fin.castLE hj m)) w m
    have hcj : θ c = joinCoords hj (fun m => θ b (Fin.castLE hj m)) (fun v => θ c v.1) := by
      conv_lhs => rw [← joinCoords_self hj (θ c)]
      congr 1
      funext m
      exact hbase m
    have e : g (∑ s, x s * Desingularization.NonarchimedeanAnalysis.evalTsum c (S.Φ (h s))) = ∑ s, g (x s) * Desingularization.NonarchimedeanAnalysis.evalTsum (θ c) (S.Φ (h s)) := by
      rw [map_sum_mul]
      congr 1
      funext s
      rw [hevc]
    rw [← hg, e]
    have hle := norm_sum_mul_evalTsum_joinCoords_le_blockNorm S hj hy' (w := fun v => θ c v.1) (fun v => hθc _) (fun s => g (x s)) h
    rwa [← hcj] at hle

end
end Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates
