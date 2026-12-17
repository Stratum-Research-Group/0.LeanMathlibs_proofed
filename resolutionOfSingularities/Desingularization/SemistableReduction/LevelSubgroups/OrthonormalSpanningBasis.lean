import Desingularization.SemistableReduction.LevelSubgroups.AutomorphismExpansionBounds
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top)

structure OrthonormalSpanningBasis {r : ℕ} (h : Fin r → Y.S.M) where
  t' : ℕ
  ι : Fin t' → Fin r
  A : Matrix (Fin t') (Fin t') Y.Kj
  b : Fin t' → P
  hb : ∀ l, b l = ∑ l', (A l l' : P) * η (h (ι l'))
  orth : ContractiveEvaluation.IsOrthonormal Y.Kj b
  B : Fin r → Fin t' → P
  hB : ∀ s l, B s l ∈ Y.Kj
  hBe : ∀ s, η (h s) = ∑ l, B s l * b l

variable {Y}

lemma OrthonormalSpanningBasis.basisVec_mem (hT : TaylorProperties Y) {r : ℕ} {h : Fin r → Y.S.M} (O : OrthonormalSpanningBasis Y h) (l : Fin O.t') : O.b l ∈ Y.KKj := by
  rw [O.hb l]; exact Y.KKj.sum_mem fun l' _ => Y.KKj.mul_mem (Y.Kj_le (O.A l l').2) (hT.memK _)

lemma OrthonormalSpanningBasis.fiberAtZero_basisVec (hT : TaylorProperties Y) {r : ℕ} {h : Fin r → Y.S.M} (O : OrthonormalSpanningBasis Y h) (l : Fin O.t') :
    fiberAtZero Y ⟨O.b l, O.basisVec_mem hT l⟩ = ∑ l', (O.A l l' : P) • restrictFiberAt hj 0 (Y.S.Φ (h (O.ι l'))) := by
  have e : (⟨O.b l, O.basisVec_mem hT l⟩ : Y.KKj) = ∑ l', (⟨(O.A l l' : P), Y.Kj_le (O.A l l').2⟩ : Y.KKj) *
      ⟨η (h (O.ι l')), hT.memK _⟩ := by
    apply Subtype.ext; show O.b l = _; rw [O.hb l]; simp
  rw [e, fiberAtZero_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [fiberAtZero_mul_of_mem_levelField Y hT _ _ (O.A l l').2, fiberAtZero_embedding Y hT]

lemma OrthonormalSpanningBasis.fiberAt_zero_embedding_eq_sum (hT : TaylorProperties Y) {r : ℕ} {h : Fin r → Y.S.M} (O : OrthonormalSpanningBasis Y h) (s : Fin r) :
    restrictFiberAt hj 0 (Y.S.Φ (h s)) = ∑ l, O.B s l • fiberAtZero Y ⟨O.b l, O.basisVec_mem hT l⟩ := by
  rw [← fiberAtZero_embedding Y hT]
  have e : (⟨η (h s), hT.memK _⟩ : Y.KKj) = ∑ l, (⟨O.B s l, Y.Kj_le (O.hB s l)⟩ : Y.KKj) *
      ⟨O.b l, O.basisVec_mem hT l⟩ := by
    apply Subtype.ext; show η (h s) = _; rw [O.hBe s]; simp
  rw [e, fiberAtZero_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fiberAtZero_mul_of_mem_levelField Y hT _ _ (O.hB s l)]

lemma coeff_restrictFiber (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictToFrameVariables (j := j) F) = coeff (Finsupp.mapDomain Subtype.val I) F := rfl

variable [CompleteSpace P]

theorem OrthonormalSpanningBasis.fiberNorm_zero_eq (hT : TaylorProperties Y) {r : ℕ} {h : Fin r → Y.S.M} (O : OrthonormalSpanningBasis Y h) (x : Fin r → P) :
    fiberCombinationSupNorm Y.S hj 0 x h = ‖fun l => ∑ s, x s * O.B s l‖ := by
  set E : Fin O.t' → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P := fun l => fiberAtZero Y ⟨O.b l, O.basisVec_mem hT l⟩ with hEdef
  set y : Fin O.t' → P := fun l => ∑ s, x s * O.B s l with hy
  have hsum : ∑ s, x s • restrictFiberAt hj 0 (Y.S.Φ (h s)) = ∑ l, y l • E l := by
    simp_rw [O.fiberAt_zero_embedding_eq_sum hT, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [hy, Finset.sum_smul]
    rfl
  unfold fiberCombinationSupNorm
  rw [hsum]
  set H := ∑ l, y l • E l with hH
  have hE : ∀ l I, ‖coeff I (E l)‖ ≤ 1 := fun l I => (norm_coeff_fiberAtZero_le Y _ I).trans (O.orth.1 l)
  have hcoeffH : ∀ I, coeff I H = ∑ l, y l * coeff I (E l) := fun I => by
    rw [hH, map_sum]; simp [MvPowerSeries.coeff_smul]
  have hup : ∀ I, ‖coeff I H‖ ≤ ‖y‖ := fun I => by
    rw [hcoeffH]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun l _ => ?_
    rw [norm_mul]
    calc ‖y l‖ * ‖coeff I (E l)‖ ≤ ‖y l‖ * 1 := mul_le_mul_of_nonneg_left (hE l I) (norm_nonneg _)
      _ ≤ ‖y‖ := by rw [mul_one]; exact norm_le_pi_norm y l
  have hHbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H := ⟨_, hup⟩
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hup)
  refine (pi_norm_le_iff_of_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun l₀ => ?_
  obtain ⟨e, Ψ, ⟨c, hc, hc0, hcΨ⟩, hΨ⟩ := Y.Hj_over
  have hcart := Y.hull_cartesian O.t' (fun l => h (O.ι l)) O.A (fun yy a => by
      have := O.orth.2 (fun l => (yy l : P)) (fun l => (yy l).2) a
      simp only [O.hb] at this
      exact this) y l₀
  set G := ∑ b, y b • ∑ l, (O.A b l : P) • Y.Hj.ex (h (O.ι l)) with hG
  have hGbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (isBdd_expansion _ _))
  have hsub : subst c G = ∑ b, y b • ∑ l, (O.A b l : P) • Ψ (h (O.ι l)) := by
    rw [hG, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hc0)]
    simp only [map_sum, map_smul]
    simp only [coe_substAlgHom, hcΨ]
  have hco : ∀ I, coeff I (∑ b, y b • ∑ l, (O.A b l : P) • Ψ (h (O.ι l))) =
      coeff (Finsupp.mapDomain e I) H := fun I => by
    rw [hcoeffH]
    simp only [map_sum, MvPowerSeries.coeff_smul, hΨ, hEdef, O.fiberAtZero_basisVec hT, smul_eq_mul, coeff_restrictFiber, coeff_fiberAt_zero]
  have hGH : Desingularization.NonarchimedeanAnalysis.supNorm (subst c G) = Desingularization.NonarchimedeanAnalysis.supNorm H := by
    rw [hsub]
    unfold Desingularization.NonarchimedeanAnalysis.supNorm
    simp_rw [hco]
    have := (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun J => ‖coeff J H‖)
    simpa [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain] using this
  calc ‖y l₀‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := hcart
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (subst c G) := (supN_subst_of_isAut hc hc0 hGbd).symm
    _ = Desingularization.NonarchimedeanAnalysis.supNorm H := hGH
end
end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
