import Desingularization.SemistableReduction.InitialFrames.OrthonormalFiberGenerators
import Desingularization.SemistableReduction.TaylorPolydiscs.ExponentSplitting
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem

section
variable {Q : Type u} [NormedField Q] {n j : ℕ}

def joinPoint (a : Fin j → Q) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else b ⟨m, not_lt.1 h⟩

lemma joinPoint_castLE (hj : j ≤ n) (a : Fin j → Q) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q) (m : Fin j) :
    joinPoint a b (Fin.castLE hj m) = a m := by
  simp only [joinPoint, Fin.coe_castLE, m.2, dif_pos]

lemma joinPoint_vertical (a : Fin j → Q) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q) (l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : joinPoint a b l.1 = b l := by
  simp only [joinPoint, dif_neg (not_lt.2 l.2)]

lemma eq_joinPoint_restrict (hj : j ≤ n) (x : Fin n → Q) :
    x = joinPoint (fun m => x (Fin.castLE hj m)) (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => x l.1) := by
  funext m
  by_cases h : (m : ℕ) < j
  · simp only [joinPoint, dif_pos h]; rfl
  · simp only [joinPoint, dif_neg h]

lemma norm_joinPoint_lt_one {a : Fin j → Q} {b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q} (ha : ∀ m, ‖a m‖ < 1) (hb : ∀ l, ‖b l‖ < 1) (m : Fin n) :
    ‖joinPoint a b m‖ < 1 := by
  unfold joinPoint; split_ifs <;> simp_all

lemma mono_mapDomain {σ τ : Type} (f : σ → τ) (x : τ → Q) (J : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x (Finsupp.mapDomain f J) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => x (f m)) J := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma mono_joinPoint_combineExponents (hj : j ≤ n) (a : Fin j → Q) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (joinPoint a b) (combineExponents hj J I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a J * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I := by
  rw [combineExponents, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, mono_mapDomain, mono_mapDomain]
  congr 1
  · congr 1; funext m; exact joinPoint_castLE hj a b m
  · congr 1; funext l; exact joinPoint_vertical a b l

noncomputable def exponentSplitEquiv (hj : j ≤ n) : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) × (Fin j →₀ ℕ) ≃ (Fin n →₀ ℕ) where
  toFun p := combineExponents hj p.2 p.1
  invFun K := (frameExponent j K, baseExponent hj K)
  left_inv p := by simp [frameExponent_combineExponents, baseExponent_combineExponents]
  right_inv K := combineExponents_baseExponent_frameExponent hj K

variable [IsUltrametricDist Q] [CompleteSpace Q]

theorem evalTsum_fiberAt (hj : j ≤ n) {a : Fin j → Q} {b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q} (ha : ∀ m, ‖a m‖ < 1)
    (hb : ∀ l, ‖b l‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (AffinoidFrames.restrictFiberAt hj a f) = Desingularization.NonarchimedeanAnalysis.evalTsum (joinPoint a b) f := by
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (norm_joinPoint_lt_one ha hb) hf
  set t : (Fin n →₀ ℕ) → Q := fun K => coeff K f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (joinPoint a b) K with ht
  have hs' : Summable (t ∘ exponentSplitEquiv hj) := (Equiv.summable_iff (exponentSplitEquiv hj)).2 hs
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq (joinPoint a b), ← Equiv.tsum_eq (exponentSplitEquiv hj)]
  rw [show (∑' c, coeff (exponentSplitEquiv hj c) f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (joinPoint a b) (exponentSplitEquiv hj c)) = ∑' c, (t ∘ exponentSplitEquiv hj) c from rfl,
    hs'.tsum_prod' fun I => hs'.comp_injective (Prod.mk_right_injective I)]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  rw [show coeff I (AffinoidFrames.restrictFiberAt hj a f) = Desingularization.NonarchimedeanAnalysis.evalTsum a (AffinoidFrames.frameCoeff hj f I) from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_right]
  congr 1; funext J
  simp only [Function.comp_apply, ht, exponentSplitEquiv, Equiv.coe_fn_mk, mono_joinPoint_combineExponents]
  rw [show coeff J (AffinoidFrames.frameCoeff hj f I) = coeff (combineExponents hj J I) f from rfl]
  ring

lemma mono_comp_ringHom {σ : Type} (i : Q →+* Q) (a : σ → Q) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => i (a m)) I = i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma evalAt_map_of_isometry {σ : Type} [LinearOrder σ] [Finite σ] (i : Q →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    {a : σ → Q} (ha : ∀ m, ‖a m‖ < 1) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (a m)) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hf).hasSum).map i.toAddMonoidHom hc
  have h2 : i (Desingularization.NonarchimedeanAnalysis.evalTsum a f) = ∑' I, i (coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) := h.tsum_eq.symm
  rw [h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  rw [coeff_map, mono_comp_ringHom, map_mul]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n j : ℕ}

lemma hasBoundedCoeffs_fiberCoeff (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (AffinoidFrames.frameCoeff hj f I) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun J => hC _⟩

lemma hasBoundedCoeffs_fiberAt (hj : j ≤ n) {a : Fin j → Q} (ha : ∀ m, ‖a m‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (AffinoidFrames.restrictFiberAt hj a f) := by
  refine ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun I => ?_⟩
  show ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (AffinoidFrames.frameCoeff hj f I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha m).le) _ (hasBoundedCoeffs_fiberCoeff hj hf I)).trans ?_
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _

lemma evalAt_sum_smul {σ : Type} [LinearOrder σ] [Finite σ] {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {r : ℕ}
    (c : Fin r → Q) (G : Fin r → MvPowerSeries σ Q) (hG : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G s)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ s, c s • G s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum b (G s) := by
  have h := hasSum_sum (s := Finset.univ) fun s _ => ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hb (hG s)).hasSum).mul_left (c s)
  have h2 : ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum b (G s) =
      ∑ s, c s * ∑' I, coeff I (G s) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I := rfl
  rw [h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← h.tsum_eq]
  congr 1; funext I
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_smul, smul_eq_mul, mul_assoc]

lemma evalAt_cmp_of_isAut {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m)) f := by
  obtain ⟨ρ1, h10, h11, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, hx2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (hx2 m).trans (le_max_right _ _)) hf

lemma inD_evalAt_of_isAut {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m) := by
  obtain ⟨ρ1, h10, h11, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, hx2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  intro m
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun m => (hx2 m).trans (le_max_right _ _)) m).trans_lt (max_lt h11 h21)

lemma evalAt_comp_inverse_eq {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ')
    (hc : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (τ m) = X m) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m' => Desingularization.NonarchimedeanAnalysis.evalTsum x (τ' m')) (τ m)) = x := by
  funext m
  rw [← evalAt_cmp_of_isAut hτ' hx ((hτ.1 m).1.hasBoundedCoeffs), hc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalAt_joinPoint_extendVars (hj : j ≤ n) {a : Fin j → Q} {b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q} (ha : ∀ m, ‖a m‖ < 1)
    (hb : ∀ l, ‖b l‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum (joinPoint a b) (AffinoidFrames.extendVars hj f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  have hup : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (AffinoidFrames.extendVars hj f) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨max C 0, fun K => ?_⟩
    rw [ArtinSchreierDiscs.BaseChangeJacobian.extendVars_eq_rename]
    by_cases hK : ∃ x, Finsupp.embDomain (ArtinSchreierDiscs.BaseChangeJacobian.baseEmbedding hj) x = K
    · obtain ⟨x, rfl⟩ := hK
      rw [coeff_embDomain_rename]; exact (hC x).trans (le_max_left _ _)
    · rw [coeff_rename_eq_zero, norm_zero]; exact le_max_right _ _
      rintro ⟨x, hx⟩; exact hK ⟨x, by rw [Finsupp.embDomain_eq_mapDomain]; exact hx⟩
  rw [← evalTsum_fiberAt hj ha hb hup]
  have : AffinoidFrames.restrictFiberAt hj a (AffinoidFrames.extendVars hj f) = C (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
    ext I
    rw [coeff_C]
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (AffinoidFrames.frameCoeff hj (AffinoidFrames.extendVars hj f) I) = _
    split_ifs with hI
    · subst hI
      rw [ArtinSchreierDiscs.BaseChangeJacobian.fiberCoeff_zero_eq_killCompl_baseEmbedding, ArtinSchreierDiscs.BaseChangeJacobian.extendVars_eq_rename, killCompl_rename_app]
    · have : AffinoidFrames.frameCoeff hj (AffinoidFrames.extendVars hj f) I = 0 := by
        ext J
        show coeff (combineExponents hj J I) (AffinoidFrames.extendVars hj f) = 0
        rw [ArtinSchreierDiscs.BaseChangeJacobian.extendVars_eq_rename, coeff_rename_eq_zero]
        rintro ⟨x, hx⟩
        obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
          by_contra h; push Not at h; exact hI (Finsupp.ext h)
        have h1 := congrArg (fun K : Fin n →₀ ℕ => K l.1) hx
        simp only [combineExponents_apply_frameIndex] at h1
        rw [Finsupp.mapDomain_of_notMem_range] at h1
        · exact hl h1.symm
        · rintro ⟨y, hy⟩
          have := l.2; rw [← hy] at this; exact absurd y.2 (not_lt.2 this)
      rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
