import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ConjugacyPartition
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BlockDecomposition
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations

section
variable {Q : Type u} [NormedField Q] {n j : ℕ}

def point (a : Fin j → Q) (b : valuationVector n j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else b ⟨m, not_lt.1 h⟩

lemma point_base (hj : j ≤ n) (a : Fin j → Q) (b : valuationVector n j → Q) (m : Fin j) :
    point a b (Fin.castLE hj m) = a m := by
  simp only [point, Fin.coe_castLE, m.2, dif_pos]

lemma point_translate (a : Fin j → Q) (b : valuationVector n j → Q) (l : valuationVector n j) : point a b l.1 = b l := by
  simp only [point, dif_neg (not_lt.2 l.2)]

lemma point_sumElim (hj : j ≤ n) (x : Fin n → Q) :
    x = point (fun m => x (Fin.castLE hj m)) (fun l : valuationVector n j => x l.1) := by
  funext m
  by_cases h : (m : ℕ) < j
  · simp only [point, dif_pos h]; rfl
  · simp only [point, dif_neg h]

lemma point_mem_domain {a : Fin j → Q} {b : valuationVector n j → Q} (ha : ∀ m, ‖a m‖ < 1) (hb : ∀ l, ‖b l‖ < 1) (m : Fin n) :
    ‖point a b m‖ < 1 := by
  unfold point; split_ifs <;> simp_all

lemma monotone_mapDomain {σ τ : Type} (f : σ → τ) (x : τ → Q) (J : σ →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x (Finsupp.mapDomain f J) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => x (f m)) J := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monotone_piecewise (hj : j ≤ n) (a : Fin j → Q) (b : valuationVector n j → Q) (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (point a b) (glue hj J I) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a J * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I := by
  rw [glue, monomial_add, monotone_mapDomain, monotone_mapDomain]
  congr 1
  · congr 1; funext m; exact point_base hj a b m
  · congr 1; funext l; exact point_translate a b l

noncomputable def generalLinearEquiv (hj : j ≤ n) : (valuationVector n j →₀ ℕ) × (Fin j →₀ ℕ) ≃ (Fin n →₀ ℕ) where
  toFun p := glue hj p.2 p.1
  invFun K := (valuationPart j K, unitPart hj K)
  left_inv p := by simp [sndBlock_combine, fstBlock_combine]
  right_inv K := combine_fstBlock_sndBlock hj K

variable [IsUltrametricDist Q] [CompleteSpace Q]

theorem eval_fiber (hj : j ≤ n) {a : Fin j → Q} {b : valuationVector n j → Q} (ha : ∀ m, ‖a m‖ < 1)
    (hb : ∀ l, ‖b l‖ < 1) {f : series n Q} (hf : IsBounded f) :
    evalAt b (AffineSemistableModels.fiberAt hj a f) = evalAt (point a b) f := by
  have hs := summable_eval (point_mem_domain ha hb) hf
  set t : (Fin n →₀ ℕ) → Q := fun K => coeff K f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (point a b) K with ht
  have hs' : Summable (t ∘ generalLinearEquiv hj) := (Equiv.summable_iff (generalLinearEquiv hj)).2 hs
  rw [eval_eq_tsum (point a b), ← Equiv.tsum_eq (generalLinearEquiv hj)]
  rw [show (∑' c, coeff (generalLinearEquiv hj c) f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (point a b) (generalLinearEquiv hj c)) = ∑' c, (t ∘ generalLinearEquiv hj) c from rfl,
    hs'.tsum_prod' fun I => hs'.comp_injective (Prod.mk_right_injective I)]
  rw [eval_eq_tsum]
  congr 1; funext I
  rw [show coeff I (AffineSemistableModels.fiberAt hj a f) = evalAt a (AffineSemistableModels.coordinateValuation hj f I) from rfl, eval_eq_tsum, ← tsum_mul_right]
  congr 1; funext J
  simp only [Function.comp_apply, ht, generalLinearEquiv, Equiv.coe_fn_mk, monotone_piecewise]
  rw [show coeff J (AffineSemistableModels.coordinateValuation hj f I) = coeff (glue hj J I) f from rfl]
  ring

lemma monotone_map {σ : Type} (i : Q →+* Q) (a : σ → Q) (I : σ →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => i (a m)) I = i (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) := by
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

lemma eval_map {σ : Type} [LinearOrder σ] [Finite σ] (i : Q →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    {a : σ → Q} (ha : ∀ m, ‖a m‖ < 1) {f : MvPowerSeries σ Q} (hf : IsBounded f) :
    evalAt (fun m => i (a m)) (map i f) = i (evalAt a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((summable_eval ha hf).hasSum).map i.toAddMonoidHom hc
  have h2 : i (evalAt a f) = ∑' I, i (coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) := h.tsum_eq.symm
  rw [h2, eval_eq_tsum]
  congr 1; funext I
  rw [coeff_map, monotone_map, map_mul]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n j : ℕ}

lemma bdd_coeffVector (hj : j ≤ n) {f : series n Q} (hf : IsBounded f) (I : valuationVector n j →₀ ℕ) : IsBounded (AffineSemistableModels.coordinateValuation hj f I) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun J => hC _⟩

lemma bdd_fiber (hj : j ≤ n) {a : Fin j → Q} (ha : ∀ m, ‖a m‖ < 1) {f : series n Q} (hf : IsBounded f) :
    IsBounded (AffineSemistableModels.fiberAt hj a f) := by
  refine ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f, fun I => ?_⟩
  show ‖evalAt a (AffineSemistableModels.coordinateValuation hj f I)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f
  refine (norm_eval_le (fun m => (ha m).le) _ (bdd_coeffVector hj hf I)).trans ?_
  exact supNorm_le (supNorm_nonneg _) fun J => norm_coeff_le_supNorm hf _

lemma eval_sum_smul {σ : Type} [LinearOrder σ] [Finite σ] {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {r : ℕ}
    (c : Fin r → Q) (G : Fin r → MvPowerSeries σ Q) (hG : ∀ s, IsBounded (G s)) :
    evalAt b (∑ s, c s • G s) = ∑ s, c s * evalAt b (G s) := by
  have h := hasSum_sum (s := Finset.univ) fun s _ => ((summable_eval hb (hG s)).hasSum).mul_left (c s)
  have h2 : ∑ s, c s * evalAt b (G s) =
      ∑ s, c s * ∑' I, coeff I (G s) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I := rfl
  rw [h2, eval_eq_tsum, ← h.tsum_eq]
  congr 1; funext I
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_smul, smul_eq_mul, mul_assoc]

lemma eval_comp {τ : Fin j → series j Q} (hτ : IsAutomorphism τ) {x : Fin j → Q} (hx : IsInDomain x) {f : series j Q}
    (hf : IsBounded f) : evalAt x (comparison τ f) = evalAt (fun m => evalAt x (τ m)) f := by
  obtain ⟨ρ1, h10, h11, hA⟩ := isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ2, h20, h21, hx2⟩ := exists_radius hx
  exact evalAt_comp (isAdmissible_mono hA (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (hx2 m).trans (le_max_right _ _)) hf

lemma mem_domain_twist {τ : Fin j → series j Q} (hτ : IsAutomorphism τ) {x : Fin j → Q} (hx : IsInDomain x) :
    IsInDomain fun m => evalAt x (τ m) := by
  obtain ⟨ρ1, h10, h11, hA⟩ := isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ2, h20, h21, hx2⟩ := exists_radius hx
  intro m
  exact (norm_evalAt_le (isAdmissible_mono hA (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun m => (hx2 m).trans (le_max_right _ _)) m).trans_lt (max_lt h11 h21)

lemma point_comp {τ τ' : Fin j → series j Q} (hτ : IsAutomorphism τ) (hτ' : IsAutomorphism τ')
    (hc : ∀ m, comparison τ' (τ m) = X m) {x : Fin j → Q} (hx : IsInDomain x) :
    (fun m => evalAt (fun m' => evalAt x (τ' m')) (τ m)) = x := by
  funext m
  rw [← eval_comp hτ' hx ((hτ.1 m).1.isBounded), hc, eval_X]

lemma eval_lift_point (hj : j ≤ n) {a : Fin j → Q} {b : valuationVector n j → Q} (ha : ∀ m, ‖a m‖ < 1)
    (hb : ∀ l, ‖b l‖ < 1) {f : series j Q} (hf : IsBounded f) : evalAt (point a b) (AffineSemistableModels.chartLift hj f) = evalAt a f := by
  have hup : IsBounded (AffineSemistableModels.chartLift hj f) := by
    obtain ⟨C, hC⟩ := hf
    refine ⟨max C 0, fun K => ?_⟩
    rw [UniversalSplitting.JacobianInverse.lift_eq]
    by_cases hK : ∃ x, Finsupp.embDomain (UniversalSplitting.JacobianInverse.baseEmbedding hj) x = K
    · obtain ⟨x, rfl⟩ := hK
      rw [coeff_embDomain_rename]; exact (hC x).trans (le_max_left _ _)
    · rw [coeff_rename_eq_zero, norm_zero]; exact le_max_right _ _
      rintro ⟨x, hx⟩; exact hK ⟨x, by rw [Finsupp.embDomain_eq_mapDomain]; exact hx⟩
  rw [← eval_fiber hj ha hb hup]
  have : AffineSemistableModels.fiberAt hj a (AffineSemistableModels.chartLift hj f) = C (evalAt a f) := by
    ext I
    rw [coeff_C]
    show evalAt a (AffineSemistableModels.coordinateValuation hj (AffineSemistableModels.chartLift hj f) I) = _
    split_ifs with hI
    · subst hI
      rw [UniversalSplitting.JacobianInverse.valuationCoeff_zero, UniversalSplitting.JacobianInverse.lift_eq, killCompl_rename_app]
    · have : AffineSemistableModels.coordinateValuation hj (AffineSemistableModels.chartLift hj f) I = 0 := by
        ext J
        show coeff (glue hj J I) (AffineSemistableModels.chartLift hj f) = 0
        rw [UniversalSplitting.JacobianInverse.lift_eq, coeff_rename_eq_zero]
        rintro ⟨x, hx⟩
        obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
          by_contra h; push Not at h; exact hI (Finsupp.ext h)
        have h1 := congrArg (fun K : Fin n →₀ ℕ => K l.1) hx
        simp only [combine_apply_snd] at h1
        rw [Finsupp.mapDomain_of_notMem_range] at h1
        · exact hl h1.symm
        · rintro ⟨y, hy⟩
          have := l.2; rw [← hy] at this; exact absurd y.2 (not_lt.2 this)
      rw [this, eval_zero]
  rw [this, eval_C]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
