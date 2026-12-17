import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlmostOrthogonalPBasis
import Desingularization.SemistableReduction.LevelSubgroups.BaseVariableExtension
open MvPowerSeries
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma extendVars_C (hj : j ≤ n) (c : P) : extendVars hj (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := by
  classical
  ext I
  rw [coeff_extendVars, coeff_C]
  by_cases hI : SupportedInBase j I
  · rw [if_pos hI, coeff_C]
    by_cases h0 : I = 0
    · subst h0; rw [if_pos rfl, if_pos]; ext m; simp [restrictBase_apply]
    · rw [if_neg h0, if_neg]; intro h; apply h0; rw [← mapDomain_castLE_restrictBase hj hI, h, Finsupp.mapDomain_zero]
  · rw [if_neg hI, coeff_C, if_neg]; rintro rfl; exact hI (fun m hm => by simp at hm)

lemma monomialSubst_single {k : ℕ} (τ : Fin k → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries k P) (s : Fin k) (e : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single s e) = τ s ^ e := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst; exact Finsupp.prod_single_index (by simp)

lemma extendVars_injective (hj : j ≤ n) : Function.Injective (extendVars (P := P) hj) := by
  intro f g h; ext d; rw [← coeff_mapDomain_castLE_extendVars hj f d, h, coeff_mapDomain_castLE_extendVars]

lemma map_extendVars (hj : j ≤ n) (g : P →+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map g (extendVars hj f) = extendVars hj (map g f) := by
  ext I; rw [coeff_map, coeff_extendVars, coeff_extendVars]; split_ifs <;> simp [coeff_map]

lemma monomialSubst_mapDomain_castLE (hj : j ≤ n) (A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hA : ∀ m, A (Fin.castLE hj m) = extendVars hj (B m)) (d : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A (Finsupp.mapDomain (Fin.castLE hj) d) = extendVars hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst B d) := by
  classical
  induction d using Finsupp.induction with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, ← baseInclusionAlgHom_apply]
  | single_add a b f ha hb ih =>
    rw [Finsupp.mapDomain_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, ih, Finsupp.mapDomain_single,
      monomialSubst_single, monomialSubst_single, hA, ← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply, ← baseInclusionAlgHom_apply,
      map_mul, map_pow]

variable [CompleteSpace P]

lemma comp_extendVars (hj : j ≤ n) {A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hA : ∀ m, A (Fin.castLE hj m) = extendVars hj (B m)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (extendVars hj f) = extendVars hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp B f) := by
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, coeff_extendVars]
  rw [← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq (f := fun I =>
    coeff I (extendVars hj f) * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I))]
  · simp only [coeff_mapDomain_castLE_extendVars, monomialSubst_mapDomain_castLE hj A B hA]
    split_ifs with hJ
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
      congr 1; funext d; rw [coeff_extendVars, if_pos hJ]
    · simp [coeff_extendVars, hJ]
  · intro I hI
    rw [Function.mem_support] at hI
    by_cases h : SupportedInBase j I
    · exact ⟨restrictBase hj I, mapDomain_castLE_restrictBase hj h⟩
    · exact absurd (by rw [coeff_extendVars, if_neg h, zero_mul]) hI

lemma comp_C_add_X {ρ : ℝ} {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (c : P) (m : Fin n) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (C c + X m) = C c + τ m := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}

def extendByZero (c : Fin j → P) : Fin n → P := fun i => if h : (i : ℕ) < j then c ⟨i, h⟩ else 0

lemma extendByZero_castLE (hj : j ≤ n) (c : Fin j → P) (m : Fin j) : extendByZero (n := n) c (Fin.castLE hj m) = c m := by
  simp [extendByZero, m.2]

lemma norm_lt_one_extendByZero {c : Fin j → P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (extendByZero (n := n) c) := by
  intro i; unfold extendByZero; split_ifs
  · exact hc _
  · simp

lemma map_extendByZero (g : P →+* P) (c : Fin j → P) : (fun i => g (extendByZero (n := n) c i)) = extendByZero (fun m => g (c m)) := by
  funext i; unfold extendByZero; split_ifs <;> simp

lemma map_monomialEval {σ : Type} (g : P →+* P) (b : σ → P) (I : σ →₀ ℕ) :
    g (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun i => g (b i)) I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod; rw [map_prod]; simp [map_pow]

lemma eval_map {g : P →+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {b : Fin n → P} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b i)) (map g f) = g (Desingularization.NonarchimedeanAnalysis.evalTsum b f) := by
  have hcont : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hb hf).hasSum.map g hcont).tsum_eq.symm]
  congr 1; funext I
  simp only [Function.comp, map_mul, coeff_map, map_monomialEval]

lemma monomialEval_extendByZero_mapDomain (hj : j ≤ n) (c : Fin j → P) (d : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (extendByZero (n := n) c) (Finsupp.mapDomain (Fin.castLE hj) d) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval c d := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [extendByZero_castLE]

lemma eval_extendVars_extendByZero (hj : j ≤ n) (c : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero (n := n) c) (extendVars hj f) = Desingularization.NonarchimedeanAnalysis.evalTsum c f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq,
    ← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq (f := fun I =>
      coeff I (extendVars hj f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (extendByZero (n := n) c) I)]
  · simp only [coeff_mapDomain_castLE_extendVars, monomialEval_extendByZero_mapDomain]
  · intro I hI
    rw [Function.mem_support] at hI
    by_cases h : SupportedInBase j I
    · exact ⟨restrictBase hj I, mapDomain_castLE_restrictBase hj h⟩
    · exact absurd (by rw [coeff_extendVars, if_neg h, zero_mul]) hI

end

end Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity
