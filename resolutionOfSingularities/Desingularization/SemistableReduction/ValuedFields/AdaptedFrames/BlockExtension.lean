import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TaylorBasis
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DiskRestriction
open MvPowerSeries
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type}

theorem isComplete_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F) :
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

lemma lift_C (hj : j ≤ n) (c : P) : chartLift hj (C c : series j P) = C c := by
  classical
  ext I
  rw [coeff_shift, coeff_C]
  by_cases hI : IsInDisk j I
  · rw [if_pos hI, coeff_C]
    by_cases h0 : I = 0
    · subst h0; rw [if_pos rfl, if_pos]; ext m; simp [restrict_apply]
    · rw [if_neg h0, if_neg]; intro h; apply h0; rw [← map_restrict hj hI, h, Finsupp.mapDomain_zero]
  · rw [if_neg hI, coeff_C, if_neg]; rintro rfl; exact hI (fun m hm => by simp at hm)

lemma monomialSum_single {k : ℕ} (τ : Fin k → series k P) (s : Fin k) (e : ℕ) :
    SeriesComposition.monomialSet τ (Finsupp.single s e) = τ s ^ e := by
  unfold SeriesComposition.monomialSet; exact Finsupp.prod_single_index (by simp)

lemma lift_injective (hj : j ≤ n) : Function.Injective (chartLift (P := P) hj) := by
  intro f g h; ext d; rw [← coeff_shift_map hj f d, h, coeff_shift_map]

lemma map_lift (hj : j ≤ n) (g : P →+* P) (f : series j P) : map g (chartLift hj f) = chartLift hj (map g f) := by
  ext I; rw [coeff_map, coeff_shift, coeff_shift]; split_ifs <;> simp [coeff_map]

lemma monomialSum_lift (hj : j ≤ n) (A : Fin n → series n P) (B : Fin j → series j P)
    (hA : ∀ m, A (Fin.castLE hj m) = chartLift hj (B m)) (d : Fin j →₀ ℕ) :
    SeriesComposition.monomialSet A (Finsupp.mapDomain (Fin.castLE hj) d) = chartLift hj (SeriesComposition.monomialSet B d) := by
  classical
  induction d using Finsupp.induction with
  | zero => simp [SeriesComposition.monomialSum_zero, ← liftHom_apply]
  | single_add a b f ha hb ih =>
    rw [Finsupp.mapDomain_add, SeriesComposition.monomialSum_add, SeriesComposition.monomialSum_add, ih, Finsupp.mapDomain_single,
      monomialSum_single, monomialSum_single, hA, ← liftHom_apply, ← liftHom_apply, ← liftHom_apply,
      map_mul, map_pow]

variable [CompleteSpace P]

lemma comp_lift (hj : j ≤ n) {A : Fin n → series n P} {B : Fin j → series j P}
    (hA : ∀ m, A (Fin.castLE hj m) = chartLift hj (B m)) (f : series j P) :
    comparison A (chartLift hj f) = chartLift hj (comparison B f) := by
  ext J
  rw [SeriesComposition.coeff_comp, coeff_shift]
  rw [← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq (f := fun I =>
    coeff I (chartLift hj f) * coeff J (SeriesComposition.monomialSet A I))]
  · simp only [coeff_shift_map, monomialSum_lift hj A B hA]
    split_ifs with hJ
    · rw [SeriesComposition.coeff_comp]
      congr 1; funext d; rw [coeff_shift, if_pos hJ]
    · simp [coeff_shift, hJ]
  · intro I hI
    rw [Function.mem_support] at hI
    by_cases h : IsInDisk j I
    · exact ⟨restriction hj I, map_restrict hj h⟩
    · exact absurd (by rw [coeff_shift, if_neg h, zero_mul]) hI

lemma comp_C_add_X {ρ : ℝ} {τ : Fin n → series n P} (hτ : SeriesComposition.IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (c : P) (m : Fin n) : comparison τ (C c + X m) = C c + τ m := by
  rw [SeriesComposition.comp_add hτ hρ0 hρ1 (SeriesComposition.hasBoundedCoeffs_C c) (SeriesComposition.hasBoundedCoeffs_X m), SeriesComposition.comp_C, SeriesComposition.comp_X]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}

def extension (c : Fin j → P) : Fin n → P := fun i => if h : (i : ℕ) < j then c ⟨i, h⟩ else 0

lemma ext_castLE (hj : j ≤ n) (c : Fin j → P) (m : Fin j) : extension (n := n) c (Fin.castLE hj m) = c m := by
  simp [extension, m.2]

lemma mem_domain_ext {c : Fin j → P} (hc : IsInDomain c) : IsInDomain (extension (n := n) c) := by
  intro i; unfold extension; split_ifs
  · exact hc _
  · simp

lemma map_ext (g : P →+* P) (c : Fin j → P) : (fun i => g (extension (n := n) c i)) = extension (fun m => g (c m)) := by
  funext i; unfold extension; split_ifs <;> simp

lemma monomial_map {σ : Type} (g : P →+* P) (b : σ → P) (I : σ →₀ ℕ) :
    g (SeriesComposition.monomial b I) = SeriesComposition.monomial (fun i => g (b i)) I := by
  unfold SeriesComposition.monomial Finsupp.prod; rw [map_prod]; simp [map_pow]

lemma evalAt_map {g : P →+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {b : Fin n → P} (hb : IsInDomain b) {f : series n P}
    (hf : IsBounded f) : evalAt (fun i => g (b i)) (map g f) = g (evalAt b f) := by
  have hcont : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum, ((SeriesComposition.summable_eval hb hf).hasSum.map g hcont).tsum_eq.symm]
  congr 1; funext I
  simp only [Function.comp, map_mul, coeff_map, monomial_map]

lemma monomial_ext_map (hj : j ≤ n) (c : Fin j → P) (d : Fin j →₀ ℕ) :
    SeriesComposition.monomial (extension (n := n) c) (Finsupp.mapDomain (Fin.castLE hj) d) = SeriesComposition.monomial c d := by
  unfold SeriesComposition.monomial
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [ext_castLE]

lemma evalAt_lift_ext (hj : j ≤ n) (c : Fin j → P) (f : series j P) :
    evalAt (extension (n := n) c) (chartLift hj f) = evalAt c f := by
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum,
    ← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq (f := fun I =>
      coeff I (chartLift hj f) * SeriesComposition.monomial (extension (n := n) c) I)]
  · simp only [coeff_shift_map, monomial_ext_map]
  · intro I hI
    rw [Function.mem_support] at hI
    by_cases h : IsInDisk j I
    · exact ⟨restriction hj I, map_restrict hj h⟩
    · exact absurd (by rw [coeff_shift, if_neg h, zero_mul]) hI

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange
