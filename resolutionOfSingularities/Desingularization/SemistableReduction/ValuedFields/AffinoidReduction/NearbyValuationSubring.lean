import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.OrthogonalApproximation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NearbyData
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence (lift_mul lift_add lift_sub lift_sum lift_one hasBoundedCoeffs_lift supNorm_lift coeff_lift_map liftHom liftHom_apply)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : ExtensionKind} {Y : ChartDatum p η t j hj κ} (D : NearbyDatum Y)
include D

noncomputable def ambientSpace : Submodule Y.T.K' P := Submodule.span Y.T.K' (Set.range (bound D))

omit D in
lemma smul_eq (c : Y.T.K') (x : P) : c • x = (c : P) * x := rfl

lemma mem_valuationSubring {x : P} : x ∈ ambientSpace D ↔ ∃ c : Fin D.d → P, (∀ i, c i ∈ Y.T.K') ∧ x = ∑ i, c i * bound D i := by
  rw [ambientSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => c i, fun i => (c i).2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => ⟨c i, hc i⟩, rfl⟩

lemma lift_comp_mem {f : series j Y.P₀} (hf : IsBounded f) : nearbyComparisonMap Y (chartLift hj f) ∈ ambientSpace D := by
  obtain ⟨c, hc, h⟩ := lift_comp_eq D hf
  exact (mem_valuationSubring D).2 ⟨_, fun i => mem_closedBall D (hc i), h⟩

lemma one_mem_valuationSubring : (1 : P) ∈ ambientSpace D := by
  have h := lift_comp_mem D (f := 1) hasBoundedCoeffs_one
  rwa [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_one, lift_one] at h

lemma basis_mul_mem (i l : Fin D.d) : bound D i * bound D l ∈ ambientSpace D := by
  have h := lift_comp_mem D (hasBoundedCoeffs_mul (hasBoundedCoeffs_of_integral (D.hint i)) (hasBoundedCoeffs_of_integral (D.hint l)))
  rwa [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_mul, lift_mul Y (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj (hasBoundedCoeffs_of_integral (D.hint i)))
    (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj (hasBoundedCoeffs_of_integral (D.hint l)))] at h

lemma mul_mem_valuationSubring {x y : P} (hx : x ∈ ambientSpace D) (hy : y ∈ ambientSpace D) : x * y ∈ ambientSpace D := by
  have h : x * y ∈ ambientSpace D * ambientSpace D := Submodule.mul_mem_mul hx hy
  rw [ambientSpace, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
  exact basis_mul_mem D i l

lemma subfield_le_valuationSubring {x : P} (hx : x ∈ Y.T.K') : x ∈ ambientSpace D := by
  have h := Submodule.smul_mem (ambientSpace D) (⟨x, hx⟩ : Y.T.K') (one_mem_valuationSubring D)
  rwa [smul_eq, mul_one] at h

lemma inv_mem_valuationSubring {x : P} (hx : x ∈ ambientSpace D) : x⁻¹ ∈ ambientSpace D := by
  let S : Subalgebra Y.T.K' P := (ambientSpace D).toSubalgebra (one_mem_valuationSubring D) fun _ _ => mul_mem_valuationSubring D
  have hFG : S.toSubmodule.FG := by
    show (ambientSpace D).FG
    exact Submodule.fg_span (Set.finite_range _)
  have hi : _root_.IsIntegral Y.T.K' x := IsIntegral.of_mem_of_fg S hFG x hx
  exact Subalgebra.inv_mem_of_algebraic (A := S) (x := ⟨x, hx⟩) hi.isAlgebraic

noncomputable def ambientSpaceOverField : Subfield P where
  carrier := (ambientSpace D : Set P)
  mul_mem' := mul_mem_valuationSubring D
  one_mem' := one_mem_valuationSubring D
  add_mem' := fun ha hb => (ambientSpace D).add_mem ha hb
  zero_mem' := (ambientSpace D).zero_mem
  neg_mem' := fun hx => (ambientSpace D).neg_mem hx
  inv_mem' := fun _ hx => inv_mem_valuationSubring D hx

lemma intermediateField_le : Y.Kj ≤ ambientSpaceOverField D := by
  rw [Y.Kj_eq]
  refine sup_le (fun x hx => subfield_le_valuationSubring D hx) (Subfield.closure_le.2 ?_)
  rintro x ⟨f, g, hfg, rfl⟩
  have hbf : IsBounded (f : series n Y.P₀) := (Y.O_eq f).1 f.2
  have hg : IsBounded g := by
    obtain ⟨C, hC⟩ := hbf
    exact ⟨C, fun d => by rw [← coeff_lift_map hj g d, ← hfg]; exact hC _⟩
  have h := lift_comp_mem D hg
  rw [← hfg, lift_of] at h
  exact h

section
variable [CharP k p] [Fact p.Prime]

noncomputable def constant : ℝ := (max D.c 0) ^ (1 / ((p ^ D.e : ℕ) : ℝ))

lemma constant_nonneg : 0 ≤ constant D := root_nonneg (le_max_right _ _)
lemma constant_lt : constant D < 1 :=
  root_lt_one (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (le_max_right _ _) (max_lt D.hc one_pos)

lemma norm_basis_estimate (E : FieldExtensionData k P) (σ : E.Q ≃ₐ[k] E.Q) (hσ : IsIsoOver (E.i '' Y.T.K') σ) (l : Fin D.d) :
    ‖σ (E.i (bound D l)) - E.i (bound D l)‖ ≤ constant D := by
  have := charP_of_residueField (k := k) (p := p) E.Q
  obtain ⟨g, hg, hle⟩ := D.hrad (D.bas l) (D.hint l)
  have hbl := hasBoundedCoeffs_of_integral (D.hint l)
  have hgb := hasBoundedCoeffs_of_integral hg
  have hsb : IsBounded (D.bas l ^ p ^ D.e - subst Y.w₀ g) := hasBoundedCoeffs_sub (hasBoundedCoeffs_pow hbl _) (D.hsub g hgb).1
  have hr : bound D l ^ p ^ D.e - baseField g = nearbyComparisonMap Y (chartLift hj (D.bas l ^ p ^ D.e - subst Y.w₀ g)) := by
    have hup : chartLift hj (D.bas l ^ p ^ D.e) = chartLift hj (D.bas l) ^ p ^ D.e := by
      rw [← liftHom_apply, map_pow, liftHom_apply]
    rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_sub, hup, lift_sub Y (hasBoundedCoeffs_pow (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj hbl) _) (hasBoundedCoeffs_lift D hgb), bound, baseField,
      lift_pow Y (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj hbl)]
  have hrn : ‖bound D l ^ p ^ D.e - baseField g‖ ≤ max D.c 0 := by
    rw [hr, norm_lift Y (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj hsb), supNorm_lift hj hsb]
    exact hle.trans (le_max_left _ _)
  have hfix : σ (E.i (baseField g)) = E.i (baseField g) := hσ.2 _ ⟨_, mem_closedBall D hgb, rfl⟩
  have key : (σ (E.i (bound D l)) - E.i (bound D l)) ^ p ^ D.e =
      σ (E.i (bound D l ^ p ^ D.e - baseField g)) - E.i (bound D l ^ p ^ D.e - baseField g) := by
    rw [sub_pow_char_pow, map_sub, map_sub, map_pow, map_pow, hfix]; ring
  have h : ‖σ (E.i (bound D l)) - E.i (bound D l)‖ ^ (p ^ D.e) ≤ max D.c 0 * 1 ^ (p ^ D.e) := by
    rw [← norm_pow, key, one_pow, mul_one]
    refine (sub_eq_add_neg (σ _) _ ▸ IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hσ.1, E.iso]; exact hrn
    · rw [norm_neg, E.iso]; exact hrn
  have h2 := root_le (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) zero_le_one (le_max_right _ _) h
  rwa [mul_one] at h2

lemma norm_intermediateField_estimate (E : FieldExtensionData k P) (σ : E.Q ≃ₐ[k] E.Q) (hσ : IsIsoOver (E.i '' Y.T.K') σ) {x : P}
    (hx : x ∈ Y.Kj) : ‖σ (E.i x) - E.i x‖ ≤ constant D * ‖x‖ := by
  obtain ⟨c, hc, rfl⟩ := (mem_valuationSubring D).1 (intermediateField_le D hx)
  have e : σ (E.i (∑ l, c l * bound D l)) - E.i (∑ l, c l * bound D l) =
      ∑ l, E.i (c l) * (σ (E.i (bound D l)) - E.i (bound D l)) := by
    simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hσ.2 _ ⟨_, hc l, rfl⟩]; ring
  rw [e]
  refine norm_sum_le _ _ (mul_nonneg (constant_nonneg D) (norm_nonneg _)) fun l _ => ?_
  rw [norm_mul, E.iso]
  calc ‖c l‖ * ‖σ (E.i (bound D l)) - E.i (bound D l)‖ ≤ ‖∑ l, c l * bound D l‖ * constant D :=
        mul_le_mul (isOrthogonal_extension D c hc l) (norm_basis_estimate D E σ hσ l) (norm_nonneg _) (norm_nonneg _)
    _ = constant D * ‖∑ l, c l * bound D l‖ := mul_comm _ _
end

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NearbyData
