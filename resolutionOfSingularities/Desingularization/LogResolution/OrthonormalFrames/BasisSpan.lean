import Desingularization.LogResolution.OrthonormalFrames.SubstSubring
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame (baseToAll_mul baseToAll_add baseToAll_sub baseToAll_sum baseToAll_one hasBoundedCoeffs_baseToAll supNorm_baseToAll coeff_mapDomain_castLE_baseToAll liftAlgHom liftAlgHom_apply)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} {Y : DescentLevel p η t j hj κ} (D : BaseQuotientData Y)
include D

noncomputable def basisSpan : Submodule Y.T.K' P := Submodule.span Y.T.K' (Set.range (basisElem D))

omit D in
lemma smul_eq_coe_mul (c : Y.T.K') (x : P) : c • x = (c : P) * x := rfl

lemma mem_basisSpan_iff {x : P} : x ∈ basisSpan D ↔ ∃ c : Fin D.d → P, (∀ i, c i ∈ Y.T.K') ∧ x = ∑ i, c i * basisElem D i := by
  rw [basisSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => c i, fun i => (c i).2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => ⟨c i, hc i⟩, rfl⟩

lemma boundedEvalExt_baseToAll_mem_basisSpan {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : boundedEvalExt Y (baseToAll hj f) ∈ basisSpan D := by
  obtain ⟨c, hc, h⟩ := boundedEvalExt_baseToAll_eq_sum D hf
  exact (mem_basisSpan_iff D).2 ⟨_, fun i => evalBaseSubst_mem_coeffField D (hc i), h⟩

lemma one_mem_basisSpan : (1 : P) ∈ basisSpan D := by
  have := boundedEvalExt_baseToAll_mem_basisSpan D (f := 1) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  rwa [baseToAll_one, boundedEvalExt_one] at this

lemma basisElem_mul_basisElem_mem_basisSpan (i l : Fin D.d) : basisElem D i * basisElem D l ∈ basisSpan D := by
  have := boundedEvalExt_baseToAll_mem_basisSpan D (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i)) (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint l)))
  rwa [baseToAll_mul, boundedEvalExt_mul Y (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i)))
    (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint l)))] at this

lemma mul_mem_basisSpan {x y : P} (hx : x ∈ basisSpan D) (hy : y ∈ basisSpan D) : x * y ∈ basisSpan D := by
  have h : x * y ∈ basisSpan D * basisSpan D := Submodule.mul_mem_mul hx hy
  rw [basisSpan, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
  exact basisElem_mul_basisElem_mem_basisSpan D i l

lemma mem_basisSpan_of_mem_coeffField {x : P} (hx : x ∈ Y.T.K') : x ∈ basisSpan D := by
  have := Submodule.smul_mem (basisSpan D) (⟨x, hx⟩ : Y.T.K') (one_mem_basisSpan D)
  rwa [smul_eq_coe_mul, mul_one] at this

lemma inv_mem_basisSpan {x : P} (hx : x ∈ basisSpan D) : x⁻¹ ∈ basisSpan D := by
  let S : Subalgebra Y.T.K' P := (basisSpan D).toSubalgebra (one_mem_basisSpan D) fun _ _ => mul_mem_basisSpan D
  have hFG : S.toSubmodule.FG := by
    show (basisSpan D).FG
    exact Submodule.fg_span (Set.finite_range _)
  have hi : IsIntegral Y.T.K' x := IsIntegral.of_mem_of_fg S hFG x hx
  exact Subalgebra.inv_mem_of_algebraic (A := S) (x := ⟨x, hx⟩) hi.isAlgebraic

noncomputable def basisSpanSubfield : Subfield P where
  carrier := (basisSpan D : Set P)
  mul_mem' := mul_mem_basisSpan D
  one_mem' := one_mem_basisSpan D
  add_mem' := fun ha hb => (basisSpan D).add_mem ha hb
  zero_mem' := (basisSpan D).zero_mem
  neg_mem' := fun hx => (basisSpan D).neg_mem hx
  inv_mem' := fun _ hx => inv_mem_basisSpan D hx

lemma coeffField_le_basisSpanSubfield : Y.Kj ≤ basisSpanSubfield D := by
  rw [Y.Kj_eq]
  refine sup_le (fun x hx => mem_basisSpan_of_mem_coeffField D hx) (Subfield.closure_le.2 ?_)
  rintro x ⟨f, g, hfg, rfl⟩
  have hbf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) := (Y.O_eq f).1 f.2
  have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
    obtain ⟨C, hC⟩ := hbf
    exact ⟨C, fun d => by rw [← coeff_mapDomain_castLE_baseToAll hj g d, ← hfg]; exact hC _⟩
  have := boundedEvalExt_baseToAll_mem_basisSpan D hg
  rw [← hfg, boundedEvalExt_coe] at this
  exact this

section
variable [CharP k p] [Fact p.Prime]

noncomputable def uniformConst : ℝ := (max D.c 0) ^ (1 / ((p ^ D.e : ℕ) : ℝ))

lemma uniformConst_nonneg : 0 ≤ uniformConst D := rpow_one_div_nonneg (le_max_right _ _)

lemma uniformConst_lt_one : uniformConst D < 1 :=
  rpow_one_div_lt_one (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (le_max_right _ _) (max_lt D.hc one_pos)

lemma norm_sub_basisElem_le_uniformConst (E : BigIsometricExtension k P) (σ : E.Q ≃ₐ[k] E.Q) (hσ : IsIsometryFixing (E.i '' Y.T.K') σ) (l : Fin D.d) :
    ‖σ (E.i (basisElem D l)) - E.i (basisElem D l)‖ ≤ uniformConst D := by
  have := charP_of_algebra (k := k) (p := p) E.Q
  obtain ⟨g, hg, hle⟩ := D.hrad (D.bas l) (D.hint l)
  have hbl := hasBoundedCoeffs_of_norm_coeff_le_one (D.hint l)
  have hgb := hasBoundedCoeffs_of_norm_coeff_le_one hg
  have hsb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D.bas l ^ p ^ D.e - subst Y.w₀ g) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hbl _) (D.hsub g hgb).1
  have hr : basisElem D l ^ p ^ D.e - evalBaseSubst g = boundedEvalExt Y (baseToAll hj (D.bas l ^ p ^ D.e - subst Y.w₀ g)) := by
    have hup : baseToAll hj (D.bas l ^ p ^ D.e) = baseToAll hj (D.bas l) ^ p ^ D.e := by
      rw [← liftAlgHom_apply, map_pow, liftAlgHom_apply]
    rw [baseToAll_sub, hup, boundedEvalExt_sub Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hasBoundedCoeffs_baseToAll hj hbl) _) (hasBoundedCoeffs_baseToAll_subst D hgb), basisElem, evalBaseSubst,
      boundedEvalExt_pow Y (hasBoundedCoeffs_baseToAll hj hbl)]
  have hrn : ‖basisElem D l ^ p ^ D.e - evalBaseSubst g‖ ≤ max D.c 0 := by
    rw [hr, norm_boundedEvalExt Y (hasBoundedCoeffs_baseToAll hj hsb), supNorm_baseToAll hj hsb]
    exact hle.trans (le_max_left _ _)
  have hfix : σ (E.i (evalBaseSubst g)) = E.i (evalBaseSubst g) := hσ.2 _ ⟨_, evalBaseSubst_mem_coeffField D hgb, rfl⟩
  have key : (σ (E.i (basisElem D l)) - E.i (basisElem D l)) ^ p ^ D.e =
      σ (E.i (basisElem D l ^ p ^ D.e - evalBaseSubst g)) - E.i (basisElem D l ^ p ^ D.e - evalBaseSubst g) := by
    rw [sub_pow_char_pow, map_sub, map_sub, map_pow, map_pow, hfix]
    ring
  have h : ‖σ (E.i (basisElem D l)) - E.i (basisElem D l)‖ ^ (p ^ D.e) ≤ max D.c 0 * 1 ^ (p ^ D.e) := by
    rw [← norm_pow, key, one_pow, mul_one]
    refine (sub_eq_add_neg (σ _) _ ▸ IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hσ.1, E.iso]
      exact hrn
    · rw [norm_neg, E.iso]
      exact hrn
  have := le_rpow_one_div_mul_of_pow_le (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) zero_le_one (le_max_right _ _) h
  rwa [mul_one] at this

lemma norm_sub_le_uniformConst_mul_of_mem_coeffField (E : BigIsometricExtension k P) (σ : E.Q ≃ₐ[k] E.Q) (hσ : IsIsometryFixing (E.i '' Y.T.K') σ) {x : P}
    (hx : x ∈ Y.Kj) : ‖σ (E.i x) - E.i x‖ ≤ uniformConst D * ‖x‖ := by
  obtain ⟨c, hc, rfl⟩ := (mem_basisSpan_iff D).1 (coeffField_le_basisSpanSubfield D hx)
  have e : σ (E.i (∑ l, c l * basisElem D l)) - E.i (∑ l, c l * basisElem D l) =
      ∑ l, E.i (c l) * (σ (E.i (basisElem D l)) - E.i (basisElem D l)) := by
    simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hσ.2 _ ⟨_, hc l, rfl⟩]
    ring
  rw [e]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg (uniformConst_nonneg D) (norm_nonneg _)) fun l _ => ?_
  rw [norm_mul, E.iso]
  calc ‖c l‖ * ‖σ (E.i (basisElem D l)) - E.i (basisElem D l)‖ ≤ ‖∑ l, c l * basisElem D l‖ * uniformConst D :=
        mul_le_mul (norm_le_norm_sum_mul_basisElem_of_mem_coeffField D c hc l) (norm_sub_basisElem_le_uniformConst D E σ hσ l) (norm_nonneg _) (norm_nonneg _)
    _ = uniformConst D * ‖∑ l, c l * basisElem D l‖ := mul_comm _ _

end

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
