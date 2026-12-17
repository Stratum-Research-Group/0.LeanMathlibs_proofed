import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.JacobianPairing
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {m j : ℕ}

noncomputable def sigma (mu : (Fin j → Fin p) → E)
    (d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E) : MvPowerSeries (Fin m) E :=
  fun N0 => ∑ I, mu I * coeff ((pairing (m := m) (p := p)).symm N0).2 (d (I, ((pairing (m := m) (p := p)).symm N0).1)) ^ p

lemma coeff_sigma (mu : (Fin j → Fin p) → E) (d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E)
    (J : Fin m → Fin p) (N : Fin m →₀ ℕ) :
    coeff (pairing (J, N)) (sigma mu d) = ∑ I, mu I * coeff N (d (I, J)) ^ p := by
  show sigma mu d (pairing (J, N)) = _
  unfold sigma
  rw [Equiv.symm_apply_apply]

lemma isRestricted_sigma (mu : (Fin j → Fin p) → E) (hmu : ∀ I, ‖mu I‖ ≤ 1)
    (d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E) (hd : ∀ α, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (d α)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (sigma mu d) := by
  classical
  intro δ hδ
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  apply (Set.finite_iUnion fun α : (Fin j → Fin p) × (Fin m → Fin p) =>
    ((hd α) δ' hδ').image fun N => pairing (α.2, N)).subset
  intro N0 hN0
  simp only [Set.mem_ofPred_eq] at hN0
  obtain ⟨⟨J, N⟩, rfl⟩ := (pairing (m := m) (p := p)).surjective N0
  rw [coeff_sigma] at hN0
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and] at hno
  have hlt : ∀ I, ‖coeff N (d (I, J))‖ < δ' := fun I => by
    by_contra h
    push Not at h
    exact hno (I, J) N h rfl
  have : ‖∑ I, mu I * coeff N (d (I, J)) ^ p‖ < δ := by
    refine norm_sum_lt _ _ hδ fun I _ => ?_
    rw [norm_mul, norm_pow]
    have h1 : ‖coeff N (d (I, J))‖ < 1 := (hlt I).trans_le (min_le_right _ _)
    have h2 : ‖coeff N (d (I, J))‖ ^ p ≤ ‖coeff N (d (I, J))‖ :=
      pow_le_of_le_one (norm_nonneg _) h1.le hp.out.ne_zero
    calc ‖mu I‖ * ‖coeff N (d (I, J))‖ ^ p ≤ 1 * ‖coeff N (d (I, J))‖ :=
          mul_le_mul (hmu I) h2 (by positivity) zero_le_one
      _ < δ := by rw [one_mul]; exact (hlt I).trans_le (min_le_left _ _)
  linarith

lemma hasSum_frobenius {ι : Type*} {f : ι → E} {a : E} (h : HasSum f a) :
    HasSum (fun i => f i ^ p) (a ^ p) := by
  have hc : Continuous (frobenius E p) := by
    have : ⇑(frobenius E p) = fun x => x ^ p := funext fun x => frobenius_def p x
    rw [this]
    exact continuous_pow p
  have := h.map (frobenius E p) hc
  simpa [Function.comp_def, frobenius_def] using this

lemma eval_sigma {w : Fin m → E} (hw : ∀ k, ‖w k‖ ≤ 1) (mu : (Fin j → Fin p) → E)
    (hmu : ∀ I, ‖mu I‖ ≤ 1)
    (d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E) (hd : ∀ α, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (d α)) :
    evalAt w (sigma mu d) = ∑ α : (Fin j → Fin p) × (Fin m → Fin p),
      mu α.1 * (∏ k, w k ^ (α.2 k : ℕ)) * evalAt w (d α) ^ p := by
  classical
  set F : (Fin m →₀ ℕ) → E := fun N0 => coeff N0 (sigma mu d) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w N0
  have hsum : Summable F :=
    null_summable (null_mul_bounded (isRestricted_sigma mu hmu d hd) (norm_monomial_le_one hw))
  have hsum2 : Summable (F ∘ (pairing (m := m) (p := p))) :=
    (Equiv.summable_iff (pairing (m := m) (p := p))).2 hsum
  have hfib : ∀ J, Summable fun N => F (pairing (J, N)) := fun J =>
    hsum2.comp_injective (i := fun N => (J, N)) (fun N N' h => (Prod.ext_iff.1 h).2)
  rw [eval_eq_tsum, ← Equiv.tsum_eq (pairing (m := m) (p := p))]
  refine (show _ = ∑' x, (F ∘ (pairing (m := m) (p := p))) x from rfl).trans ?_
  rw [hsum2.tsum_prod' hfib, tsum_fintype]
  simp only [Function.comp_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hd' : ∀ I, HasSum (fun N => (coeff N (d (I, J)) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w N) ^ p)
      (evalAt w (d (I, J)) ^ p) := fun I =>
    hasSum_frobenius (null_summable (null_mul_bounded (hd (I, J)) (norm_monomial_le_one hw))).hasSum
  have hH : HasSum (fun N => ∑ I, mu I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w (indexFun J) * (coeff N (d (I, J)) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w N) ^ p)
      (∑ I, mu I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w (indexFun J) * evalAt w (d (I, J)) ^ p) :=
    hasSum_sum fun I _ => (hd' I).mul_left _
  have heq : (fun N => F (pairing (J, N))) =
      fun N => ∑ I, mu I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w (indexFun J) * (coeff N (d (I, J)) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w N) ^ p := by
    funext N
    simp only [F]
    rw [coeff_sigma, evalPairing_apply, monomial_add, monomial_nsmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [heq, hH.tsum_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [monomial_jacobian]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
