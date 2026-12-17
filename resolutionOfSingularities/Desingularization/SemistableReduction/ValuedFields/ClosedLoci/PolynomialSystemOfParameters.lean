import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SupNormOfMaps
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

noncomputable def systemOfParameters (β : Fin j → series j P) (l : P) (x : Fin j) : series j P :=
  DerivationExpansions.rescale l (β x - C (constantCoeff (β x)))

lemma restrict_polySystem {β : Fin j → series j P} (hb : ∀ m, IsBounded (β m)) {l : P} (hl1 : ‖l‖ < 1) (x : Fin j) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (systemOfParameters β l x) := by
  classical
  obtain ⟨B, hB⟩ := hb x
  intro ε hε
  refine finite_ge_of_geometric_bound (C := B) (norm_nonneg l) hl1 (fun I => ?_) ε hε
  rw [systemOfParameters, DerivationExpansions.coeff_rescale, norm_mul, norm_pow, mul_comm, map_sub]
  refine mul_le_mul_of_nonneg_right ((DerivationExpansions.natSub_le _ _).trans (max_le (hB I) ?_)) (by positivity)
  rw [coeff_C]; split_ifs with h
  · subst h; rw [← coeff_zero_eq_constantCoeff_apply]; exact hB 0
  · rw [norm_zero]; exact (norm_nonneg _).trans (hB 0)

lemma eval_polySystem (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {β : Fin j → series j P} (hb : ∀ m, IsBounded (β m))
    (l : P) {z : Fin j → Q} (hz : ∀ m, ‖i l * z m‖ < 1) (x : Fin j) :
    evalAt z (map i (systemOfParameters β l x)) =
      evalAt (fun m => i l * z m) (map i (β x)) - i (constantCoeff (β x)) := by
  rw [systemOfParameters, DerivationExpansions.map_rescale, DerivationExpansions.eval_rescale, map_sub, map_C,
    eval_sub hz (isBounded_map i hi (hb x)) (hasBoundedCoeffs_C _), eval_C]

lemma pderiv_polySystem (β : Fin j → series j P) (l : P) (x m : Fin j) :
    pairing m (systemOfParameters β l x) = C l * DerivationExpansions.rescale l (pairing m (β x)) := by
  rw [DerivationExpansions.pderiv_eq, systemOfParameters, DerivationExpansions.pderiv_rescale, map_sub, MvPowerSeries.pderiv_C, sub_zero,
    ← DerivationExpansions.pderiv_eq]

lemma eval_pderiv_polySystem (i : P →+* Q) (β : Fin j → series j P) (l : P) (z : Fin j → Q) (x m : Fin j) :
    evalAt z (map i (pairing m (systemOfParameters β l x))) = i l * evalAt (fun m => i l * z m) (map i (pairing m (β x))) := by
  rw [pderiv_polySystem, map_mul, map_C, DerivationExpansions.eval_C_mul, DerivationExpansions.map_rescale, DerivationExpansions.eval_rescale]

theorem fiber_zero_eq (hFZ : FiniteZeros.{u}) {β : Fin j → series j P} (hb : ∀ m, IsBounded (β m))
    (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {l : P} (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) :
    {z : Fin j → Q | (∀ m, ‖z m‖ ≤ 1) ∧ ∀ x, evalAt z (map i (systemOfParameters β l x)) = 0}.Finite ∧
    ∀ z : Fin j → Q, (∀ m, ‖z m‖ ≤ 1) → (∀ x, evalAt z (map i (systemOfParameters β l x)) = 0) →
      ∀ m, @IsSeparable P Q _ _ i.toAlgebra (z m) := by
  letI : Algebra P Q := i.toAlgebra
  letI : NormedAlgebra P Q :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]; exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hi]) }
  have hmap : (algebraMap P Q) = i := rfl
  have hc : 0 < ‖l‖ ^ j * ‖constantCoeff (jacobian β)‖ := by
    have := norm_pos_iff.2 hj.1; have := norm_pos_iff.2 hl0; positivity
  have hjac : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → ‖l‖ ^ j * ‖constantCoeff (jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun x m =>
        evalAt a (MvPowerSeries.map (algebraMap P Q) (pairing m (systemOfParameters β l x))))‖ := by
    intro a ha
    rw [hmap]
    have hz : ∀ m, ‖i l * a m‖ < 1 := fun m => by
      rw [norm_mul, hi]; exact (mul_le_of_le_one_right (norm_nonneg _) (ha m)).trans_lt hl1
    have e1 : (Matrix.of fun x m => evalAt a (MvPowerSeries.map i (pairing m (systemOfParameters β l x)))) =
        i l • Matrix.of fun x m => evalAt (fun m => i l * a m) (pairing m (map i (β x))) := by
      ext x m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [eval_pderiv_polySystem, pderiv_map]
    rw [e1, Matrix.det_smul, ← evalAt_jacobian (fun x => map i (β x))
      (fun x => isBounded_map i hi (hb x)) hz, jacobian_map,
      Fintype.card_fin, norm_mul, norm_pow, hi, norm_evalAt_const (normConstantCoeff_map i hi hj) hz,
      constantCoeff_map, hi]
  have := hFZ P Q j (systemOfParameters β l) _ hc (fun x => restrict_polySystem hb hl1 x) hjac
  rw [hmap] at this
  exact this

lemma mem_range_of_isSeparable [IsAlgClosed P] (i : P →+* Q) {y : Q}
    (hy : @IsSeparable P Q _ _ i.toAlgebra y) : ∃ c, i c = y := by
  letI : Algebra P Q := i.toAlgebra
  have hint := hy.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible P (minpoly.irreducible hint)
  have h2 : (minpoly P y).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some h1
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h2
  exact ⟨c, hc⟩

theorem fiber_subset_ball [IsAlgClosed P] (hFZ : FiniteZeros.{u}) {β : Fin j → series j P} (hb : ∀ m, IsBounded (β m))
    (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {l : P} (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) :
    {a : Fin j → Q | (∀ m, ‖a m‖ ≤ ‖l‖) ∧ ∀ x, evalAt a (map i (β x)) = i (constantCoeff (β x))}.Finite ∧
    ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ ‖l‖) → (∀ x, evalAt a (map i (β x)) = i (constantCoeff (β x))) →
      ∃ c : Fin j → P, ∀ m, i (c m) = a m := by
  obtain ⟨hfin, hsep⟩ := fiber_zero_eq hFZ hb hj i hi hl0 hl1
  have hil : i l ≠ 0 := (map_ne_zero i).2 hl0
  have hnl : ‖i l‖ = ‖l‖ := hi l
  have key : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ ‖l‖) →
      (∀ x, evalAt a (map i (β x)) = i (constantCoeff (β x))) →
      (∀ m, ‖a m / i l‖ ≤ 1) ∧ ∀ x, evalAt (fun m => a m / i l) (map i (systemOfParameters β l x)) = 0 := by
    intro a ha hz
    have hn : ∀ m, ‖a m / i l‖ ≤ 1 := fun m => by
      rw [norm_div, hnl]; exact div_le_one_of_le₀ (ha m) (norm_nonneg _)
    have he : (fun m => i l * (a m / i l)) = a := by funext m; field_simp
    refine ⟨hn, fun x => ?_⟩
    have hz' : ∀ m, ‖i l * (a m / i l)‖ < 1 := fun m => by
      rw [mul_div_cancel₀ _ hil]; exact (ha m).trans_lt hl1
    rw [eval_polySystem i hi hb l hz' x, he, hz x, sub_self]
  refine ⟨(hfin.image fun z m => i l * z m).subset fun a ha => ?_, fun a ha hz => ?_⟩
  · obtain ⟨h1, h2⟩ := key a ha.1 ha.2
    exact ⟨fun m => a m / i l, ⟨h1, h2⟩, by funext m; field_simp⟩
  · obtain ⟨h1, h2⟩ := key a ha hz
    have hc := fun m => mem_range_of_isSeparable i (hsep _ h1 h2 m)
    choose c hc using hc
    refine ⟨fun m => l * c m, fun m => ?_⟩
    rw [map_mul, hc]; field_simp

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
