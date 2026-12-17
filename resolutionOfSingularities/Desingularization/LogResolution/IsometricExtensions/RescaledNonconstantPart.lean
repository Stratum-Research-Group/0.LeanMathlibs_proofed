import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

noncomputable def rescaledNonconstPart (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : P) (x : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.rescale l (β x - C (constantCoeff (β x)))

lemma isRestricted_rescaledNonconstPart {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {l : P} (hl1 : ‖l‖ < 1) (x : Fin j) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (rescaledNonconstPart β l x) := by
  classical
  obtain ⟨B, hB⟩ := hb x
  intro ε hε
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_le_norm_of_norm_le_geometric (C := B) (norm_nonneg l) hl1 (fun I => ?_) ε hε
  rw [rescaledNonconstPart, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.coeff_rescale, norm_mul, norm_pow, mul_comm, map_sub]
  refine mul_le_mul_of_nonneg_right ((Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_sub_le_max _ _).trans (max_le (hB I) ?_)) (by positivity)
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hB 0
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hB 0)

lemma evalTsum_map_rescaledNonconstPart (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (l : P) {z : Fin j → Q} (hz : ∀ m, ‖i l * z m‖ < 1) (x : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (rescaledNonconstPart β l x)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i l * z m) (map i (β x)) - i (constantCoeff (β x)) := by
  rw [rescaledNonconstPart, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.map_rescale, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.evalTsum_rescale, map_sub, map_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (hasBoundedCoeffs_map i hi (hb x)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma formalPartialDeriv_rescaledNonconstPart (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : P) (x m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescaledNonconstPart β l x) = C l * Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.rescale l (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β x)) := by
  rw [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.formalPartialDeriv_eq_pderiv, rescaledNonconstPart, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.pderiv_rescale, map_sub, MvPowerSeries.pderiv_C, sub_zero,
    ← Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.formalPartialDeriv_eq_pderiv]

lemma evalTsum_map_formalPartialDeriv_rescaledNonconstPart (i : P →+* Q) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : P) (z : Fin j → Q) (x m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescaledNonconstPart β l x))) = i l * Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i l * z m) (map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β x))) := by
  rw [formalPartialDeriv_rescaledNonconstPart, map_mul, map_C, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.evalTsum_C_mul, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.map_rescale, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.evalTsum_rescale]

theorem finite_zeros_and_isSeparable_rescaledNonconstPart (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {l : P} (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) :
    {z : Fin j → Q | (∀ m, ‖z m‖ ≤ 1) ∧ ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (rescaledNonconstPart β l x)) = 0}.Finite ∧
    ∀ z : Fin j → Q, (∀ m, ‖z m‖ ≤ 1) → (∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (rescaledNonconstPart β l x)) = 0) →
      ∀ m, @IsSeparable P Q _ _ i.toAlgebra (z m) := by
  letI : Algebra P Q := i.toAlgebra
  letI : NormedAlgebra P Q :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]
        exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hi]) }
  have hmap : (algebraMap P Q) = i := rfl
  have hc : 0 < ‖l‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ := by
    have := norm_pos_iff.2 hj.1
    have := norm_pos_iff.2 hl0
    positivity
  have hjac : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → ‖l‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun x m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P Q) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescaledNonconstPart β l x))))‖ := by
    intro a ha
    rw [hmap]
    have hz : ∀ m, ‖i l * a m‖ < 1 := fun m => by
      rw [norm_mul, hi]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ha m)).trans_lt hl1
    have e1 : (Matrix.of fun x m => Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescaledNonconstPart β l x)))) =
        i l • Matrix.of fun x m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i l * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (map i (β x))) := by
      ext x m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [evalTsum_map_formalPartialDeriv_rescaledNonconstPart, formalPartialDeriv_map]
    rw [e1, Matrix.det_smul, ← evalTsum_jacobian (fun x => map i (β x))
      (fun x => hasBoundedCoeffs_map i hi (hb x)) hz, jacobian_map,
      Fintype.card_fin, norm_mul, norm_pow, hi, norm_evalTsum_of_hasConstantNorm (hasConstantNorm_map i hi hj) hz,
      constantCoeff_map, hi]
  have := hFZ P Q j (rescaledNonconstPart β l) _ hc (fun x => isRestricted_rescaledNonconstPart hb hl1 x) hjac
  rw [hmap] at this
  exact this

lemma exists_eq_of_isSeparable_of_isAlgClosed [IsAlgClosed P] (i : P →+* Q) {y : Q}
    (hy : @IsSeparable P Q _ _ i.toAlgebra y) : ∃ c, i c = y := by
  letI : Algebra P Q := i.toAlgebra
  have hint := hy.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible P (minpoly.irreducible hint)
  have h2 : (minpoly P y).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some h1
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h2
  exact ⟨c, hc⟩

theorem finite_zeros_norm_le_and_mem_range [IsAlgClosed P] (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {l : P} (hl0 : l ≠ 0)
    (hl1 : ‖l‖ < 1) :
    {a : Fin j → Q | (∀ m, ‖a m‖ ≤ ‖l‖) ∧ ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β x)) = i (constantCoeff (β x))}.Finite ∧
    ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ ‖l‖) → (∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β x)) = i (constantCoeff (β x))) →
      ∃ c : Fin j → P, ∀ m, i (c m) = a m := by
  obtain ⟨hfin, hsep⟩ := finite_zeros_and_isSeparable_rescaledNonconstPart hFZ hb hj i hi hl0 hl1
  have hil : i l ≠ 0 := (map_ne_zero i).2 hl0
  have hnl : ‖i l‖ = ‖l‖ := hi l
  have key : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ ‖l‖) →
      (∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β x)) = i (constantCoeff (β x))) →
      (∀ m, ‖a m / i l‖ ≤ 1) ∧ ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => a m / i l) (map i (rescaledNonconstPart β l x)) = 0 := by
    intro a ha hz
    have hn : ∀ m, ‖a m / i l‖ ≤ 1 := fun m => by
      rw [norm_div, hnl]
      exact div_le_one_of_le₀ (ha m) (norm_nonneg _)
    have he : (fun m => i l * (a m / i l)) = a := by
      funext m
      field_simp
    refine ⟨hn, fun x => ?_⟩
    have hz' : ∀ m, ‖i l * (a m / i l)‖ < 1 := fun m => by
      rw [mul_div_cancel₀ _ hil]
      exact (ha m).trans_lt hl1
    rw [evalTsum_map_rescaledNonconstPart i hi hb l hz' x, he, hz x, sub_self]
  refine ⟨(hfin.image fun z m => i l * z m).subset fun a ha => ?_, fun a ha hz => ?_⟩
  · obtain ⟨h1, h2⟩ := key a ha.1 ha.2
    exact ⟨fun m => a m / i l, ⟨h1, h2⟩, by funext m; field_simp⟩
  · obtain ⟨h1, h2⟩ := key a ha hz
    have hc := fun m => exists_eq_of_isSeparable_of_isAlgClosed i (hsep _ h1 h2 m)
    choose c hc using hc
    refine ⟨fun m => l * c m, fun m => ?_⟩
    rw [map_mul, hc]
    field_simp

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
