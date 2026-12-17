import Desingularization.SemistableReduction.InitialFrames.BasisSpan
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

lemma charP_subfield {R : Type u} [Field R] {p : ℕ} [CharP R p] (S : Subfield R) : CharP S p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff R p x]
    constructor
    · intro h; simpa using congrArg Subtype.val h
    · intro h; exact Subtype.ext (by simpa using h)⟩

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : DiscQuotientKind} [CharP k p]

lemma nonempty_quotientTowerData (hTL : UniversalPolydiscs.TowerProperties.{u} p) (Y : LevelData p η t j hj κ) : Nonempty (QuotientTowerData Y) := by
  have := charP_of_algebra (k := k) (p := p) Y.P₀
  obtain ⟨hw, -, ⟨d, bas, hint, hspan, horth⟩, ⟨e, c, hc, hrad⟩⟩ := Y.st₀.quot
  obtain ⟨r, hr⟩ := Y.st₀.tow
  have hM : UniversalPolydiscs.IsMaximalValuedField Y.P₀ := ⟨Y.big₀.ac, Y.big₀.sph, Y.big₀.onto⟩
  have hT := hTL j Y.P₀ hM r Y.w₀ hr
  exact ⟨⟨d, bas, hw, hint, hspan, horth, e, c, hc, hrad, hT.2.1⟩⟩

variable (Y : LevelData p η t j hj κ) (E : BigIsometricExtension k P)

lemma norm_extendByZero_le {a : Fin j → E.Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (ha : ∀ m, ‖a m‖ ≤ ρ) (m : Fin n) :
    ‖extendByZero n a m‖ ≤ ρ := by
  unfold extendByZero; split_ifs
  · exact ha _
  · simpa using hρ0

lemma extendByZero_castLE (a : Fin j → E.Q) (m : Fin j) : extendByZero n a (Fin.castLE hj m) = a m := by
  unfold extendByZero; rw [dif_pos (by simp)]; rfl

lemma norm_coeff_map_taylorCompleted_le (x : Y.KKj) (I : Fin n →₀ ℕ) : ‖coeff I (map (E.i : P →+* E.Q) (Y.tayj x))‖ ≤ ‖x‖ := by
  rw [coeff_map]; exact (E.iso _).trans_le (Y.tayj_le x I)

lemma isBounded_map_taylorCompleted (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.tayj x)) := ⟨_, norm_coeff_map_taylorCompleted_le Y E x⟩

lemma levelCoord_eq_completedCoord_castLE (m : Fin j) : (Y.uj m : P) = (Y.εj (Fin.castLE hj m) : P) := by
  let f : Y.O := ⟨X (Fin.castLE hj m), (Y.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)⟩
  rw [Y.uj_eq m f rfl, Y.εj_eq _ f rfl]

variable [CompleteSpace E.Q]

lemma norm_extendByZero_lt_one {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) : ∀ m, ‖extendByZero n a m‖ < 1 := by
  obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  exact fun m => (norm_extendByZero_le E h0 hρ m).trans_lt h1

noncomputable def taylorEvalHom {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) : Y.KKj →+* E.Q where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (map (E.i : P →+* E.Q) (Y.tayj x))
  map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one _
  map_mul' x y := by
    simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul (norm_extendByZero_lt_one E ha) (isBounded_map_taylorCompleted Y E x) (isBounded_map_taylorCompleted Y E y)
  map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero _
  map_add' x y := by
    simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_extendByZero_lt_one E ha) (isBounded_map_taylorCompleted Y E x) (isBounded_map_taylorCompleted Y E y)

lemma taylorEvalHom_apply {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) (x : Y.KKj) :
    taylorEvalHom Y E ha x = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (map (E.i : P →+* E.Q) (Y.tayj x)) := rfl

lemma norm_taylorEvalHom_sub_le {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : ∀ m, ‖a m‖ ≤ ρ) (x : Y.KKj) : ‖taylorEvalHom Y E ha x - E.i x‖ ≤ ρ * ‖x‖ := by
  have h := norm_evalAt_sub_constantCoeff_le hρ0 hρ1 (norm_extendByZero_le E hρ0 hρ) (norm_nonneg _) (norm_coeff_map_taylorCompleted_le Y E x)
  rwa [constantCoeff_map, Y.tayj_c] at h

lemma taylorEvalHom_completedCoord {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) (m : Fin n) :
    taylorEvalHom Y E ha (Y.εj m) = E.i (Y.εj m) + extendByZero n a m := by
  rw [taylorEvalHom_apply, Y.tayj_ε, map_add, map_C, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_extendByZero_lt_one E ha) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; rfl

end
end Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
