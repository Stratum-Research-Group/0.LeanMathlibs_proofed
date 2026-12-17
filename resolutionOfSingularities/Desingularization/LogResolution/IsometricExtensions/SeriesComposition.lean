import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.ConstantDisplacement

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralConstantCoeffLtOne (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) ∧ ‖constantCoeff (τ m)‖ < 1

noncomputable def comp (τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m)

noncomputable def mapPoint (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j → P) : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (τ m)

noncomputable def idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

lemma supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h

lemma hasIntegralCoeffs_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I).trans h

lemma exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j → P} (hτ : IsIntegralConstantCoeffLtOne τ) (hσ : IsIntegralConstantCoeffLtOne σ) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  let b : Fin j ⊕ (Fin j ⊕ Fin j) → P :=
    Sum.elim (fun m => constantCoeff (τ m)) (Sum.elim (fun m => constantCoeff (σ m)) a)
  have hb : ∀ x, ‖b x‖ < 1 := by
    rintro (m | m | m)
    · exact (hτ m).2
    · exact (hσ m).2
    · exact ha m
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  exact ⟨ρ, h0, h1, fun m => ⟨(hτ m).1, h (Sum.inl m)⟩, fun m => ⟨(hσ m).1, h (Sum.inr (Sum.inl m))⟩,
    fun m => h (Sum.inr (Sum.inr m))⟩

lemma inOpenUnitPolydisc_zero : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp

lemma isIntegralConstantCoeffLtOne_of_isAdmissibleSubst {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ : ρ < 1) : IsIntegralConstantCoeffLtOne τ :=
  fun m => ⟨(h m).1, lt_of_le_of_lt (h m).2 hρ⟩

lemma isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) : IsIntegralConstantCoeffLtOne τ := h.1

lemma hasIntegralCoeffs_X (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma isIntegralConstantCoeffLtOne_idTuple : IsIntegralConstantCoeffLtOne (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => ⟨hasIntegralCoeffs_X m, by simp [idTuple]⟩

lemma comp_idTuple (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : comp τ idTuple = τ := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X τ m

lemma idTuple_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : comp idTuple τ = τ := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self (τ m)

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    simp only [Pi.zero_apply]
    exact zero_pow (Finsupp.mem_support_iff.1 hm)

lemma mapPoint_zero (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : mapPoint τ 0 = fun m => constantCoeff (τ m) := by
  funext m; exact evalTsum_zero _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isIntegralConstantCoeffLtOne_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) (hσ : IsIntegralConstantCoeffLtOne σ) : IsIntegralConstantCoeffLtOne (comp τ σ) := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne hτ hσ (inOpenUnitPolydisc_zero (P := P))
  exact isIntegralConstantCoeffLtOne_of_isAdmissibleSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hτ' hσ' h0 h1.le) h1

lemma hasBoundedCoeffs_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne hτ hτ (inOpenUnitPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ' h0 h1.le hf

lemma supNorm_comp_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne hτ hτ (inOpenUnitPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτ' h0 h1.le hf

lemma hasIntegralCoeffs_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) :=
  hasIntegralCoeffs_of_supNorm_le_one (hasBoundedCoeffs_comp hτ (hasBoundedCoeffs_of_hasIntegralCoeffs hf))
    ((supNorm_comp_le hτ (hasBoundedCoeffs_of_hasIntegralCoeffs hf)).trans (supNorm_le_one hf))

lemma comp_comp_of_hasBoundedCoeffs {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) (hσ : IsIntegralConstantCoeffLtOne σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (comp τ σ) f := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne hτ hσ (inOpenUnitPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hτ' hσ' h0 h1 hf

lemma comp_assoc {τ σ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) (hσ : IsIntegralConstantCoeffLtOne σ) (hδ : IsIntegralConstantCoeffLtOne δ) :
    comp τ (comp σ δ) = comp (comp τ σ) δ := by
  funext m; exact comp_comp_of_hasBoundedCoeffs hτ hσ (hasBoundedCoeffs_of_hasIntegralCoeffs (hδ m).1)

lemma inOpenUnitPolydisc_mapPoint {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint τ a) := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne hτ hτ ha
  exact fun m => lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hτ' h0 h1.le hρ m) h1

lemma evalTsum_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τ a) f := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne hτ hτ ha
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hτ' h0 h1 hρ hf

lemma mapPoint_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) (hσ : IsIntegralConstantCoeffLtOne σ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    mapPoint (comp τ σ) a = mapPoint σ (mapPoint τ a) := by
  funext m; exact evalTsum_comp hτ ha (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ m).1)

lemma constantCoeff_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalTsum_zero, evalTsum_comp hτ inOpenUnitPolydisc_zero hf, mapPoint_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
variable (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖)
include hg

lemma continuous_automorphism : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous

lemma norm_symm_apply : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
  conv_rhs => rw [← g.apply_symm_apply x]
  rw [hg]

lemma map_tsum {ι : Type*} (f : ι → P) : g (∑' i, f i) = ∑' i, g (f i) :=
  Function.LeftInverse.map_tsum (g := (g : P →+* P)) f (continuous_automorphism g hg) (continuous_automorphism g.symm (norm_symm_apply g hg))
    (fun x => g.symm_apply_apply x)

omit hg in
lemma coeff_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (map (g : P →+* P) f) = g (coeff I f) :=
  MvPowerSeries.coeff_map _ _ _

lemma hasIntegralCoeffs_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (g : P →+* P) f) := fun I => by
  rw [coeff_map, hg]; exact hf I

lemma hasBoundedCoeffs_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : P →+* P) f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

omit hg in
lemma map_symm_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

omit hg in
lemma map_map_symm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp

omit hg in
lemma monomialSubst_map (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map (g : P →+* P) (τ m)) I = map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]

omit hg in
lemma monomialEval_map (a : Fin j → P) (I : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => g (a m)) I = g (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma map_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map (g : P →+* P) (τ m)) (map (g : P →+* P) f) := by
  ext J
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, map_tsum g hg]
  congr 1; funext I
  rw [map_mul, monomialSubst_map, coeff_map, coeff_map]

lemma evalTsum_map (a : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (a m)) (map (g : P →+* P) f) = g (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_tsum g hg]
  congr 1; funext I
  rw [map_mul, monomialEval_map, coeff_map]

lemma inOpenUnitPolydisc_map {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => g (a m)) := fun m => by
  rw [hg]; exact ha m

lemma isIntegralConstantCoeffLtOne_map {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) : IsIntegralConstantCoeffLtOne (fun m => map (g : P →+* P) (τ m)) := fun m =>
  ⟨hasIntegralCoeffs_map g hg (hτ m).1, by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, hg,
    coeff_zero_eq_constantCoeff_apply]; exact (hτ m).2⟩

end

end Desingularization.LogResolution.FiberSystems.ConstantDisplacement
