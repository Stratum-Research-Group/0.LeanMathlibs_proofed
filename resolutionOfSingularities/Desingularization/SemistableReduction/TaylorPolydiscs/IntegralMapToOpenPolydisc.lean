import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.TaylorPolydiscs.FiberHomogeneityJacobian
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralMapToOpenPolydisc (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) ∧ ‖constantCoeff (τ m)‖ < 1

noncomputable def comp (τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m)

noncomputable def mapPoint (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j → P) : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (τ m)

noncomputable def idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m

lemma isBounded_of_isIntegral {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

lemma supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h

lemma isIntegral_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I).trans h

lemma exists_radius_lt_one_of_isIntegralMapToOpenPolydisc {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j → P} (hτ : IsIntegralMapToOpenPolydisc τ) (hσ : IsIntegralMapToOpenPolydisc σ) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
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

lemma memOpenPolydisc_zero : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp

lemma isIntegralMapToOpenPolydisc_of_radius_lt_one {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ : ρ < 1) : IsIntegralMapToOpenPolydisc τ :=
  fun m => ⟨(h m).1, lt_of_le_of_lt (h m).2 hρ⟩

lemma isIntegralMapToOpenPolydisc_of_isAutomorphism {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) : IsIntegralMapToOpenPolydisc τ := h.1

lemma isIntegral_X (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma isIntegralMapToOpenPolydisc_idTuple : IsIntegralMapToOpenPolydisc (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => ⟨isIntegral_X m, by simp [idTuple]⟩

lemma comp_idTuple (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : comp τ idTuple = τ := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X τ m

lemma idTuple_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : comp idTuple τ = τ := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self (τ m)

lemma eval_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    simp only [Pi.zero_apply]
    exact zero_pow (Finsupp.mem_support_iff.1 hm)

lemma mapPoint_zero (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : mapPoint τ 0 = fun m => constantCoeff (τ m) := by
  funext m; exact eval_zero _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isIntegralMapToOpenPolydisc_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) (hσ : IsIntegralMapToOpenPolydisc σ) : IsIntegralMapToOpenPolydisc (comp τ σ) := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc hτ hσ (memOpenPolydisc_zero (P := P))
  exact isIntegralMapToOpenPolydisc_of_radius_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hτ' hσ' h0 h1.le) h1

lemma isBounded_subst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc hτ hτ (memOpenPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ' h0 h1.le hf

lemma supNorm_subst_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc hτ hτ (memOpenPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτ' h0 h1.le hf

lemma isIntegral_subst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) :=
  isIntegral_of_supNorm_le_one (isBounded_subst hτ (isBounded_of_isIntegral hf))
    ((supNorm_subst_le hτ (isBounded_of_isIntegral hf)).trans (supNorm_le_one hf))

lemma subst_subst {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) (hσ : IsIntegralMapToOpenPolydisc σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (comp τ σ) f := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc hτ hσ (memOpenPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hτ' hσ' h0 h1 hf

lemma comp_assoc {τ σ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) (hσ : IsIntegralMapToOpenPolydisc σ) (hδ : IsIntegralMapToOpenPolydisc δ) :
    comp τ (comp σ δ) = comp (comp τ σ) δ := by
  funext m; exact subst_subst hτ hσ (isBounded_of_isIntegral (hδ m).1)

lemma memOpenPolydisc_mapPoint {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint τ a) := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc hτ hτ ha
  exact fun m => lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hτ' h0 h1.le hρ m) h1

lemma eval_subst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τ a) f := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc hτ hτ ha
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hτ' h0 h1 hρ hf

lemma mapPoint_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) (hσ : IsIntegralMapToOpenPolydisc σ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    mapPoint (comp τ σ) a = mapPoint σ (mapPoint τ a) := by
  funext m; exact eval_subst hτ ha (isBounded_of_isIntegral (hσ m).1)

lemma constantCoeff_subst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← eval_zero, eval_subst hτ memOpenPolydisc_zero hf, mapPoint_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
variable (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖)
include hg

lemma continuous_isometricEquiv : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous

lemma norm_symm_apply : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
  conv_rhs => rw [← g.apply_symm_apply x]
  rw [hg]

lemma map_tsum {ι : Type*} (f : ι → P) : g (∑' i, f i) = ∑' i, g (f i) :=
  Function.LeftInverse.map_tsum (g := (g : P →+* P)) f (continuous_isometricEquiv g hg) (continuous_isometricEquiv g.symm (norm_symm_apply g hg))
    (fun x => g.symm_apply_apply x)

omit hg in
lemma coeff_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (map (g : P →+* P) f) = g (coeff I f) :=
  MvPowerSeries.coeff_map _ _ _

lemma isIntegral_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (g : P →+* P) f) := fun I => by
  rw [coeff_map, hg]; exact hf I

lemma isBounded_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : P →+* P) f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

omit hg in
lemma map_symm_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

omit hg in
lemma map_map_symm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp

omit hg in
lemma substMonomial_map (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map (g : P →+* P) (τ m)) I = map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]

omit hg in
lemma evalMonomial_map (a : Fin j → P) (I : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => g (a m)) I = g (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma map_subst (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map (g : P →+* P) (τ m)) (map (g : P →+* P) f) := by
  ext J
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, map_tsum g hg]
  congr 1; funext I
  rw [map_mul, substMonomial_map, coeff_map, coeff_map]

lemma eval_map (a : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (a m)) (map (g : P →+* P) f) = g (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_tsum g hg]
  congr 1; funext I
  rw [map_mul, evalMonomial_map, coeff_map]

lemma memOpenPolydisc_map {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => g (a m)) := fun m => by
  rw [hg]; exact ha m

lemma isIntegralMapToOpenPolydisc_map {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralMapToOpenPolydisc τ) : IsIntegralMapToOpenPolydisc (fun m => map (g : P →+* P) (τ m)) := fun m =>
  ⟨isIntegral_map g hg (hτ m).1, by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, hg,
    coeff_zero_eq_constantCoeff_apply]; exact (hτ m).2⟩

end

end Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement
