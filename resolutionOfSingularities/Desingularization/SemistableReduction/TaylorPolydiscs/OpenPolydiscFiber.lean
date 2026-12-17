import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierRoots
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers

variable {j : ℕ}

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma isInt_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma isInt_C_of_norm_le_one {c : E} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma integralWithZeroConstantCoeff_subst {W V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IntegralWithZeroConstantCoeff W) (hV : IntegralWithZeroConstantCoeff V) : IntegralWithZeroConstantCoeff fun m => subst W (V m) := by
  intro m
  have h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (V m)) ∧ ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (V m))‖ ≤ 0 :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp (hW.admissible le_rfl) (hV.admissible le_rfl) le_rfl zero_le_one m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hW m).2)] at h
  exact ⟨h.1, norm_le_zero_iff.1 h.2⟩

lemma artinSchreierSubst_self (p : ℕ) (a : Fin j) (π : E) : artinSchreierSubst p a π a = X a ^ p - C (π ^ (p - 1)) * X a := by
  simp [artinSchreierSubst]

lemma artinSchreierSubst_of_ne (p : ℕ) {a m : Fin j} (π : E) (hm : m ≠ a) : artinSchreierSubst p a π m = X m := by
  simp [artinSchreierSubst, hm]

lemma integralWithZeroConstantCoeff_artinSchreierSubst {p : ℕ} (hp : 1 ≤ p) (a : Fin j) {π : E} (hπ : ‖π‖ ≤ 1) : IntegralWithZeroConstantCoeff (artinSchreierSubst p a π) := by
  intro m
  rcases eq_or_ne m a with rfl | hm
  · rw [artinSchreierSubst_self]
    refine ⟨(Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j E).sub_mem ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j E).pow_mem (isInt_X m) p)
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j E).mul_mem (isInt_C_of_norm_le_one ?_) (isInt_X m)), ?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
    · simp [zero_pow (by omega : p ≠ 0)]
  · rw [artinSchreierSubst_of_ne p π hm]; exact ⟨isInt_X m, by simp⟩

lemma integralWithZeroConstantCoeff_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsAutFixingOrigin v) : IntegralWithZeroConstantCoeff v := fun m => ⟨(hv.1.1 m).1, hv.2 m⟩

theorem integralWithZeroConstantCoeff_of_isArtinSchreierTower {p : ℕ} (hp : 1 ≤ p) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) : IntegralWithZeroConstantCoeff W := by
  induction h with
  | base v hv => exact integralWithZeroConstantCoeff_of_isAutFixingOrigin hv
  | step r w a π v _ _ hπ1 hv ih => exact integralWithZeroConstantCoeff_subst ih (integralWithZeroConstantCoeff_subst (integralWithZeroConstantCoeff_artinSchreierSubst hp a hπ1.le) (integralWithZeroConstantCoeff_of_isAutFixingOrigin hv))

lemma evalAt_zero_eq_constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → E) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → E) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      exact Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)])
    rw [this, mul_zero]

variable [CompleteSpace E]

theorem exists_inverse_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsAutFixingOrigin v) : ∃ v' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E, IntegralWithZeroConstantCoeff v' ∧
    (∀ m, subst v (v' m) = X m) ∧ ∀ m, subst v' (v m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hv.1
  have hvA := integralWithZeroConstantCoeff_of_isAutFixingOrigin hv
  have h0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have := congrArg (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → E)) (h1 m)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (hvA.admissible le_rfl) le_rfl zero_lt_one (fun _ => by simp) (hσ.1 m).1.hasBoundedCoeffs,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at this
    have e0 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → E) (v m)) = 0 := by
      funext m; rw [evalAt_zero_eq_constantCoeff, hvA m |>.2]; rfl
    rw [e0, evalAt_zero_eq_constantCoeff] at this
    exact this
  refine ⟨σ', fun m => ⟨(hσ.1 m).1, h0 m⟩, fun m => ?_, fun m => ?_⟩
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv.2]; exact h1 m
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]; exact h2 m

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : E →+* H)

noncomputable def evalMapped (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (e : Fin j → H) : Fin j → H :=
  fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m))

def openPolydiscFiber (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (z : Fin j → H) : Set (Fin j → H) := {e | InOpenUnitPolydisc e ∧ evalMapped ι W e = z}

variable {ι}

lemma inOpenPolydisc_evalMapped (hι : IsIsometric ι) {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IntegralWithZeroConstantCoeff W) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalMapped ι W e) := inOpenPolydisc_evalAt (integralWithZeroConstantCoeff_map ι hι hW) he

lemma evalMapped_evalMapped_of_subst_eq_X (hι : IsIsometric ι) {W V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IntegralWithZeroConstantCoeff W) (hV : IntegralWithZeroConstantCoeff V)
    (h : ∀ m, subst W (V m) = X m) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) : evalMapped ι V (evalMapped ι W e) = e := by
  funext m
  show Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m))) (map ι (V m)) = e m
  rw [← evalAt_map_subst ι hι hW (hV m).1.hasBoundedCoeffs he, h m, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma eq_of_evalMapped_eq (hι : IsIsometric ι) {W V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IntegralWithZeroConstantCoeff W) (hV : IntegralWithZeroConstantCoeff V)
    (h : ∀ m, subst W (V m) = X m) {e e' : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) (he' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e')
    (hee : evalMapped ι W e = evalMapped ι W e') : e = e' := by
  rw [← evalMapped_evalMapped_of_subst_eq_X hι hW hV h he, ← evalMapped_evalMapped_of_subst_eq_X hι hW hV h he', hee]

lemma evalMapped_artinSchreierSubst (_hι : IsIsometric ι) (p : ℕ) (a : Fin j) (π : E) {y : Fin j → H} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    evalMapped ι (artinSchreierSubst p a π) y = artinSchreierMap p a (ι π) y := by
  funext m
  simp only [evalMapped, artinSchreierMap]
  rcases eq_or_ne m a with rfl | hm
  · rw [if_pos rfl, artinSchreierSubst_self, map_sub (map ι), map_pow (map ι), map_mul (map ι), map_X, map_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X,
      map_pow ι]
  · rw [if_neg hm, artinSchreierSubst_of_ne p π hm, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalMapped_subst_artinSchreierSubst_subst (hι : IsIsometric ι) {p : ℕ} (hp : 1 ≤ p) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hw : IntegralWithZeroConstantCoeff w) (a : Fin j)
    {π : E} (hπ : ‖π‖ ≤ 1) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IntegralWithZeroConstantCoeff v) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) :
    evalMapped ι (fun m => subst w (subst (artinSchreierSubst p a π) (v m))) e = evalMapped ι v (artinSchreierMap p a (ι π) (evalMapped ι w e)) := by
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalMapped ι w e) := inOpenPolydisc_evalMapped hι hw he
  have hASv := integralWithZeroConstantCoeff_subst (integralWithZeroConstantCoeff_artinSchreierSubst hp a hπ) hv
  funext m
  show Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (subst w (subst (artinSchreierSubst p a π) (v m)))) = _
  rw [evalAt_map_subst ι hι hw (hASv m).1.hasBoundedCoeffs he]
  show Desingularization.NonarchimedeanAnalysis.evalTsum (evalMapped ι w e) (map ι (subst (artinSchreierSubst p a π) (v m))) = _
  rw [evalAt_map_subst ι hι (integralWithZeroConstantCoeff_artinSchreierSubst hp a hπ) (hv m).1.hasBoundedCoeffs hy]
  show Desingularization.NonarchimedeanAnalysis.evalTsum (evalMapped ι (artinSchreierSubst p a π) (evalMapped ι w e)) (map ι (v m)) = _
  rw [evalMapped_artinSchreierSubst hι p a π hy]; rfl

end
end Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers
