import Desingularization.SemistableReduction.PthRootSeries.LeadingVariablePart
open MvPowerSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_algHom_apply_le_supNorm (χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : ‖χ x‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  by_contra hlt
  push Not at hlt
  have hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := x.2
  set lam := χ x with hlamdef
  have hlam : 0 < ‖lam‖ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans_lt hlt
  set y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C lam with hydef
  have hy0 : ‖constantCoeff y‖ = ‖lam‖ := by
    simp only [y, map_sub, constantCoeff_C]
    have h1 : ‖constantCoeff (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ < ‖lam‖ := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx 0).trans_lt hlt
    rw [← norm_neg lam]
    apply Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian.norm_eq_of_sub_lt
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg]
    exact h1
  have hyN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm y := by
    refine ⟨fun h => by rw [h, norm_zero] at hy0; exact hlam.ne hy0, fun I => ?_⟩
    rw [hy0]
    simp only [y, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx I).trans hlt.le) ?_)
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact hlam.le
  obtain ⟨hinvB, hinv⟩ := isBounded_inv_and_mul_inv_of_hasConstantNorm hyN
  have hyB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have h1 : (⟨y, hyB⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) * ⟨y⁻¹, hinvB⟩ = 1 := Subtype.ext hinv
  have h2 := congrArg χ h1
  rw [map_mul, map_one] at h2
  have h3 : χ ⟨y, hyB⟩ = 0 := by
    have : (⟨y, hyB⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) = x - algebraMap P _ lam :=
      Subtype.ext (by simp [y, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C])
    rw [this, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [h3, zero_mul] at h2
  exact zero_ne_one h2

def IsRadicialOverSubst (p : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c

variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma inD_apply_X_of_apply_subst_eq_evalAt (hB : IsOrthonormalBasisOverSubst w d bas) {p : ℕ} (hp : 0 < p) (hrad : IsRadicialOverSubst p w) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z)
    (χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P)
    (hχ : ∀ (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c), χ ⟨subst w c, hB.isBounded_subst hc⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum z c) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ := by
  intro m
  obtain ⟨e, c0, hc0, hr⟩ := hrad
  obtain ⟨g, hg, hs⟩ := hr (X m) (Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.isIntegral_X m)
  have hgB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hg⟩
  have hyB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e - subst w g) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) _) (hB.isBounded_subst hgB)
  have h1 : ‖χ ⟨_, hyB⟩‖ ≤ c0 := (norm_algHom_apply_le_supNorm χ _).trans hs
  have h2 : χ ⟨_, hyB⟩ = (χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩) ^ (p ^ e) - Desingularization.NonarchimedeanAnalysis.evalTsum z g := by
    have : (⟨_, hyB⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) =
        (⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) ^ (p ^ e) - ⟨subst w g, hB.isBounded_subst hgB⟩ :=
      Subtype.ext (by simp)
    rw [this, map_sub, map_pow, hχ g hgB]
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne'
  have hg0 : ‖constantCoeff g‖ ≤ c0 := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hyB 0
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_pow, constantCoeff_X, zero_pow hpe,
      hB.constantCoeff_subst, zero_sub, norm_neg] at this
    exact this.trans hs
  have hev : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g‖ < 1 := by
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
    have := Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian.norm_evalAt_sub_constantCoeff_le hρ0 hρ1.le hρ hz hgB zero_le_one
      (fun I _ => hg I)
    calc ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g‖ = ‖(Desingularization.NonarchimedeanAnalysis.evalTsum z g - constantCoeff g) + constantCoeff g‖ := by rw [sub_add_cancel]
      _ ≤ max ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g - constantCoeff g‖ ‖constantCoeff g‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt (by linarith) (by linarith)
  have h4 : ‖χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩‖ ^ (p ^ e) < 1 := by
    rw [← norm_pow]
    have : (χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩) ^ (p ^ e) = χ ⟨_, hyB⟩ + Desingularization.NonarchimedeanAnalysis.evalTsum z g := by rw [h2, sub_add_cancel]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by linarith) hev)
  by_contra hge
  push Not at hge
  exact absurd h4 (not_lt.2 (one_le_pow₀ hge))

theorem algHom_eq_evalAt_of_apply_X (χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hχX : ∀ m, χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ = a m) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : χ x = Desingularization.NonarchimedeanAnalysis.evalTsum a x := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have key : ∀ (n : ℕ) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P), ‖χ x - Desingularization.NonarchimedeanAnalysis.evalTsum a x‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ρ ^ n := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [pow_zero, mul_one]
      exact (norm_sub_le_max _ _).trans
        (max_le (norm_algHom_apply_le_supNorm χ x) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha m).le) _ x.2))
    | succ n ih =>
      intro x
      let gO : Fin j → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := fun m => ⟨leadingVariablePart (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m, (isBounded_leadingVariablePart x.2 m).1⟩
      have hx : x = algebraMap P _ (constantCoeff (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
          ∑ m, (⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) * gO m := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C,
          AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, gO]
        exact eq_C_add_sum_X_mul_leadingVariablePart _
      have hev : ∀ y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, Desingularization.NonarchimedeanAnalysis.evalTsum a (y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha y := fun _ => rfl
      have hXe : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ = a m := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X a m
      have hD : χ x - Desingularization.NonarchimedeanAnalysis.evalTsum a x = ∑ m, a m * (χ (gO m) - Desingularization.NonarchimedeanAnalysis.evalTsum a (gO m)) := by
        rw [hev]
        conv_lhs => rw [hx]
        simp only [map_add, map_sum, map_mul, AlgHom.commutes, hχX, hXe, hev]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hD]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (pow_nonneg hρ0 _)) fun m _ => ?_
      rw [norm_mul]
      calc ‖a m‖ * ‖χ (gO m) - Desingularization.NonarchimedeanAnalysis.evalTsum a (gO m)‖ ≤ ρ * (Desingularization.NonarchimedeanAnalysis.supNorm (leadingVariablePart (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m) * ρ ^ n) :=
            mul_le_mul (hρ m) (ih _) (norm_nonneg _) hρ0
        _ ≤ ρ * (Desingularization.NonarchimedeanAnalysis.supNorm (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ρ ^ n) := by
            gcongr
            exact (isBounded_leadingVariablePart x.2 m).2
        _ = Desingularization.NonarchimedeanAnalysis.supNorm (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ρ ^ (n + 1) := by ring
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow hρ0 hρ1 fun N => key N x)

theorem exists_point_of_algHom_eq_evalAt_subst (hB : IsOrthonormalBasisOverSubst w d bas) {p : ℕ} (hp : 0 < p) (hrad : IsRadicialOverSubst p w) {z : Fin j → P}
    (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P)
    (hχ : ∀ (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c), χ ⟨subst w c, hB.isBounded_subst hc⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum z c) :
    ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ (∀ x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, χ x = Desingularization.NonarchimedeanAnalysis.evalTsum a x) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m := by
  have ha := inD_apply_X_of_apply_subst_eq_evalAt hB hp hrad hz χ hχ
  refine ⟨_, ha, algHom_eq_evalAt_of_apply_X χ ha (fun m => rfl), fun m => ?_⟩
  have hwB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := ⟨1, (hB.w0 m).1⟩
  rw [← algHom_eq_evalAt_of_apply_X χ ha (fun m => rfl) ⟨w m, hwB⟩]
  have : (⟨w m, hwB⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) = ⟨subst w (X m), hB.isBounded_subst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩ :=
    Subtype.ext (hB.subst_X m).symm
  rw [this, hχ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal
