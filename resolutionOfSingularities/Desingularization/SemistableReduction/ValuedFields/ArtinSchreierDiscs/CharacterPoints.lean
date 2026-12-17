import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ComponentDecomposition
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma tsub_le (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_character_le (χ : bounded (Fin j) P →ₐ[P] P) (x : bounded (Fin j) P) : ‖χ x‖ ≤ supNorm (x : series j P) := by
  classical
  by_contra hlt
  push Not at hlt
  have hx : IsBounded (x : series j P) := x.2
  set lam := χ x with hlamdef
  have hlam : 0 < ‖lam‖ := (supNorm_nonneg _).trans_lt hlt
  set y : series j P := (x : series j P) - C lam with hydef
  have hy0 : ‖constantCoeff y‖ = ‖lam‖ := by
    simp only [y, map_sub, constantCoeff_C]
    have h1 : ‖constantCoeff (x : series j P)‖ < ‖lam‖ := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact (norm_coeff_le_supNorm hx 0).trans_lt hlt
    rw [← norm_neg lam]
    apply Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse.norm_eq_of_sub_lt
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg]
    exact h1
  have hyN : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant y := by
    refine ⟨fun h => by rw [h, norm_zero] at hy0; exact hlam.ne hy0, fun I => ?_⟩
    rw [hy0]
    simp only [y, map_sub]
    refine (tsub_le _ _).trans (max_le ((norm_coeff_le_supNorm hx I).trans hlt.le) ?_)
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact hlam.le
  obtain ⟨hinvB, hinv⟩ := norm_inv_const hyN
  have hyB : IsBounded y := hasBoundedCoeffs_sub hx (hasBoundedCoeffs_C _)
  have h1 : (⟨y, hyB⟩ : bounded (Fin j) P) * ⟨y⁻¹, hinvB⟩ = 1 := Subtype.ext hinv
  have h2 := congrArg χ h1
  rw [map_mul, map_one] at h2
  have h3 : χ ⟨y, hyB⟩ = 0 := by
    have : (⟨y, hyB⟩ : bounded (Fin j) P) = x - algebraMap P _ lam :=
      Subtype.ext (by simp [y, algebraMap_powerSeries])
    rw [this, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [h3, zero_mul] at h2
  exact zero_ne_one h2

def radical (p : ℕ) (w : Fin j → series j P) : Prop :=
  ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧
    supNorm (f ^ p ^ e - subst w g) ≤ c

variable {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P}

lemma point_mem_disk (hB : IntegralBasis w d bas) {p : ℕ} (hp : 0 < p) (hrad : radical p w) {z : Fin j → P} (hz : IsInDomain z)
    (χ : bounded (Fin j) P →ₐ[P] P)
    (hχ : ∀ (c : series j P) (hc : IsBounded c), χ ⟨subst w c, hB.hasBoundedCoeffs_map hc⟩ = evalAt z c) :
    IsInDomain fun m => χ ⟨X m, hasBoundedCoeffs_X m⟩ := by
  intro m
  obtain ⟨e, c0, hc0, hr⟩ := hrad
  obtain ⟨g, hg, hs⟩ := hr (X m) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isIntegral_X m)
  have hgB : IsBounded g := ⟨1, hg⟩
  have hyB : IsBounded ((X m : series j P) ^ p ^ e - subst w g) :=
    hasBoundedCoeffs_sub (hasBoundedCoeffs_pow (hasBoundedCoeffs_X m) _) (hB.hasBoundedCoeffs_map hgB)
  have h1 : ‖χ ⟨_, hyB⟩‖ ≤ c0 := (norm_character_le χ _).trans hs
  have h2 : χ ⟨_, hyB⟩ = (χ ⟨X m, hasBoundedCoeffs_X m⟩) ^ (p ^ e) - evalAt z g := by
    have : (⟨_, hyB⟩ : bounded (Fin j) P) =
        (⟨X m, hasBoundedCoeffs_X m⟩ : bounded (Fin j) P) ^ (p ^ e) - ⟨subst w g, hB.hasBoundedCoeffs_map hgB⟩ :=
      Subtype.ext (by simp)
    rw [this, map_sub, map_pow, hχ g hgB]
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne'
  have hg0 : ‖constantCoeff g‖ ≤ c0 := by
    have := norm_coeff_le_supNorm hyB 0
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_pow, constantCoeff_X, zero_pow hpe,
      hB.map_isConstant, zero_sub, norm_neg] at this
    exact this.trans hs
  have hev : ‖evalAt z g‖ < 1 := by
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hz
    have := Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse.norm_evalAt_sub_const_le hρ0 hρ1.le hρ hz hgB zero_le_one
      (fun I _ => hg I)
    calc ‖evalAt z g‖ = ‖(evalAt z g - constantCoeff g) + constantCoeff g‖ := by
          rw [sub_add_cancel]
      _ ≤ max ‖evalAt z g - constantCoeff g‖ ‖constantCoeff g‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt (by linarith) (by linarith)
  have h4 : ‖χ ⟨X m, hasBoundedCoeffs_X m⟩‖ ^ (p ^ e) < 1 := by
    rw [← norm_pow]
    have : (χ ⟨X m, hasBoundedCoeffs_X m⟩) ^ (p ^ e) = χ ⟨_, hyB⟩ + evalAt z g := by
      rw [h2, sub_add_cancel]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by linarith) hev)
  by_contra hge
  push Not at hge
  exact absurd h4 (not_lt.2 (one_le_pow₀ hge))

theorem character_eq (χ : bounded (Fin j) P →ₐ[P] P) {a : Fin j → P} (ha : IsInDomain a)
    (hχX : ∀ m, χ ⟨X m, hasBoundedCoeffs_X m⟩ = a m) (x : bounded (Fin j) P) : χ x = evalAt a x := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have key : ∀ (n : ℕ) (x : bounded (Fin j) P), ‖χ x - evalAt a x‖ ≤ supNorm (x : series j P) * ρ ^ n := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [pow_zero, mul_one]
      exact (tsub_le _ _).trans
        (max_le (norm_character_le χ x) (norm_eval_le (fun m => (ha m).le) _ x.2))
    | succ n ih =>
      intro x
      let gO : Fin j → bounded (Fin j) P := fun m => ⟨partition (x : series j P) m, (hasBoundedCoeffs_component x.2 m).1⟩
      have hx : x = algebraMap P _ (constantCoeff (x : series j P)) +
          ∑ m, (⟨X m, hasBoundedCoeffs_X m⟩ : bounded (Fin j) P) * gO m := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, Subalgebra.coe_algebraMap, algebraMap_powerSeries,
          AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, gO]
        exact eq_add_component _
      have hev : ∀ y : bounded (Fin j) P, evalAt a (y : series j P) = evalHom a ha y := fun _ => rfl
      have hXe : ∀ m, evalHom a ha ⟨X m, hasBoundedCoeffs_X m⟩ = a m := fun m => eval_X a m
      have hD : χ x - evalAt a x = ∑ m, a m * (χ (gO m) - evalAt a (gO m)) := by
        rw [hev]
        conv_lhs => rw [hx]
        simp only [map_add, map_sum, map_mul, AlgHom.commutes, hχX, hXe, hev]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hD]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (supNorm_nonneg _) (pow_nonneg hρ0 _)) fun m _ => ?_
      rw [norm_mul]
      calc ‖a m‖ * ‖χ (gO m) - evalAt a (gO m)‖ ≤ ρ * (supNorm (partition (x : series j P) m) * ρ ^ n) :=
            mul_le_mul (hρ m) (ih _) (norm_nonneg _) hρ0
        _ ≤ ρ * (supNorm (x : series j P) * ρ ^ n) := by
            gcongr
            exact (hasBoundedCoeffs_component x.2 m).2
        _ = supNorm (x : series j P) * ρ ^ (n + 1) := by ring
  exact sub_eq_zero.1 (eq_zero_of_norm_le_pow hρ0 hρ1 fun N => key N x)

theorem exists_point_of_character (hB : IntegralBasis w d bas) {p : ℕ} (hp : 0 < p) (hrad : radical p w) {z : Fin j → P}
    (hz : IsInDomain z) (χ : bounded (Fin j) P →ₐ[P] P)
    (hχ : ∀ (c : series j P) (hc : IsBounded c), χ ⟨subst w c, hB.hasBoundedCoeffs_map hc⟩ = evalAt z c) :
    ∃ a, IsInDomain a ∧ (∀ x : bounded (Fin j) P, χ x = evalAt a x) ∧ ∀ m, evalAt a (w m) = z m := by
  have ha := point_mem_disk hB hp hrad hz χ hχ
  refine ⟨_, ha, character_eq χ ha (fun m => rfl), fun m => ?_⟩
  have hwB : IsBounded (w m) := ⟨1, (hB.w0 m).1⟩
  rw [← character_eq χ ha (fun m => rfl) ⟨w m, hwB⟩]
  have : (⟨w m, hwB⟩ : bounded (Fin j) P) = ⟨subst w (X m), hB.hasBoundedCoeffs_map (hasBoundedCoeffs_X m)⟩ :=
    Subtype.ext (hB.map_X m).symm
  rw [this, hχ _ (hasBoundedCoeffs_X m), eval_X]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber
