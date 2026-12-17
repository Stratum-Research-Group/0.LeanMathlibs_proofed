import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ZeroFiberAutomorphisms
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSeries
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FlatTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAutomorphism_comp {δ δ' : Fin j → series j P} (hδ : IsAutomorphism δ) (hδ' : IsAutomorphism δ') : IsAutomorphism (comp δ δ') := by
  refine ⟨admissible_comp (admissible_of_isAutomorphism hδ) (admissible_of_isAutomorphism hδ'), ?_⟩
  obtain ⟨ρ, h0, h1, hA, hA', -⟩ := exists_admissible_rep (admissible_of_isAutomorphism hδ) (admissible_of_isAutomorphism hδ') (zero_mem_disk (P := P))
  have hj : jacobian (comp δ δ') = comparison δ (jacobian δ') * jacobian δ := jacobian_comp hA hA' h0 h1
  rw [hj, map_mul, norm_mul, constantCoeff_comp (admissible_of_isAutomorphism hδ)
    (TowerData.isBounded_of_isLocallyConstant (TowerData.constScale_jacobian_aut hδ')),
    FiberHomeomorphism.norm_eval_const (TowerData.constScale_jacobian_aut hδ') (fun m => (hδ.1 m).2), hδ'.2, hδ.2,
    one_mul]

lemma displacement_comp {δ δ' : Fin j → series j P} (hδ : IsAutomorphism δ) (hδ' : IsAutomorphism δ') {ρ : ℝ}
    (h : ∀ m, supNorm (δ m - X m) ≤ ρ) (h' : ∀ m, supNorm (δ' m - X m) ≤ ρ) (m : Fin j) :
    supNorm (comp δ δ' m - X m) ≤ ρ := by
  obtain ⟨ρ', h0, h1, hA, -, -⟩ := exists_admissible_rep (admissible_of_isAutomorphism hδ) (admissible_of_isAutomorphism hδ') (zero_mem_disk (P := P))
  have hb' : IsBounded (δ' m - X m) := hasBoundedCoeffs_sub ⟨1, (hδ'.1 m).1⟩ (hasBoundedCoeffs_X m)
  have he : comp δ δ' m - X m = comparison δ (δ' m - X m) + (δ m - X m) := by
    have : comp δ δ' m = comparison δ ((δ' m - X m) + X m) := by simp [comp]
    rw [this, comp_add hA h0 h1 hb' (hasBoundedCoeffs_X m), comp_X]; ring
  rw [he]
  exact (supNorm_add_le (isBounded_comp (admissible_of_isAutomorphism hδ) hb') (hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (hasBoundedCoeffs_X m))).trans
    (max_le ((Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement.supNorm_comp_le (admissible_of_isAutomorphism hδ) hb').trans (h' m)) (h m))

lemma freeGroup_of {Δ : Set (Fin j → series j P)} {ρ : ℝ} {β : Fin j → series j P}
    (hβ : ∀ m, IsBounded (β m)) (hfin : Δ.Finite) (hone : (fun m => X m) ∈ Δ)
    (hiff : ∀ δ, δ ∈ Δ ↔ IsAutomorphism δ ∧ (∀ m, supNorm (δ m - X m) ≤ ρ) ∧ ∀ m, comparison δ (β m) = β m)
    (hfree : ∀ δ ∈ Δ, (∀ m, constantCoeff (δ m) = 0) → δ = fun m => X m) : FreeFiniteAction Δ ρ where
  fin := hfin
  one := hone
  aut := fun δ hδ => ⟨((hiff δ).1 hδ).1, ((hiff δ).1 hδ).2.1⟩
  mul := fun δ hδ δ' hδ' => by
    obtain ⟨a, d, b⟩ := (hiff δ).1 hδ
    obtain ⟨a', d', b'⟩ := (hiff δ').1 hδ'
    refine (hiff _).2 ⟨isAutomorphism_comp a a', displacement_comp a a' d d', fun m => ?_⟩
    change comparison (comp δ δ') (β m) = β m
    rw [← Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement.comp_comp (admissible_of_isAutomorphism a) (admissible_of_isAutomorphism a') (hβ m), b' m, b m]
  free := hfree

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma adjoint_of_w {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) : Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement.IsAdmissible w :=
  fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact one_pos⟩

lemma eval_subst {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    {a : Fin j → P} (ha : IsInDomain a) {f : series j P} (hf : IsBounded f) :
    evalAt a (subst w f) = evalAt (point w a) f := by
  rw [← comp_eq_subst (fun m => (hw m).2)]
  exact eval_comp (adjoint_of_w hw) ha hf

lemma subst_const {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    {f : series j P} (hf : IsBounded f) : constantCoeff (subst w f) = constantCoeff f := by
  rw [← eval_zero_point, eval_subst hw (zero_mem_disk (P := P)) hf, point_zero]
  have : (fun m => constantCoeff (w m)) = 0 := funext fun m => (hw m).2
  rw [this, eval_zero_point]

lemma point_w_zero {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) :
    point w 0 = 0 := by
  rw [point_zero]
  funext m
  exact (hw m).2

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FlatTower
