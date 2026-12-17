import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IsometricCoefficientMaps
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem norm_eq_of_norm_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] {a b : P}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (a - b) b
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (b - a) a
  rw [norm_sub_rev] at h2
  refine le_antisymm (h1.trans (max_le h.le le_rfl)) ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h (not_lt.2 h3)
  · exact h3

theorem norm_sub_le_max {P : Type u} [NormedField P] [IsUltrametricDist P] (a b : P) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

@[reducible] noncomputable def lowerSum (n n' : ℕ) : LinearOrder (Fin n ⊕ Fin n') :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P]

noncomputable def evalTaylor {L : Type u} [Ring L] (T : L →+* MvPowerSeries σ P) (hT : ∀ x, IsBounded (T x))
    (a : σ → P) (ha : ∀ m, ‖a m‖ < 1) : L →+* P where
  toFun x := evalAt a (T x)
  map_one' := by rw [map_one, eval_one]
  map_mul' x y := by rw [map_mul, eval_mul ha (hT x) (hT y)]
  map_zero' := by rw [map_zero, eval_zero]
  map_add' x y := by rw [map_add, eval_add ha (hT x) (hT y)]

theorem taylorEval_apply {L : Type u} [Ring L] (T : L →+* MvPowerSeries σ P) (hT : ∀ x, IsBounded (T x))
    (a : σ → P) (ha : ∀ m, ‖a m‖ < 1) (x : L) : evalTaylor T hT a ha x = evalAt a (T x) := rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

theorem norm_unit_le (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) (i : Fin j) : ‖(T.u i : P)‖ ≤ 1 :=
  ((T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i)

theorem exists_normalized (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) (hbig : LargeAction k P) (hUU : HullDynamics.unitSubgroup.{u} p) (hDenseOrbitProperty : GeometricFields.DenseOrbitProperty.{u})
    (AA : Subring P) (hK : ∀ c ∈ T.K', c ∈ AA) (y : AA →+* P) (hy : IsGoodReduction T.K' AA y) :
    ∃ ρ : P ≃+* P, (∀ w, w ≠ 0 → ‖ρ w - w‖ < ‖w‖) ∧
      (∃ c : ℝ, c < 1 ∧ ∀ w ∈ T.KK, ‖ρ w - w‖ ≤ c * ‖w‖) ∧
      ∀ c (hc : c ∈ T.K'), y ⟨c, hK c hc⟩ = ρ c := by
  classical
  have : CompleteSpace P := GaussNormEstimates.completeSpace_of_sphericallyComplete hbig.sph
  let := lowerSum n n'
  obtain ⟨hyle, c, hc1, hyc⟩ := hy
  set e : Fin j → P := fun i => y ⟨T.u i, hK _ (T.u i).2⟩ - T.u i with he_def
  have hec : ∀ i, ‖e i‖ ≤ max c 0 := by
    intro i
    have h1 := hyc ⟨T.u i, hK _ (T.u i).2⟩ (T.u i).2
    have h2 := norm_unit_le T i
    refine h1.trans ?_
    rcases le_total c 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_right h h2).trans (le_max_left _ _)
  have he : GlobalFrames.IsInDomain e := fun i => (hec i).trans_lt (max_lt hc1 one_pos)
  let E0 : FieldExtensionData k P := ⟨P, hbig, AlgHom.id k P, fun _ => rfl⟩
  obtain ⟨a, ha, hae⟩ := T.st_surj E0 e he
  have hmap : ∀ f : MvPowerSeries (Fin n ⊕ Fin n') P,
      map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := fun f => by ext; simp
  have hae' : ∀ i, evalAt a (T.st i) = e i := fun i => by
    have := hae i; rwa [hmap] at this
  have hT : ∀ x, IsBounded (T.taylorExpansion x) := fun x => ⟨‖x‖, T.taylorExpansion_le x⟩
  obtain ⟨r, hr0, hr1, hra⟩ := exists_radius ha
  let σL := evalTaylor T.taylorExpansion hT a ha
  have hσ : ∀ x : T.KK, ‖σL x - x‖ ≤ r * ‖(x : P)‖ := by
    intro x
    have := norm_eval_sub_const_le hr0 hr1 hra (norm_nonneg _) (T.taylorExpansion_le x)
    rwa [T.taylorExpansion_coeff] at this
  have hσ' : ∀ x : T.KK, x ≠ 0 → ‖σL x - x‖ < ‖(x : P)‖ := by
    intro x hx
    have hx' : 0 < ‖(x : P)‖ := norm_pos_iff.2 (by exact_mod_cast hx)
    exact (hσ x).trans_lt (by nlinarith)
  have := hbig.ac
  obtain ⟨ρ, hρ1, hρ2⟩ := hDenseOrbitProperty P hbig.sph T.KK σL hσ'
  refine ⟨ρ, hρ1, ⟨r, hr1, fun w hw => ?_⟩, ?_⟩
  · have := hρ2 ⟨w, hw⟩; simp only at this; rw [this]; exact hσ ⟨w, hw⟩
  let φ : T.K' →+* P := y.comp (T.K'.subtype.codRestrict AA fun x => hK x x.2)
  let φ' : T.K' →+* P := σL.comp (Subfield.inclusion T.le₂)
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := fun x => hyle _
  have hbd : ∀ x : T.K', ‖φ' x - φ x‖ ≤ max r (max c 0) * ‖x‖ := by
    intro x
    have h1 : ‖φ' x - (x : P)‖ ≤ r * ‖(x : P)‖ := hσ ⟨x, T.le₂ x.2⟩
    have h2 : ‖φ x - (x : P)‖ ≤ c * ‖(x : P)‖ := hyc _ x.2
    have h3 : φ' x - φ x = (φ' x - x) - (φ x - x) := by ring
    rw [h3]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (norm_nonneg _))
  have hagree : ∀ m, φ' (T.u m) = φ (T.u m) := by
    intro m
    have hst := T.st_eq m
    have ht : T.taylorExpansion ⟨T.u m, T.le₂ (T.u m).2⟩ = T.st m + C ((T.u m : T.K') : P) := by
      rw [hst]; ring
    change evalAt a (T.taylorExpansion ⟨T.u m, T.le₂ (T.u m).2⟩) = y ⟨T.u m, hK _ (T.u m).2⟩
    rw [ht, eval_add ha ?_ (hasBoundedCoeffs_C _), hae', eval_C, he_def]
    · ring
    · rw [hst]; exact hasBoundedCoeffs_sub (hT _) (hasBoundedCoeffs_C _)
  have huniq := (hUU T.K' (Fin j) T.u T.opb P φ hφle).1 φ' (max r (max c 0))
    (max_lt hr1 (max_lt hc1 one_pos)) hbd hagree
  intro w hw
  have h1 : φ ⟨w, hw⟩ = φ' ⟨w, hw⟩ := by rw [huniq]
  have h2 := hρ2 ⟨w, T.le₂ hw⟩
  exact h1.trans h2.symm

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries
