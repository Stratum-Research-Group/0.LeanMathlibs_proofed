import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PowerCoefficients
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

lemma norm_eq_of_sub_lt {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {a b : Q}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = b + (a - b) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

section
variable {p j : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : GlobalFrame p j P} (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q] [CharP Q p]

theorem closure_eq_deckGroup (hFB : firstBreak.{u} p) (hFZ : FiniteZeros.{u}) (hTay : Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p)
    (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => (β m : series j P)))
    {ξ : G.E →+* Q} (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {π : G.E} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    {e : Fin j → Q} (he : ∀ m, ‖e m‖ ≤ ‖π‖)
    (hfib : ∀ m, evalAt e (map ξ (G.taylor (G.ψ (β m)))) = ξ (G.ψ (β m)))
    (hsep : ∀ e' : Fin j → Q, (∀ m, ‖e' m‖ ≤ ‖π‖) →
      (∀ m, evalAt e' (map ξ (G.taylor (G.ψ (β m)))) = ξ (G.ψ (β m))) →
      (∀ m, ‖e' m - e m‖ < ‖π‖) → e' = e) :
    ∃ ε : Fin j → series j Q, unitIntervalSet ε ∧ (∀ m, constantCoeff (ε m) = e m) ∧
      (∀ m, comparison ε (map ξ (G.taylor (G.ψ (β m)))) = map ξ (G.taylor (G.ψ (β m)))) ∧
      ∀ m, supNorm (ε m - X m) ≤ ‖π‖ := by
  have hE : CharP G.E p := charP_residueField (G := G)
  have ha : ∀ m, ‖e m‖ < 1 := fun m => (he m).trans_lt hπ1
  set T : G.E →+* Q := testPoint G.taylor_le hξ ha with hTdef
  have hTapp : ∀ x, T x = evalAt e (map ξ (G.taylor x)) := fun x => rfl
  have hTu : ∀ m, T (G.ψ (G.u m)) = ξ (G.ψ (G.u m)) + e m := fun m =>
    expansion_unit G.taylor_le hξ ha (fun m => G.taylor_unit m) m
  have hTsub : ∀ x, ‖T x - ξ x‖ ≤ ‖π‖ * ‖x‖ := fun x =>
    expansion_sub G.taylor_le hξ ha G.taylor_coeff (norm_nonneg _) hπ1.le he x
  have hTiso : ∀ x, ‖T x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · rw [← hξ x]
      refine norm_eq_of_sub_lt ((hTsub x).trans_lt ?_)
      rw [hξ]
      exact mul_lt_of_lt_one_left (norm_pos_iff.2 hx) hπ1
  have hβT : ∀ i, T (G.ψ (β i)) = ξ (G.ψ (β i)) := fun i => by rw [hTapp]; exact hfib i
  have hr : ∀ m, ‖T (G.ψ (G.u m)) - ξ (G.ψ (G.u m))‖ ≤ ‖π‖ := fun m => by
    rw [hTu]; simpa using he m
  obtain ⟨hTL, hcl, hopb⟩ := exists_basis_extension β hFB hFZ hj hξ hTiso (norm_nonneg _) hπ1 hTsub hβT π hπ0 hπ1
    hr (by
      intro hTL σ hσ hσA hbd m
      set T' : G.E →+* Q := σ.comp (T.codRestrict (adjoin ξ (valuationAtZero ξ T π)) hTL) with hT'def
      have hT'x : ∀ x, T' x = σ ⟨T x, hTL x⟩ := fun x => rfl
      have hσξ : ∀ x, σ ⟨ξ x, mem_adjoin_set ξ T π x⟩ = ξ x := hσA
      have hT'sub : ∀ x, ‖T' x - ξ x‖ ≤ ‖π‖ * ‖x‖ := fun x => by
        rw [hT'x, ← hσξ x, ← map_sub, hσ]
        exact hTsub x
      have hT'le : ∀ x, ‖T' x‖ ≤ ‖x‖ := fun x => by rw [hT'x, hσ]; exact (hTiso x).le
      obtain ⟨ha', hT'eq⟩ := eq_expansion G.taylor_le hξ G.taylor_coeff G.opb (fun m => G.taylor_unit m) T' hT'le
        (norm_nonneg _) hπ1 hT'sub
      set e' : Fin j → Q := fun m => T' (G.ψ (G.u m)) - ξ (G.ψ (G.u m)) with he'def
      have he'v : ∀ m, e' m = σ ⟨T (G.ψ (G.u m)), hTL _⟩ - ξ (G.ψ (G.u m)) := fun m => rfl
      have hfib' : ∀ i, evalAt e' (map ξ (G.taylor (G.ψ (β i)))) = ξ (G.ψ (β i)) := fun i => by
        have h1 : T' (G.ψ (β i)) = evalAt e' (map ξ (G.taylor (G.ψ (β i)))) := by
          rw [hT'eq]; rfl
        rw [← h1, hT'x]
        have : (⟨T (G.ψ (β i)), hTL _⟩ : adjoin ξ (valuationAtZero ξ T π)) = ⟨ξ (G.ψ (β i)), mem_adjoin_set ξ T π _⟩ :=
          Subtype.ext (hβT i)
        rw [this, hσξ]
      have hdiff : ∀ m, e' m - e m = σ ⟨T (G.ψ (G.u m)), hTL _⟩ - T (G.ψ (G.u m)) := fun m => by
        rw [he'v]; linear_combination hTu m
      have hnorm : ∀ m, ‖e' m‖ ≤ ‖π‖ := fun m => by
        rw [he'v, ← hσξ, ← map_sub, hσ]
        show ‖T (G.ψ (G.u m)) - ξ (G.ψ (G.u m))‖ ≤ ‖π‖
        exact hr m
      have := hsep e' hnorm hfib' (fun m => by rw [hdiff]; exact hbd m)
      have h3 : e' m - e m = 0 := sub_eq_zero.2 (congrFun this m)
      rw [hdiff] at h3
      exact sub_eq_zero.1 h3)
  set H := adjoin ξ (valuationAtZero ξ T π) with hHdef
  have hEH : ∀ x, ξ x ∈ H := fun x => mem_adjoin_set ξ T π x
  have : CharP H p := charP_of_injective_ringHom (f := ξ.codRestrict H hEH) (RingHom.injective _) p
  have : CompleteSpace H := hcl.completeSpace_coe
  have hnc : ∀ x : H, ‖(x : Q)‖ = ‖x‖ := fun x => rfl
  set uH : Fin j → H := fun m => ⟨ξ (G.ψ (G.u m)), mem_adjoin_set ξ T π _⟩ with huH
  obtain ⟨TH, hTH, -⟩ := hTay H (Fin j) uH hopb
  set eH : Fin j → H := fun m => ⟨T (G.ψ (G.u m)), hTL _⟩ - uH m with heH
  have heHv : ∀ m, (eH m : Q) = e m := fun m => by
    show T (G.ψ (G.u m)) - ξ (G.ψ (G.u m)) = e m
    rw [hTu]; ring
  set ε : Fin j → series j Q := fun m => X m + map H.subtype (TH (eH m)) with hεdef
  have hcoeffT : ∀ m I, ‖coeff I (map H.subtype (TH (eH m)))‖ ≤ ‖π‖ := fun m I => by
    rw [coeff_map]
    exact (hTH.le (eH m) I).trans (by rw [← hnc, heHv]; exact he m)
  have hεc : ∀ m, constantCoeff (ε m) = e m := fun m => by
    simp only [hεdef, map_add, constantCoeff_X, zero_add, constantCoeff_map, hTH.const]
    exact heHv m
  have hε1 : unitIntervalSet ε := fun m => ⟨fun I => by
      simp only [hεdef, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [coeff_X]; split_ifs <;> simp
      · exact (hcoeffT m I).trans hπ1.le,
    by rw [hεc]; exact ha m⟩
  have hεd : ∀ m, supNorm (ε m - X m) ≤ ‖π‖ := fun m => by
    have : ε m - X m = map H.subtype (TH (eH m)) := by simp [hεdef]
    rw [this]; exact supNorm_le (norm_nonneg _) (hcoeffT m)
  obtain ⟨ρ', h0, h1, hAdm, -⟩ := exists_admissible hε1 (a := 0) (fun m => by simp)
  set bm : G.E →+* bounded (Fin j) Q :=
    ((MvPowerSeries.map ξ).comp G.taylor).codRestrict (bounded (Fin j) Q) (fun x => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions.isBounded_map G.taylor_le hξ x) with hbm
  set B : G.E →+* series j Q := (comparisonHom hAdm h0 h1).toRingHom.comp bm with hBdef
  have hB : ∀ x, B x = comparison ε (map ξ (G.taylor x)) := fun x => rfl
  set A : G.E →+* series j Q := (MvPowerSeries.map H.subtype).comp (TH.comp (T.codRestrict H hTL)) with hAdef
  have hA : ∀ x, A x = map H.subtype (TH ⟨T x, hTL x⟩) := fun x => rfl
  set A2 : G.E →+* series j Q := (MvPowerSeries.map H.subtype).comp (TH.comp (ξ.codRestrict H hEH)) with hA2def
  have hA2 : ∀ x, A2 x = map H.subtype (TH ⟨ξ x, hEH x⟩) := fun x => rfl
  set B2 : G.E →+* series j Q := (MvPowerSeries.map ξ).comp G.taylor with hB2def
  have hAB2 : A2 = B2 := by
    refine ringHom_ext_of_pow G.opb A2 B2 (fun m => ?_) (fun x => ?_)
    · rw [hA2]
      have : (⟨ξ (G.ψ (G.u m)), hEH _⟩ : H) = uH m := rfl
      rw [this, hTH.gen]
      (simp [hB2def, G.taylor_unit, map_add, map_C, map_X]) <;> rfl
    · rw [hA2, constantCoeff_map, hTH.const]
      simp [hB2def, constantCoeff_map, G.taylor_coeff]
  have hAB : A = B := by
    refine ringHom_ext_of_pow G.opb A B (fun m => ?_) (fun x => ?_)
    · rw [hA, hB]
      have : (⟨T (G.ψ (G.u m)), hTL _⟩ : H) = uH m + eH m := by
        rw [heH]; ring
      rw [this, map_add, hTH.gen, G.taylor_unit]
      simp only [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
      rw [comp_add hAdm h0 h1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, add_assoc]
      rfl
    · rw [hA, hB, constantCoeff_map, hTH.const, constantCoeff_comp hε1 (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions.isBounded_map G.taylor_le hξ x)]
      have : (fun m => constantCoeff (ε m)) = e := funext hεc
      rw [this]; rfl
  refine ⟨ε, hε1, hεc, fun m => ?_, hεd⟩
  rw [← hB, ← hAB, hA]
  have : (⟨T (G.ψ (β m)), hTL _⟩ : H) = ⟨ξ (G.ψ (β m)), hEH _⟩ := Subtype.ext (hβT m)
  rw [this, ← hA2, hAB2]
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
