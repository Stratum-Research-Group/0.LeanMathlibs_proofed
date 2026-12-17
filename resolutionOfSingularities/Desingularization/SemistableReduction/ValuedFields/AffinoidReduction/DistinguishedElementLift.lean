import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ExponentialSeriesExpansion
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : GlobalFrame p j P) (Gn : GlobalFrame p n P)
  {N H H2 Q : Type u} [NormedField N] [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (valuationVector n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ IsBounded f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q)

noncomputable def completionMap : H →+* O2 :=
  (C : H →+* MvPowerSeries (valuationVector n j) H).codRestrict O2 (fun c => (hO2 _).2 (SeriesComposition.hasBoundedCoeffs_C c))

noncomputable def baseResidueField : H →+* H2 := ζ.comp (completionMap O2 hO2)

noncomputable def baseComparisonMap : Gn.O →+* H2 := ζ.comp (expand hj G Gn f' hf' O2 hO2)

lemma coe_constantsMap (c : H) : ((completionMap O2 hO2 c : O2) : MvPowerSeries (valuationVector n j) H) = C c := rfl

lemma distinguishedElement_lift (F : Gn.O) (g : G.O) (h : (F : series n P) = chartLift hj (g : series j P)) :
    baseComparisonMap hj G Gn f' hf' O2 hO2 ζ F = baseResidueField O2 hO2 ζ (f' (G.ψ g)) := by
  simp only [baseComparisonMap, baseResidueField, RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  exact expSeries_lift hj G Gn f' F g h

lemma norm_distinguishedElement (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (valuationVector n j) H)) (F : Gn.O) :
    ‖baseComparisonMap hj G Gn f' hf' O2 hO2 ζ F‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (F : series n P) := by
  simp only [baseComparisonMap, RingHom.comp_apply]
  rw [hζ, expand_coe, supNorm_expSeries hj G Gn f' hf']

lemma norm_residueUnit (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (valuationVector n j) H)) (c : H) :
    ‖baseResidueField O2 hO2 ζ c‖ = ‖c‖ := by
  simp only [baseResidueField, RingHom.comp_apply]
  rw [hζ, coe_constantsMap, SeriesComposition.supNorm_C]

variable (f : G.E →+* N) (σ' : N →+* H) (σ : G.E →+* G.E) (hcomm : f'.comp σ = σ'.comp f)
  (wO : Fin j → G.O) (hσ : HullDynamics.IsSigmaStable G wO σ)
  (hsub : ∀ g : series j P, IsBounded g → IsBounded (subst (fun m => (wO m : series j P)) g : series j P))

include hσ hcomm hsub in
lemma distinguishedElement_lift_subst (F : Gn.O) (g : G.O)
    (h : (F : series n P) = chartLift hj (subst (fun m => (wO m : series j P)) (g : series j P) : series j P)) :
    baseComparisonMap hj G Gn f' hf' O2 hO2 ζ F = baseResidueField O2 hO2 ζ (σ' (f (G.ψ g))) := by
  rw [distinguishedElement_lift hj G Gn f' hf' O2 hO2 ζ F (substValuationSubring G wO hsub g) h, ← sigma_apply_psi G wO σ hσ hsub g,
    ← RingHom.comp_apply f' σ, hcomm, RingHom.comp_apply]

include hσ hcomm hsub in
lemma mem_subfield_of_lift (F : Gn.O) (g : G.O)
    (h : (F : series n P) = chartLift hj (subst (fun m => (wO m : series j P)) (g : series j P) : series j P)) :
    χ (baseComparisonMap hj G Gn f' hf' O2 hO2 ζ F) ∈ (χ.comp ((baseResidueField O2 hO2 ζ).comp σ')).fieldRange := by
  rw [distinguishedElement_lift_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub F g h]
  exact ⟨f (G.ψ g), rfl⟩

include hσ hcomm hsub in
lemma image_mem_subfield [IsUltrametricDist N] (hχ : ∀ x, ‖χ x‖ = ‖x‖)
    (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (valuationVector n j) H)) (hσ'i : ∀ x, ‖σ' x‖ = ‖x‖)
    (hfi : ∀ x, ‖f x‖ = ‖x‖) (himm : ∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖)
    (x : Q) (hx : x ∈ (χ.comp ((baseResidueField O2 hO2 ζ).comp σ')).fieldRange) (hx0 : x ≠ 0) :
    ∃ (a b : Gn.O) (g g' : series j P), IsBounded g ∧ IsBounded g' ∧
      (a : series n P) = chartLift hj (subst (fun m => (wO m : series j P)) g : series j P) ∧
      (b : series n P) = chartLift hj (subst (fun m => (wO m : series j P)) g' : series j P) ∧
      ‖x - χ (baseComparisonMap hj G Gn f' hf' O2 hO2 ζ a) / χ (baseComparisonMap hj G Gn f' hf' O2 hO2 ζ b)‖ < ‖x‖ := by
  obtain ⟨y, rfl⟩ := hx
  set Φ := χ.comp ((baseResidueField O2 hO2 ζ).comp σ') with hΦdef
  have hΦ : ∀ y, ‖Φ y‖ = ‖y‖ := fun y => by
    simp only [Φ, RingHom.comp_apply]; rw [hχ, norm_residueUnit O2 hO2 ζ hζ, hσ'i]
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
  obtain ⟨c, hc⟩ := himm y hy0
  have hδ : 0 < ‖y‖ - ‖y - f c‖ := by linarith
  obtain ⟨a, b, hb, hab⟩ := exists_approximation G c _ hδ
  have ha' := (G.O_eq _).1 a.2
  have hb' := (G.O_eq _).1 b.2
  let A : Gn.O := ⟨chartLift hj (subst (fun m => (wO m : series j P)) (a : series j P) : series j P),
    (Gn.O_eq _).2 (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange.hasBoundedCoeffs_shift hj (hsub _ ha'))⟩
  let B : Gn.O := ⟨chartLift hj (subst (fun m => (wO m : series j P)) (b : series j P) : series j P),
    (Gn.O_eq _).2 (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange.hasBoundedCoeffs_shift hj (hsub _ hb'))⟩
  refine ⟨A, B, a, b, ha', hb', rfl, rfl, ?_⟩
  rw [distinguishedElement_lift_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub A a rfl,
    distinguishedElement_lift_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub B b rfl]
  have e1 : χ (baseResidueField O2 hO2 ζ (σ' (f (G.ψ a)))) / χ (baseResidueField O2 hO2 ζ (σ' (f (G.ψ b)))) =
      Φ (f (G.ψ a / G.ψ b)) := by
    simp only [Φ, RingHom.comp_apply, map_div₀]
  have e2 : Φ y - Φ (f (G.ψ a / G.ψ b)) = Φ (y - f (G.ψ a / G.ψ b)) := (map_sub _ _ _).symm
  rw [e1, e2, hΦ, hΦ]
  have e3 : y - f (G.ψ a / G.ψ b) = (y - f c) + f (c - G.ψ a / G.ψ b) := by rw [map_sub]; abel
  rw [e3]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hc ?_)
  rw [hfi]; linarith [norm_nonneg (y - f c)]

lemma hasSubst_generator (hw0 : ∀ m, constantCoeff (wO m : series j P) = 0) :
    HasSubst (fun m => (wO m : series j P)) := hasSubst_of_constantCoeff_zero hw0

lemma subst_uniformizer (hw0 : ∀ m, constantCoeff (wO m : series j P) = 0) (i : Fin j) :
    subst (fun m => (wO m : series j P)) (G.u i : series j P) = (wO i : series j P) := by
  rw [G.u_eq, subst_X (hasSubst_generator G wO hw0)]

lemma lift_X (i : Fin j) : chartLift hj (X i : series j P) = X (Fin.castLE hj i) := by
  unfold chartLift; rw [subst_X (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange.hasSubst_shift hj)]

lemma coe_algebraMap_valuationRing {m : ℕ} (G' : GlobalFrame p m P) (c : P) : ((algebraMap P G'.O c : G'.O) : series m P) = C c := rfl

lemma lift_C (c : P) : chartLift hj (C c : series j P) = C c := by unfold chartLift; rw [subst_C]

lemma isBounded_of_lift {g : series j P} (h : IsBounded (chartLift hj g)) : IsBounded g := by
  obtain ⟨C', hC⟩ := h
  exact ⟨C', fun d => by rw [← Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange.coeff_shift_map hj g d]; exact hC _⟩

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
