import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorSubstitution
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerTaylor

section
variable {j : ℕ} {P : Type u} [NormedField P] (O : Subalgebra P (series j P))

def IsInValuationRing (F : indexBound j P) : Prop := ∀ I, coeff I F ∈ O

noncomputable def valuation : O →+* series j P := (O.val : O →ₐ[P] series j P).toRingHom

lemma reduce_apply (f : O) : valuation O f = (f : series j P) := rfl

open scoped Classical in
noncomputable def valuationRingLift (F : indexBound j P) : MvPowerSeries (Fin j) O :=
  fun I => if h : coeff I F ∈ O then ⟨coeff I F, h⟩ else 0

lemma coeff_liftInteger {F : indexBound j P} {I : Fin j →₀ ℕ} (h : coeff I F ∈ O) :
    coeff I (valuationRingLift O F) = ⟨coeff I F, h⟩ := by
  classical
  show (if h : coeff I F ∈ O then (⟨coeff I F, h⟩ : O) else 0) = _
  rw [dif_pos h]

lemma map_reduce_liftInteger {F : indexBound j P} (h : IsInValuationRing O F) : map (valuation O) (valuationRingLift O F) = F := by
  ext I : 1
  rw [coeff_map, coeff_liftInteger O (h I), reduce_apply]

lemma liftInteger_map_reduce (G : MvPowerSeries (Fin j) O) : valuationRingLift O (map (valuation O) G) = G := by
  ext I : 1
  have h : coeff I (map (valuation O) G) ∈ O := by rw [coeff_map]; exact (coeff I G).2
  rw [coeff_liftInteger O h]
  apply Subtype.ext
  show coeff I (map (valuation O) G) = _
  rw [coeff_map, reduce_apply]

variable {Q : Type u} [NormedField Q] (ξ : O →+* Q)

noncomputable def comparisonMatrix (F : indexBound j P) : series j Q := map ξ (valuationRingLift O F)

lemma coeff_comparisonMatrix {F : indexBound j P} {I : Fin j →₀ ℕ} (h : coeff I F ∈ O) :
    coeff I (comparisonMatrix O ξ F) = ξ ⟨coeff I F, h⟩ := by
  rw [comparisonMatrix, coeff_map, coeff_liftInteger O h]

theorem subst_xiMul {D : Fin j → indexBound j P} (hD0 : ∀ a, constantCoeff (D a) = 0) (hD : ∀ a, IsInValuationRing O (D a))
    {G : indexBound j P} (hG : IsInValuationRing O G) :
    IsInValuationRing O (subst D G) ∧ comparisonMatrix O ξ (subst D G) = subst (fun a => comparisonMatrix O ξ (D a)) (comparisonMatrix O ξ G) := by
  have hDO0 : ∀ a, constantCoeff (valuationRingLift O (D a)) = 0 := fun a => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftInteger O (hD a 0)]
    simpa using hD0 a
  have hs := hasSubst_of_constantCoeff_zero hDO0
  have e1 : map (valuation O) (subst (fun a => valuationRingLift O (D a)) (valuationRingLift O G)) = subst D G := by
    rw [map_subst hs, map_reduce_liftInteger O hG]
    congr 1
    funext a
    exact map_reduce_liftInteger O (hD a)
  have hin : IsInValuationRing O (subst D G) := fun I => by
    rw [← e1, coeff_map, reduce_apply]; exact (coeff I (subst (fun a => valuationRingLift O (D a)) (valuationRingLift O G))).2
  refine ⟨hin, ?_⟩
  have e2 : valuationRingLift O (subst D G) = subst (fun a => valuationRingLift O (D a)) (valuationRingLift O G) := by
    rw [← e1, liftInteger_map_reduce]
  rw [comparisonMatrix, e2, map_subst hs]
  rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma charP_ring : CharP (indexBound j P) p :=
  charP_of_injective_ringHom (f := (C : series j P →+* indexBound j P).comp (C : P →+* series j P))
    (fun a b h => by simpa using congrArg (fun F => constantCoeff (constantCoeff F)) h) p

variable (p) in
noncomputable def ambientNorm (a : Fin j) (π : P) : Fin j → indexBound j P :=
  fun b => if b = a then X b ^ p - C (C (π ^ (p - 1))) * X b else X b

lemma normalizedRootPoly_const (a : Fin j) (π : P) (b : Fin j) : constantCoeff (ambientNorm p a π b) = 0 := by
  unfold ambientNorm; split_ifs <;> simp [hp.out.ne_zero]

lemma rootPoly_const (a : Fin j) (π : P) (b : Fin j) : constantCoeff (HullDynamics.artinSchreier p a π b : series j P) = 0 := by
  unfold HullDynamics.artinSchreier; split_ifs <;> simp [hp.out.ne_zero]

lemma taylor_rootPoly (a : Fin j) (π : P) (b : Fin j) :
    taylorExpansion (HullDynamics.artinSchreier p a π b : series j P) = C (HullDynamics.artinSchreier p a π b : series j P) + ambientNorm p a π b := by
  have := charP_ring (j := j) (P := P) (p := p)
  unfold HullDynamics.artinSchreier ambientNorm
  split_ifs
  · rw [← taylorHom_apply, map_sub, map_pow, map_mul, taylorHom_apply, taylorHom_apply, taylor_X, taylor_C, add_pow_char,
      map_sub, map_pow, map_mul]
    simp only [map_pow]
    ring
  · rw [taylor_X]

lemma map_baseSubst_normalizedRootPoly {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (a : Fin j) (π : P) (b : Fin j) :
    map (baseSeries hB0) (ambientNorm p a π b) = ambientNorm p a π b := by
  unfold ambientNorm; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C, baseSubst_apply]

lemma derivation_rootPoly {w : Fin j → series j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P) (b : Fin j) :
    derivative (fun b => subst w (HullDynamics.artinSchreier p a π b : series j P)) b = subst (derivative w) (ambientNorm p a π b) := by
  have hD := hasSubst_of_constantCoeff_zero (derivation_const w)
  show taylorExpansion (subst w (HullDynamics.artinSchreier p a π b : series j P)) - C (subst w (HullDynamics.artinSchreier p a π b : series j P)) = _
  rw [taylor_subst hw0, taylor_rootPoly, map_add, map_C, baseSubst_apply, map_baseSubst_normalizedRootPoly, subst_add hD, subst_C]
  ring

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerTaylor
