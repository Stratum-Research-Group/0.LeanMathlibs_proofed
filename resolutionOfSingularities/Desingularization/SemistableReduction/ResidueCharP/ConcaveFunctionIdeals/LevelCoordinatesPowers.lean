import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelLogCoordinates
import Desingularization.SemistableReduction.LevelModels.RationalCones.DualConeMonoid
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem numVertices_ne_zero_of_isVertical (R : Subalgebra g.vE.integer K) {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (hV : IsVertical g R) : C.m ≠ 0 := by
  intro h
  obtain ⟨_, hk⟩ := C.hor h
  apply hV.2
  refine ⟨hV.1, fun h0 => g.π_ne ((algebraMap g.Eb K).injective (by rw [h0, map_zero])), ?_⟩
  rw [← map_inv₀]
  exact hk _

theorem inclusion_prod_coordsOfMemRange_zpow_eq_monomialTerm (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl)
    (a : Fin (r + 1) → ℤ) :
    L.incl ((∏ i, levelCoordsOfMemRange L e he i ^ a i : L.FormFieldˣ) : L.FormField) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (L.ϖ ^ a (Fin.last r), fun i => a (Fin.castSucc i)) := by
  rw [Units.coe_prod, map_prod, Fin.prod_univ_castSucc]
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, inclusion_levelCoordsOfMemRange_castSucc, levelCoordsOfMemRange_last, FunctionFieldForm.inclusion_uniformizerForm_eq_algebraMap]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
  rw [Units.coe_prod]
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
  ring

theorem prod_coordsOfMemRange_zpow_mem_nonunitsIn_of_ne_zero (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ : Fin C.m → Fin C.r → ℤ)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin (C.r + 1) → ℤ) (ha : a ∈ levelMonoid τ) (ha0 : a ≠ 0) :
    ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := by
  apply mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem
  rw [inclusion_prod_coordsOfMemRange_zpow_eq_monomialTerm, C.maxl]
  refine Submodule.subset_span (Or.inl ⟨_, (uniformizer_pow_mem_polytopeMonoid_iff_mem_levelMonoid L.toDiscreteSubfieldOver C.t τ hτ a).mpr ha, zpow_ne_zero _ L.ne, ?_, rfl⟩)
  intro hin
  apply ha0
  refine levelMonoid_eq_zero_of_neg_mem L.toDiscreteSubfieldOver C.t τ hτ C.sharp ⟨0, Nat.pos_of_ne_zero (numVertices_ne_zero_of_isVertical R C hV)⟩ a ha ?_
  rw [← uniformizer_pow_mem_polytopeMonoid_iff_mem_levelMonoid L.toDiscreteSubfieldOver C.t τ hτ]
  have e : ((L.ϖ ^ a (Fin.last C.r))⁻¹, -(fun i => a (Fin.castSucc i))) =
      (L.ϖ ^ (-a) (Fin.last C.r), fun i : Fin C.r => (-a) (Fin.castSucc i)) := by
    simp only [Pi.neg_apply, zpow_neg]; rfl
  rw [← e]
  exact hin

theorem levelForm_natCast_mul {r m : ℕ} (τ : Fin m → Fin r → ℤ) (c : ℕ) (s : Fin m) (a : Fin (r + 1) → ℤ) :
    levelForm (fun s i => (c : ℤ) * τ s i) s a = levelForm τ s (powExponent c a) := by
  have h1 : ∀ i : Fin r, powExponent c a (Fin.castSucc i) = (c : ℤ) * a (Fin.castSucc i) := fun i => by
    simp [powExponent, Fin.castSucc_ne_last]
  simp only [levelForm, h1]
  congr 1
  · simp [powExponent]
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem mem_levelMonoid_natCast_mul_iff {r m : ℕ} (τ : Fin m → Fin r → ℤ) (c : ℕ) (a : Fin (r + 1) → ℤ) :
    a ∈ levelMonoid (fun s i => (c : ℤ) * τ s i) ↔ powExponent c a ∈ levelMonoid τ := by
  simp only [mem_levelMonoid_iff, levelForm_natCast_mul]

theorem inclusion_prod_coordsOfMemRange_zpow_pow (L₂ L : FunctionFieldForm g K) (c : ℕ) (hϖ : L.ϖ ^ c = L₂.ϖ) {r : ℕ} (e : Fin r → Kˣ)
    (he₂ : ∀ i, (e i : K) ∈ Set.range L₂.incl) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (a : Fin (r + 1) → ℤ) :
    (L.incl ((∏ i, levelCoordsOfMemRange L e he i ^ a i : L.FormFieldˣ) : L.FormField)) ^ c =
      L₂.incl ((∏ i, levelCoordsOfMemRange L₂ e he₂ i ^ (powExponent c a) i : L₂.FormFieldˣ) : L₂.FormField) := by
  rw [inclusion_prod_coordsOfMemRange_zpow_eq_monomialTerm, inclusion_prod_coordsOfMemRange_zpow_eq_monomialTerm]
  have h1 : ∀ i : Fin r, powExponent c a (Fin.castSucc i) = (c : ℤ) * a (Fin.castSucc i) := fun i => by
    simp [powExponent, Fin.castSucc_ne_last]
  have h2 : powExponent c a (Fin.last r) = a (Fin.last r) := by simp [powExponent]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
  simp only [h1, h2]
  rw [mul_pow, ← map_pow, ← hϖ, ← zpow_natCast (L.ϖ ^ a (Fin.last r)) c, ← zpow_mul, ← zpow_natCast L.ϖ c, ← zpow_mul,
    mul_comm (a (Fin.last r)) (c : ℤ)]
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
  congr 2
  funext i
  rw [← zpow_natCast, ← zpow_mul, mul_comm]
end

end Desingularization.SemistableReduction.LevelIdeals
