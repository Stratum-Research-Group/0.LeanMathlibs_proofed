import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelFormGood
import Desingularization.SemistableReduction.LevelModels.RationalCones.DualConeMonoid
import Desingularization.SemistableReduction.LevelModels.RationalCones.NormalizedBlowupLogCoordinates
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.MonomialWeightIdeal
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def levelLogCoord (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R))
    (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (ys : Fin C.c → L.formField) (hys : ∀ i, L.incl (ys i) = C.y i)
    (Ws : Fin C.d → L.formField) (hWs : ∀ i, L.incl (Ws i) = C.W i) (τ : Fin C.m → Fin C.r → ℤ)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i) : Desingularization.LogRegularModels.LogCoordinates (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) where
  r := C.r + 1
  c := C.c
  d := C.d
  e := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he
  Q := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ
  y := ys
  W := Ws
  fg := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoidFG _ _ τ
  sat := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_of_nsmul_mem τ
  gen := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closure_levelMonoid_eq_top τ
  maxl := Set.Subset.antisymm
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.maximalIdealLevelGenerated_of_levelSpanDescends Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSpanDescends p kk g K L R C he ys hys (fun i => ⟨Ws i, hWs i⟩) τ hτ hF hV hP)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_subset_nonUnits L R ⟨_, C.maxl.symm⟩ _ (by
      rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_levelCoordinates_zpow_mem_nonUnits L R hV C he τ hτ a ha ha0
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.freeParameters_lift_mem_nonUnits L R C ys hys i))
  res := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isResidueTranscendenceBasis_comapSubalgebra L R hV ⟨_, C.maxl.symm⟩ C.W Ws hWs C.res
  sep := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_aeval_mem_nonUnits_isUnitIn_pderiv L R hV ⟨_, C.maxl.symm⟩ C.W Ws hWs (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_isResidueTranscendenceBasis R C.W C.res) C.sep
  dim := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdegLevelEqSucc p kk g K L hF, C.dim]; push_cast; ring
  bdry := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_radical_uniformizerIdeal_eq_radical_monomial L R C.e he τ

theorem levelForm_natCast_mul {r m : ℕ} (τ : Fin m → Fin r → ℤ) (c : ℕ) (s : Fin m) (a : Fin (r + 1) → ℤ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm (fun s i => (c : ℤ) * τ s i) s a = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a) := by
  have h1 : ∀ i : Fin r, Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a (Fin.castSucc i) = (c : ℤ) * a (Fin.castSucc i) := fun i => by
    simp [Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent, Fin.castSucc_ne_last]
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm, h1]
  congr 1
  · simp [Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent]
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem mem_levelMonoid_natCast_mul_iff {r m : ℕ} (τ : Fin m → Fin r → ℤ) (c : ℕ) (a : Fin (r + 1) → ℤ) :
    a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s i => (c : ℤ) * τ s i) ↔ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_iff, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_natCast_mul]

theorem embedding_levelCoordinates_prod_zpow_pow (L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : ℕ) (hϖ : L.ϖ ^ c = L₂.ϖ) {r : ℕ} (e : Fin r → Kˣ)
    (he₂ : ∀ i, (e i : K) ∈ Set.range L₂.incl) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (a : Fin (r + 1) → ℤ) :
    (L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ a i : L.formFieldˣ) : L.formField)) ^ c =
      L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ e he₂ i ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a) i : L₂.formFieldˣ) : L₂.formField) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow]
  have h1 : ∀ i : Fin r, Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a (Fin.castSucc i) = (c : ℤ) * a (Fin.castSucc i) := fun i => by
    simp [Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent, Fin.castSucc_ne_last]
  have h2 : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a (Fin.last r) = a (Fin.last r) := by simp [Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent]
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

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
