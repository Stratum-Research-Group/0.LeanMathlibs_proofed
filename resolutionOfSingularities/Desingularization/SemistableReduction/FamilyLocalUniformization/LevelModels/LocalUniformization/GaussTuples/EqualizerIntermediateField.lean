import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.AffineModelExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppendShiftVar
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselRootMonomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace GaussBaseField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

private def equalizerIntermediateField (g₁ g₂ : Ω ≃ₐ[k] Ω) : IntermediateField k Ω :=
  { AlgHom.equalizer (g₁ : Ω →ₐ[k] Ω) (g₂ : Ω →ₐ[k] Ω) with
    inv_mem' := fun x hx => by
      have hx' : g₁ x = g₂ x := hx
      show g₁ x⁻¹ = g₂ x⁻¹
      rw [map_inv₀, map_inv₀, hx'] }

theorem apply_eq_on_adjoinParams {L : IntermediateField k Ω} {m : ℕ} {x : Fin m → Ω} (g₁ g₂ : Ω ≃ₐ[k] Ω)
    (hL : ∀ f ∈ L, g₁ f = g₂ f) (hx : ∀ i, g₁ (x i) = g₂ (x i)) : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L x, g₁ f = g₂ f := by
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L x ≤ equalizerIntermediateField g₁ g₂ := by
    refine sup_le (fun f hf => ?_) ?_
    · show g₁ f = g₂ f
      exact hL f hf
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show g₁ (x i) = g₂ (x i)
      exact hx i
  intro f hf
  exact hle hf

theorem adjoinParams_adjoinParams (L : IntermediateField k Ω) {m s : ℕ} (b : Fin m → Ω) (u : Fin s → Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b) u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L (Fin.append b u) := by
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.apply_mem_adjoinParams L (Fin.append b u) (Fin.castAdd s i)
      rw [Fin.append_left] at h
      exact h
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.apply_mem_adjoinParams L (Fin.append b u) (Fin.natAdd m i)
      rw [Fin.append_right] at h
      exact h
  · refine sup_le ((le_sup_left : L ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b).trans (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b) u)) ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b) u) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.apply_mem_adjoinParams L b i)
    · rw [Fin.append_right]
      exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.apply_mem_adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b) u i

theorem essFiniteType_adjoinParams {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {m : ℕ} (x : Fin m → Ω) :
    Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K x) := by
  classical
  rw [IntermediateField.essFiniteType_iff] at hK ⊢
  obtain ⟨t, ht⟩ := hK
  refine ⟨t ∪ Finset.univ.image x, ?_⟩
  rw [Finset.coe_union, IntermediateField.adjoin_union, ht, Finset.coe_image, Finset.coe_univ,
    Set.image_univ]

theorem isGaussTuple_append_head {L L₀ : IntermediateField k Ω} {e m : ℕ} {u : Ω} {ru : ℝ≥0} {x : Fin e → Ω}
    {rx : Fin e → ℝ≥0} {b : Fin m → Ω} {rb : Fin m → ℝ≥0}
    (h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (Fin.append ![u] x) (Fin.append ![ru] rx))
    (h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L₀.val b rb) (hle : L ⊔ adjoin k (Set.range ![u]) ≤ L₀) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (Fin.append ![u] b) (Fin.append ![ru] rb) := by
  have h0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective h1 (Fin.castAdd_injective 1 e)
  have e1 : (Fin.append ![u] x ∘ Fin.castAdd e) = ![u] := funext fun i => Fin.append_left _ _ _
  have e2 : (Fin.append ![ru] rx ∘ Fin.castAdd e) = ![ru] := funext fun i => Fin.append_left _ _ _
  rw [e1, e2] at h0
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_append h0 (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le hle h2)

theorem sup_adjoin_range_le_sup_adjoinParams {M P F E : IntermediateField k Ω} {m Nc : ℕ} {b : Fin m → Ω} (hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b = E)
    (x : Fin Nc → Ω) :
    M ⊔ P ⊔ F ⊔ adjoin k (Set.range b) ≤ M ⊔ P ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams E x ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams E x := by
  have hE : E ≤ M ⊔ P ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams E x ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams E x := (le_sup_left : E ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams E x).trans le_sup_right
  have hFE : F ≤ E := by rw [← hF]; exact le_sup_left
  have hbE : adjoin k (Set.range b) ≤ E := by rw [← hF]; exact le_sup_right
  refine sup_le (sup_le (sup_le ?_ ?_) (hFE.trans hE)) (hbE.trans hE)
  · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans (le_sup_left.trans le_sup_left)

theorem exists_isometric_isStable_cast_of_isStableUnder (hStabilityProperties : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilityProperties k Ω) {F L'' L₂ : IntermediateField k Ω} {Nc : ℕ} {ac : Fin Nc → Ω}
    {m : ℕ} {bZ : Fin m → Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L'') (hF : L'' = L₂) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L''.val ac 1)
    (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L'' ac) (hst : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C ac Φ.g) (g₀ : Ω ≃ₐ[k] Ω) (hfix : ∀ i, g₀ (ac i) = ac i)
    (hagree : ∀ f ∈ F, Φ.g f = g₀ f) (hbZ : ∀ i, Φ.g (bZ i) = bZ i) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F ac, g f = g₀ f) ∧ (∀ i, g (bZ i) = bZ i) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable (hF ▸ C) ac g := by
  refine ⟨Φ.g, Φ.iso, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.apply_eq_on_adjoinParams Φ.g g₀ hagree (fun i => (Φ.map_param i).trans (hfix i).symm), hbZ, ?_⟩
  subst hF
  exact (hStabilityProperties L'' C _ ac Φ.g hG Φ.iso Φ.map_param).1.2 hst

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem gaussBaseField_le_sup (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (M : IntermediateField k Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.gaussBaseField Y ≤ M ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
  sup_le_sup_right le_sup_right _

theorem sup_adjoin_var_le_sup (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (M : IntermediateField k Ω) :
    (M ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ⊔ adjoin k (Set.range ![Y.u]) ≤
      M ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
  have h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤
      M ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
    le_sup_right.trans le_sup_left
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) ((le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ≤ _).trans h2)) ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.apply_mem_adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.castAdd _ 0)
  rw [Fin.append_left] at h
  exact h2 h

end GaussBaseField
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
