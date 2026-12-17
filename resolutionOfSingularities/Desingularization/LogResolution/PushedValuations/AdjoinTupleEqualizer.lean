import Desingularization.LogResolution.PushedValuations.AffineModelExtension
import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LogResolution.StableChartRefinement.GaussTupleAppend
import Desingularization.LogResolution.ValuationCharts.HenselizationInvariance
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace GaussGroundField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

private def equalizer (g₁ g₂ : Ω ≃ₐ[k] Ω) : IntermediateField k Ω :=
  { AlgHom.equalizer (g₁ : Ω →ₐ[k] Ω) (g₂ : Ω →ₐ[k] Ω) with
    inv_mem' := fun x hx => by
      have hx' : g₁ x = g₂ x := hx
      show g₁ x⁻¹ = g₂ x⁻¹
      rw [map_inv₀, map_inv₀, hx'] }

theorem eqOn_adjoinTuple {L : IntermediateField k Ω} {m : ℕ} {x : Fin m → Ω} (g₁ g₂ : Ω ≃ₐ[k] Ω)
    (hL : ∀ f ∈ L, g₁ f = g₂ f) (hx : ∀ i, g₁ (x i) = g₂ (x i)) : ∀ f ∈ adjoinTuple L x, g₁ f = g₂ f := by
  have hle : adjoinTuple L x ≤ equalizer g₁ g₂ := by
    refine sup_le (fun f hf => ?_) ?_
    · show g₁ f = g₂ f
      exact hL f hf
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      show g₁ (x i) = g₂ (x i)
      exact hx i
  intro f hf
  exact hle hf

theorem adjoinTuple_adjoinTuple_eq_append (L : IntermediateField k Ω) {m s : ℕ} (b : Fin m → Ω) (u : Fin s → Ω) :
    adjoinTuple (adjoinTuple L b) u = adjoinTuple L (Fin.append b u) := by
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      have := mem_adjoinTuple L (Fin.append b u) (Fin.castAdd s i)
      rw [Fin.append_left] at this
      exact this
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      have := mem_adjoinTuple L (Fin.append b u) (Fin.natAdd m i)
      rw [Fin.append_right] at this
      exact this
  · refine sup_le ((le_sup_left : L ≤ adjoinTuple L b).trans (le_sup_left : adjoinTuple L b ≤ adjoinTuple (adjoinTuple L b) u)) ?_
    rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact (le_sup_left : adjoinTuple L b ≤ adjoinTuple (adjoinTuple L b) u) (mem_adjoinTuple L b i)
    · rw [Fin.append_right]
      exact mem_adjoinTuple (adjoinTuple L b) u i

theorem isSmallFiniteTypeOverGround_adjoinTuple (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) {K : IntermediateField k Ω} (hK : IsSmallFiniteTypeOverGround κg K)
    {m : ℕ} (x : Fin m → Ω) : IsSmallFiniteTypeOverGround κg (adjoinTuple K x) :=
  IsSmallFiniteTypeOverGround.adjoinTuple hw hK x

theorem isGaussTuple_append_head_of_le {L L₀ : IntermediateField k Ω} {e m : ℕ} {u : Ω} {ru : ℝ≥0} {x : Fin e → Ω}
    {rx : Fin e → ℝ≥0} {b : Fin m → Ω} {rb : Fin m → ℝ≥0}
    (h1 : IsGaussTuple (normValuation Ω) L.val (Fin.append ![u] x) (Fin.append ![ru] rx))
    (h2 : IsGaussTuple (normValuation Ω) L₀.val b rb) (hle : L ⊔ adjoin k (Set.range ![u]) ≤ L₀) :
    IsGaussTuple (normValuation Ω) L.val (Fin.append ![u] b) (Fin.append ![ru] rb) := by
  have h0 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective h1 (Fin.castAdd_injective 1 e)
  have e1 : (Fin.append ![u] x ∘ Fin.castAdd e) = ![u] := funext fun i => Fin.append_left _ _ _
  have e2 : (Fin.append ![ru] rx ∘ Fin.castAdd e) = ![ru] := funext fun i => Fin.append_left _ _ _
  rw [e1, e2] at h0
  exact PushedFamilies.isGaussTuple_append h0 (Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono hle h2)

theorem sup_adjoin_range_le_sup_adjoinTuple {M P F E : IntermediateField k Ω} {m Nc : ℕ} {b : Fin m → Ω} (hF : adjoinTuple F b = E) (x : Fin Nc → Ω) :
    M ⊔ P ⊔ F ⊔ adjoin k (Set.range b) ≤ M ⊔ P ⊔ adjoinTuple E x ⊔ adjoinTuple E x := by
  have hE : E ≤ M ⊔ P ⊔ adjoinTuple E x ⊔ adjoinTuple E x := (le_sup_left : E ≤ adjoinTuple E x).trans le_sup_right
  have hFE : F ≤ E := by rw [← hF]; exact le_sup_left
  have hbE : adjoin k (Set.range b) ≤ E := by rw [← hF]; exact le_sup_right
  refine sup_le (sup_le (sup_le ?_ ?_) (hFE.trans hE)) (hbE.trans hE)
  · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans (le_sup_left.trans le_sup_left)

theorem exists_isometric_mapsCenterToHenselization_cast (hStabilityCriteria : StabilityProperties k Ω) {F L'' L₂ : IntermediateField k Ω} {Nc : ℕ} {ac : Fin Nc → Ω} {m : ℕ}
    {bZ : Fin m → Ω} (C : ValuationChart (normValuation Ω) L'') (hCG : C.IsCenterOfFiniteType κg) (hF : L'' = L₂) (hG : IsGaussTuple (normValuation Ω) L''.val ac 1)
    (Φ : AutomorphismFamily κg L'' ac) (hst : IsStableAt κg C ac Φ.g) (g₀ : Ω ≃ₐ[k] Ω) (hfix : ∀ i, g₀ (ac i) = ac i)
    (hagree : ∀ f ∈ F, Φ.g f = g₀ f) (hbZ : ∀ i, Φ.g (bZ i) = bZ i) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple F ac, g f = g₀ f) ∧ (∀ i, g (bZ i) = bZ i) ∧
      MapsCenterToHenselization κg (hF ▸ C) ac g := by
  refine ⟨Φ.g, Φ.iso, eqOn_adjoinTuple Φ.g g₀ hagree (fun i => (Φ.apply_param_eq i).trans (hfix i).symm), hbZ, ?_⟩
  subst hF
  exact (hStabilityCriteria κg L'' C hCG _ ac Φ.g hG Φ.iso Φ.apply_param_eq Φ.linked).1.2 hst

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem gaussGroundField_le_sup (Y : PushedValuationWithFamilies X) (M : IntermediateField k Ω) :
    gaussGroundField Y ≤ M ⊔ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
  sup_le_sup_right le_sup_right _

theorem sup_adjoin_gaussVariable_le_sup (Y : PushedValuationWithFamilies X) (M : IntermediateField k Ω) :
    (M ⊔ adjoinTuple K a) ⊔ adjoin k (Set.range ![Y.u]) ≤
      M ⊔ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
  have h2 : adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤
      M ⊔ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
    le_sup_right.trans le_sup_left
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) ((le_sup_left : adjoinTuple K a ≤ _).trans h2)) ?_
  rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have := mem_adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.castAdd _ 0)
  rw [Fin.append_left] at this
  exact h2 this

end GaussGroundField
end Desingularization.LogResolution.PushedBall.PushedRefinement
