import Desingularization.SemistableReduction.PushedTowers.AffineModelExtension
import Desingularization.SemistableReduction.StableCharts.GenericParameterGaussTuples
import Desingularization.SemistableReduction.ChartsOfValuations.HenselizationInvarianceNearRoot
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace LaterGaussExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

private def equalizerIntermediateField (g₁ g₂ : Ω ≃ₐ[k] Ω) : IntermediateField k Ω :=
  { AlgHom.equalizer (g₁ : Ω →ₐ[k] Ω) (g₂ : Ω →ₐ[k] Ω) with
    inv_mem' := fun x hx => by
      have hx' : g₁ x = g₂ x := hx
      show g₁ x⁻¹ = g₂ x⁻¹
      rw [map_inv₀, map_inv₀, hx'] }

theorem eqOn_adjoinTuple {L : IntermediateField k Ω} {m : ℕ} {x : Fin m → Ω} (g₁ g₂ : Ω ≃ₐ[k] Ω)
    (hL : ∀ f ∈ L, g₁ f = g₂ f) (hx : ∀ i, g₁ (x i) = g₂ (x i)) : ∀ f ∈ adjoinTuple L x, g₁ f = g₂ f := by
  have hle : adjoinTuple L x ≤ equalizerIntermediateField g₁ g₂ := by
    refine sup_le (fun f hf => ?_) ?_
    · show g₁ f = g₂ f
      exact hL f hf
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show g₁ (x i) = g₂ (x i)
      exact hx i
  intro f hf
  exact hle hf

theorem adjoinTuple_adjoinTuple_eq_append (L : IntermediateField k Ω) {m s : ℕ} (b : Fin m → Ω) (u : Fin s → Ω) :
    adjoinTuple (adjoinTuple L b) u = adjoinTuple L (Fin.append b u) := by
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have := mem_adjoinTuple L (Fin.append b u) (Fin.castAdd s i)
      rw [Fin.append_left] at this
      exact this
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have := mem_adjoinTuple L (Fin.append b u) (Fin.natAdd m i)
      rw [Fin.append_right] at this
      exact this
  · refine sup_le ((le_sup_left : L ≤ adjoinTuple L b).trans (le_sup_left : adjoinTuple L b ≤ adjoinTuple (adjoinTuple L b) u)) ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact (le_sup_left : adjoinTuple L b ≤ adjoinTuple (adjoinTuple L b) u) (mem_adjoinTuple L b i)
    · rw [Fin.append_right]
      exact mem_adjoinTuple (adjoinTuple L b) u i

theorem essFiniteType_adjoinTuple {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {m : ℕ} (x : Fin m → Ω) :
    Algebra.EssFiniteType k (adjoinTuple K x) := by
  classical
  rw [IntermediateField.essFiniteType_iff] at hK ⊢
  obtain ⟨t, ht⟩ := hK
  refine ⟨t ∪ Finset.univ.image x, ?_⟩
  rw [Finset.coe_union, IntermediateField.adjoin_union, ht, Finset.coe_image, Finset.coe_univ,
    Set.image_univ]

theorem isGaussTuple_append_head {L L₀ : IntermediateField k Ω} {e m : ℕ} {u : Ω} {ru : ℝ≥0} {x : Fin e → Ω}
    {rx : Fin e → ℝ≥0} {b : Fin m → Ω} {rb : Fin m → ℝ≥0}
    (h1 : IsGaussTuple (normValuation Ω) L.val (Fin.append ![u] x) (Fin.append ![ru] rx))
    (h2 : IsGaussTuple (normValuation Ω) L₀.val b rb) (hle : L ⊔ adjoin k (Set.range ![u]) ≤ L₀) :
    IsGaussTuple (normValuation Ω) L.val (Fin.append ![u] b) (Fin.append ![ru] rb) := by
  have h0 := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_comp_injective h1 (Fin.castAdd_injective 1 e)
  have e1 : (Fin.append ![u] x ∘ Fin.castAdd e) = ![u] := funext fun i => Fin.append_left _ _ _
  have e2 : (Fin.append ![ru] rx ∘ Fin.castAdd e) = ![ru] := funext fun i => Fin.append_left _ _ _
  rw [e1, e2] at h0
  exact ProductChartPushforward.isGaussTuple_append h0 (Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le hle h2)

theorem sup_adjoin_range_le_sup_adjoinTuple {M P F E : IntermediateField k Ω} {m Nc : ℕ} {b : Fin m → Ω} (hF : adjoinTuple F b = E) (x : Fin Nc → Ω) :
    M ⊔ P ⊔ F ⊔ adjoin k (Set.range b) ≤ M ⊔ P ⊔ adjoinTuple E x ⊔ adjoinTuple E x := by
  have hE : E ≤ M ⊔ P ⊔ adjoinTuple E x ⊔ adjoinTuple E x := (le_sup_left : E ≤ adjoinTuple E x).trans le_sup_right
  have hFE : F ≤ E := by
    rw [← hF]
    exact le_sup_left
  have hbE : adjoin k (Set.range b) ≤ E := by
    rw [← hF]
    exact le_sup_right
  refine sup_le (sup_le (sup_le ?_ ?_) (hFE.trans hE)) (hbE.trans hE)
  · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans (le_sup_left.trans le_sup_left)

theorem exists_isometric_isStableInHenselization_cast (hStabilityCriteria : StabilityCriteriaHold k Ω) {F L'' L₂ : IntermediateField k Ω} {Nc : ℕ} {ac : Fin Nc → Ω} {m : ℕ}
    {bZ : Fin m → Ω} (C : MonomialChart (normValuation Ω) L'') (hF : L'' = L₂) (hG : IsGaussTuple (normValuation Ω) L''.val ac 1)
    (Φ : IsometricFamily L'' ac) (hst : StableAt C ac Φ.g) (g₀ : Ω ≃ₐ[k] Ω) (hfix : ∀ i, g₀ (ac i) = ac i)
    (hagree : ∀ f ∈ F, Φ.g f = g₀ f) (hbZ : ∀ i, Φ.g (bZ i) = bZ i) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple F ac, g f = g₀ f) ∧ (∀ i, g (bZ i) = bZ i) ∧
      IsStableInHenselization (hF ▸ C) ac g := by
  refine ⟨Φ.g, Φ.iso, eqOn_adjoinTuple Φ.g g₀ hagree (fun i => (Φ.apply_param i).trans (hfix i).symm), hbZ, ?_⟩
  subst hF
  exact (hStabilityCriteria L'' C _ ac Φ.g hG Φ.iso Φ.apply_param).1.2 hst

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem gaussBaseField_le_sup (Y : PushedValuation X) (M : IntermediateField k Ω) :
    gaussBaseField Y ≤ M ⊔ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
  sup_le_sup_right le_sup_right _

theorem sup_adjoin_parameter_le_sup (Y : PushedValuation X) (M : IntermediateField k Ω) :
    (M ⊔ adjoinTuple K a) ⊔ adjoin k (Set.range ![Y.u]) ≤
      M ⊔ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
  have h2 : adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤
      M ⊔ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
    le_sup_right.trans le_sup_left
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) ((le_sup_left : adjoinTuple K a ≤ _).trans h2)) ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have := mem_adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.castAdd _ 0)
  rw [Fin.append_left] at this
  exact h2 this

end LaterGaussExtension
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
