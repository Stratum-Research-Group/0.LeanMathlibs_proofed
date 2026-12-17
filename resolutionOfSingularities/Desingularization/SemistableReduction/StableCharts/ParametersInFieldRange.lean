import Desingularization.SemistableReduction.StableCharts.SecondChartRingHom
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem pointLevel_subset_of_le (X : ChartTowerData p K a FF ℓA) {m l : ℕ} (h : l ≤ m) : X.Lev m ⊆ X.Lev l := by
  induction m, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (X.lev_anti n).trans ih

theorem parameter_mem_adjoinTuple_fieldRange (Y : PushedValuation X) : Y.u ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := by
  have hu : Y.u ∈ adjoinTuple K ![Y.u] :=
    (le_sup_right : _ ≤ adjoinTuple K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  exact (le_sup_left : Y.Q.fieldRange ≤ _) ⟨⟨Y.u, hu⟩, Y.Q_u _ rfl⟩

theorem param_mem_adjoinTuple_fieldRange (Y : PushedValuation X) (i : Fin N) : a i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
  (le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
    (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd _ i, by simp⟩)

theorem thetaPlus_apply_param (Y : PushedValuation X) (i : Fin N) : Y.Θp.g (a i) = a i := by
  have := Y.Θp.apply_param (Fin.castAdd _ i); simpa using this

theorem isConjugateOfIdentity_actParameter [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hgi : ∀ y, ‖g y‖ = ‖y‖)
    (hgΘ : ∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) (hgb : ∀ i, g (Z.b i) = Z.b i)
    (Q : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i)
    (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) Q) (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ)
    (ι : Ω ≃ₐ[k] Ω) (hι : ∀ z, ‖ι z‖ = ‖z‖) (hιF : ∀ z ∈ Z.Qb.fieldRange, ι z = j z)
    (hιa : ∀ i, ι (a i) = a i) (hιc : ∀ i, ι (Y.c i) = c i * Q.2 0) : IsConjugateOfLaterIdentity Z (actParameter Z true c Q) := by
  have hQ0 : j Y.u = Q.2 0 := by
    have := ho.2 0 ⟨parameterAndGaussVariables Z 0, variables_mem_productChartRing Z 0⟩ rfl
    rw [← this]; show j Y.u = j (parameterAndGaussVariables Z 0); rw [variables_zero]
  have hu0 : j Y.u ≠ 0 := by
    intro h; have := congrArg j.symm h; simp only [AlgEquiv.symm_apply_apply, map_zero] at this
    have hn := nnnorm_parameter Y; rw [this, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hgu : g Y.u = Y.u := by rw [hgΘ _ (parameter_mem_adjoinTuple_fieldRange Y)]; exact Y.families_apply_generator_eq.2
  have hga : ∀ i, g (a i) = a i := fun i => by rw [hgΘ _ (param_mem_adjoinTuple_fieldRange Y i)]; exact thetaPlus_apply_param Y i
  have hgv : ∀ i, g (parameterAndGaussVariables Z i) = parameterAndGaussVariables Z i := by
    intro i; rcases variables_eq_parameter_or_gaussVariables Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact hgu
    · exact hgb l
  have hvF : ∀ i, parameterAndGaussVariables Z i ∈ Z.Qb.fieldRange := by
    intro i; rcases variables_eq_parameter_or_gaussVariables Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact MonomialElements.parameter_mem_fieldRange Z
    · exact MonomialElements.gaussVariables_mem_fieldRange Z l
  refine ⟨g.trans ι, fun z => by simp [hι, hgi], fun i => by simp [hga, hιa], ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_localRing X.C₁ hf
    let b : chartSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), firstChart_le_productChartRing X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true c Q.1 f₀ = ι (g f₁)
    rw [e₀, letterMove_eq_secondExtensionMap_secondChartRingHom hB Z hGaussTupleAdjoin hGQ Q j hj ho c hc b]
    let f' : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
      hgΘ _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
    have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
      rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
    rw [hQb, hgQ, hΘ]
    have hιr := secondExtensionMap_comp_isometry X true ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) hι _ (isAdmissible_evalPoint_secondChartRingHom Z _ (norm_secondChartRingHom_secondNormalizer_mul_le_one Y)) b
    rw [AlgHom.coe_toRingHom] at hιr
    rw [show ι (X.T₂ true (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) b) =
      (ι : Ω →ₐ[k] Ω) (X.T₂ true (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) b) from rfl,
      ← hιr, comp_evalPoint]
    have hρ : ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (secondChartRingHom Y) = ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (secondChartRingHom Y) :=
      RingHom.ext fun r => hιF _ (secondChartRingHom_mem_fieldRange Z r)
    have hιu : ι Y.u = j Y.u := hιF _ (MonomialElements.parameter_mem_fieldRange Z)
    have ht : (((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) =
        fun i => (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (secondChartRingHom Y)) X.ν₂ * c i := by
      funext i
      have e1 : ι (secondChartRingHom Y X.ν₂) = j (secondChartRingHom Y X.ν₂) := hιF _ (secondChartRingHom_mem_fieldRange Z _)
      simp only [Function.comp_apply, RingHom.coe_comp, AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom,
        map_mul, map_div₀, e1, hιc, hιu, ← hQ0]
      field_simp
    rw [hρ, ht]
  · intro i f₀ f₁ hf₀ hf₁
    have hL : Q.1 ∈ X.Lev 1 :=
      pointLevel_subset_of_le X (by omega) (underPointInLevelSix_of_isGaussTuple hB Z hGaussTupleAdjoin hGQ _ Q.1 (isCentredPoint_isometry_comp hB Y Z.R₁ j hj) ho.1)
    show X.mΘ true c Q.1 f₀ = ι (g f₁)
    rw [(X.moves_apply_coordinate_eq Q.1 hL i f₀ hf₀).1 true c hc, ho.1.2 i f₀ f₁ hf₀ hf₁]
    show j (f₁ : Ω) = ι (g (f₁ : Ω))
    rw [hf₁, hga, hιa, hja]
  · intro i f hf
    show ι (g f) = Q.2 i
    rw [hf, hgv, hιF _ (hvF i), ← ho.2 i ⟨parameterAndGaussVariables Z i, variables_mem_productChartRing Z i⟩ rfl]
    rfl

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
