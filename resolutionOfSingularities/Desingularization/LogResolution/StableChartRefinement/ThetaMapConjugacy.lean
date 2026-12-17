import Desingularization.LogResolution.StableChartRefinement.SecondChartRingHom
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem pointLevel_subset_of_le (X : ChartTower p K a FF ℓA) {m l : ℕ} (h : l ≤ m) : X.Lev m ⊆ X.Lev l := by
  induction m, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (X.lev_anti n).trans ih

theorem gaussVariable_mem_adjoinTuple_embedding_fieldRange (Y : PushedValuationWithFamilies X) : Y.u ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := by
  have hu : Y.u ∈ adjoinTuple K ![Y.u] :=
    (le_sup_right : _ ≤ adjoinTuple K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  exact (le_sup_left : Y.Q.fieldRange ≤ _) ⟨⟨Y.u, hu⟩, Y.Q_u _ rfl⟩

theorem tuple_mem_adjoinTuple_embedding_fieldRange (Y : PushedValuationWithFamilies X) (i : Fin N) : a i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
  (le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
    (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd _ i, by simp⟩)

theorem theta_toAlgEquiv_apply_tuple (Y : PushedValuationWithFamilies X) (i : Fin N) : Y.Θp.g (a i) = a i := by
  have := Y.Θp.apply_param_eq (Fin.castAdd _ i)
  simpa using this

theorem isConjugateOverChartPoint_thetaMap [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hgi : ∀ y, ‖g y‖ = ‖y‖)
    (hgΘ : ∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) (hgb : ∀ i, g (Z.b i) = Z.b i)
    (Q : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i)
    (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) Q) (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ)
    (ι : Ω ≃ₐ[k] Ω) (hι : ∀ z, ‖ι z‖ = ‖z‖) (hιF : ∀ z ∈ Z.Qb.fieldRange, ι z = j z)
    (hιa : ∀ i, ι (a i) = a i) (hιc : ∀ i, ι (Y.c i) = c i * Q.2 0) : IsConjugateOverChartPoint Z (thetaMap Z true c Q) := by
  have hQ0 : j Y.u = Q.2 0 := by
    have := ho.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl
    rw [← this]; show j Y.u = j (allGaussVars Z 0); rw [variables_zero]
  have hu0 : j Y.u ≠ 0 := by
    intro h; have := congrArg j.symm h; simp only [AlgEquiv.symm_apply_apply, map_zero] at this
    have hn := nnnorm_gaussVariable Y; rw [this, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hgu : g Y.u = Y.u := by rw [hgΘ _ (gaussVariable_mem_adjoinTuple_embedding_fieldRange Y)]; exact Y.pushedFamilies_apply_gaussVariable_eq.2
  have hga : ∀ i, g (a i) = a i := fun i => by rw [hgΘ _ (tuple_mem_adjoinTuple_embedding_fieldRange Y i)]; exact theta_toAlgEquiv_apply_tuple Y i
  have hgv : ∀ i, g (allGaussVars Z i) = allGaussVars Z i := by
    intro i; rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact hgu
    · exact hgb l
  have hvF : ∀ i, allGaussVars Z i ∈ Z.Qb.fieldRange := by
    intro i; rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact MonomialElements.gaussVariable_mem_extendedPoint_fieldRange Z
    · exact MonomialElements.gaussVars_mem_extendedPoint_fieldRange Z l
  refine ⟨g.trans ι, fun z => by simp [hι, hgi], fun i => by simp [hga, hιa], ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
    let b : centerSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true c Q.1 f₀ = ι (g f₁)
    rw [e₀, letterMove_eq_secondPointMap_secondChartRingHom hB Z hGaussTupleAdjoin hGQ Q j hj ho c hc b]
    let f' : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
      hgΘ _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
    have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
      rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
    rw [hQb, hgQ, hΘ]
    have hιr := secondPointMap_comp_isometry X true ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) hι _ (isAdmissible_evalPoint_secondChartRingHom Z _ (norm_secondChartRingHom_secondScale_mul_div_le_one Y)) b
    rw [AlgHom.coe_toRingHom] at hιr
    rw [show ι (X.T₂ true (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) b) =
      (ι : Ω →ₐ[k] Ω) (X.T₂ true (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) b) from rfl,
      ← hιr, comp_evalPoint]
    have hρ : ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (secondChartRingHom Y) = ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (secondChartRingHom Y) :=
      RingHom.ext fun r => hιF _ (secondChartRingHom_mem_fieldRange Z r)
    have hιu : ι Y.u = j Y.u := hιF _ (MonomialElements.gaussVariable_mem_extendedPoint_fieldRange Z)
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
      pointLevel_subset_of_le X (by omega) (underPointMemLevelSix hB Z hGaussTupleAdjoin hGQ _ Q.1 (isCentredPoint_comp_of_isometry hB Y Z.R₁ j hj) ho.1)
    show X.mΘ true c Q.1 f₀ = ι (g f₁)
    rw [(X.moves_apply_eq_of_mem_pointLevel_one Q.1 hL i f₀ hf₀).1 true c hc, ho.1.2 i f₀ f₁ hf₀ hf₁]
    show j (f₁ : Ω) = ι (g (f₁ : Ω))
    rw [hf₁, hga, hιa, hja]
  · intro i f hf
    show ι (g f) = Q.2 i
    rw [hf, hgv, hιF _ (hvF i), ← ho.2 i ⟨allGaussVars Z i, variables_mem_centerSubalgebraAdjoin Z i⟩ rfl]
    rfl

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
