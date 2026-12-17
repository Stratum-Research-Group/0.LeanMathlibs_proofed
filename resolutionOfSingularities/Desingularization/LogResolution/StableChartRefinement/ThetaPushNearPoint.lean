import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussCloseTransition
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem intermediateField_val_comp_inclusion {L : IntermediateField k Ω} (h : K ≤ L) : (L.val).comp (IntermediateField.inclusion h) = K.val :=
  AlgHom.ext fun _ => rfl

theorem intermediateField_val_inclusion_apply {L : IntermediateField k Ω} (h : K ≤ L) (f : K) : L.val (IntermediateField.inclusion h f) = f :=
  rfl

theorem scaledParams_div_add_div (Y : PushedValuation X) (c₀ : Fin X.e → Ω) :
    ((fun i => Y.s' i / Y.u) + fun i => c₀ i / Y.u) = fun i => (Y.s' + c₀) i / Y.u := by
  funext i; simp [add_div]

set_option maxHeartbeats 1600000 in
theorem thetaPush_sub_small_at_basePoint (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X)
    (hF : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (c₀ : Fin X.e → Ω) (hc₀ : ∀ i, ‖c₀ i‖ ≤ 1)
    (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω)
    (hQ'eq : ∀ (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
      Q' f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left)) (centerSubring X.C₄))
        fun i => (adjoinTuple K ![Y.u]).val (IntermediateField.inclusion le_sup_left (X.ν₄ : K)) * ((Y.s' + c₀) i / Y.u)) b) :
    (∃ θu : ℝ, θu < 1 ∧ ∀ (b : centerSubring X.C₁) (g : adjoinTuple K ![Y.u]), (g : Ω) = ((b : K) : Ω) →
      ‖thetaPush X true (pushedPoint Y) Y.u c₀ b - Q' g‖ ≤ θu) ∧
    (∀ i (b : centerSubring X.C₁) (g : adjoinTuple K ![Y.u]), ((b : K) : Ω) = X.C₁.coords i → (g : Ω) = ((b : K) : Ω) →
      ‖thetaPush X true (pushedPoint Y) Y.u c₀ b - Q' g‖₊ ≤ X.θ * ‖X.C₁.logNormalizer i‖₊) := by
  simp only [intermediateField_val_comp_inclusion, intermediateField_val_inclusion_apply] at hQ'eq
  obtain ⟨πQ, hπQ, hπQ1, hπQ2⟩ := exists_isCentredPoint_secondChart_extending Y hF hga (P := pushedPoint Y) ⟨fun _ => rfl, isGaussTuple_pushedPoint Y hga⟩
  have hs : ∀ i, ‖Y.s' i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y (fun i => (norm_scaledParams Y i).le)
  have hc : ∀ i, ‖c₀ i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y hc₀
  have hsc : ∀ i, ‖((Y.s' + c₀) i / Y.u)‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y (fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_scaledParams Y i).le (hc₀ i)))
  have hA := letterMove_basePoint_eq_comp hB Y hga πQ hπQ1 hπQ2
  have hcl := X.close_add (basePoint X) (pointLevel_antitone X (by norm_num) (basePoint_mem_pointLevel_six hga)) _ _ hs hc
  rw [hA, X.close_def, scaledParams_div_add_div] at hcl
  obtain ⟨⟨θu, hθu, hc1⟩, hc2, -⟩ := hcl
  have htoQ : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) πQ = restrictPoint (pushedPoint Y) (centerSubring X.C₂) := RingHom.ext fun r => hπQ1 _ _ rfl
  have hV1 : ∀ (b : centerSubring X.C₁), X.mΘ true (fun i => c₀ i / Y.u) (πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))
      ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ = thetaPush X true (pushedPoint Y) Y.u c₀ b := by
    intro b
    have e := letterMove_apply_eq_secondPointMap πQ hπQ _ hc ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
    rw [htoQ] at e
    exact e
  have hV2 : ∀ (b : centerSubring X.C₁) (g : adjoinTuple K ![Y.u]), (g : Ω) = ((b : K) : Ω) →
      X.mΘ true (fun i => (Y.s' + c₀) i / Y.u) (basePoint X) ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ = Q' g := by
    intro b g hg
    rw [letterMove_basePoint_apply hga _ hsc _ b rfl, secondPointMap_eq_fourthPointMap hB _ hsc b (Subring.inclusion (centerSubring_first_le_third X) b) rfl,
      hQ'eq (Subring.inclusion (centerSubring_first_le_third X) b) g hg]
  refine ⟨⟨θu, hθu, fun b g hg => ?_⟩, fun i b g hb hg => ?_⟩
  · have := hc1 ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩
    rw [hV1, hV2 b g hg, norm_sub_rev] at this
    exact this
  · have := hc2 i ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ hb
    rw [hV1, hV2 b g hg, ← nnnorm_neg, neg_sub] at this
    exact this

theorem exists_algHom_thetaPush [CompleteSpace Ω] (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (c₀ : Fin X.e → Ω)
    (hc₀ : ∀ i, ‖c₀ i‖ ≤ 1) : ∃ π : X.C₁.R →ₐ[k] Ω, ∀ b : centerSubring X.C₁,
      π ⟨((b : K) : Ω), b.2⟩ = thetaPush X true (pushedPoint Y) Y.u c₀ b := by
  obtain ⟨πQ, hπQ, hπQ1, hπQ2⟩ := exists_isCentredPoint_secondChart_extending Y hF hga (P := pushedPoint Y) ⟨fun _ => rfl, isGaussTuple_pushedPoint Y hga⟩
  have hc : ∀ i, ‖c₀ i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y hc₀
  have htoQ : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) πQ = restrictPoint (pushedPoint Y) (centerSubring X.C₂) := RingHom.ext fun r => hπQ1 _ _ rfl
  refine ⟨(X.mΘ true (fun i => c₀ i / Y.u) (πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))).comp
    (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin X.C₁)), fun b => ?_⟩
  have e := letterMove_apply_eq_secondPointMap πQ hπQ _ hc ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
  rw [htoQ] at e
  rw [AlgHom.comp_apply]
  exact e

theorem thetaPushNearPoint_of_uniformlyNearOfClose (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X)
    (hF : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hC : UniformlyNearOfClose Y) : ThetaPushNearPoint Y := by
  intro Q' hQ'n hQ'eq
  have hc₀ : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPush.norm_familyParams Y i).le
  obtain ⟨⟨θu, hθu, h1⟩, h2⟩ := thetaPush_sub_small_at_basePoint hB Y hF hga Y.c hc₀ Q' hQ'eq
  obtain ⟨π, hπ⟩ := exists_algHom_thetaPush Y hF hga Y.c hc₀
  have hb : ∀ f : X.C₁.R, π f = thetaPush X true (pushedPoint Y) Y.u Y.c ⟨⟨(f : Ω), X.C₁.mem_of_mem_centerRing f.2⟩, f.2⟩ := fun f => by
    rw [← hπ ⟨⟨(f : Ω), X.C₁.mem_of_mem_centerRing f.2⟩, f.2⟩]
  obtain ⟨θ, hθ, hθb⟩ := hC Q' hQ'n π ⟨θu, hθu, fun f g hg => by rw [hb]; exact h1 _ g hg⟩
    (fun i f g hf hg => by rw [hb]; exact h2 i _ g hf hg)
  refine ⟨θ, hθ, fun b => ?_⟩
  have := hθb ⟨((b : K) : Ω), b.2⟩ (IntermediateField.inclusion le_sup_left (b : K)) rfl
  rw [hπ] at this
  exact this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
