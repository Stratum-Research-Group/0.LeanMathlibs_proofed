import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfScaledParameters
import Desingularization.LogResolution.StableChartRefinement.ThetaPushHenselization
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isAdmissiblePoint_of_thetaPush (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y)
    (hM : PushedTransportsPoints Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hC : UniformlyNearOfClose Y) {ϑ : K →ₐ[k] Ω}
    (hϑR : ∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b) : IsAdmissiblePoint Y ϑ := by
  obtain ⟨Y2, ϑ', θ, hθ, -, -, -, -, hϑ'R, hϑ'n, hϑ'i⟩ :=
    ThetaPush.exists_thetaPush_near_pushedPoint Y hF hM (thetaPushNearPoint_of_uniformlyNearOfClose hB Y hF hga hC)
  have e : ϑ = ϑ' := ThetaPush.algHom_ext_of_eq_on_centerSubring X.C₁ ϑ ϑ' (fun b => by rw [hϑR, hϑ'R])
  subst e
  exact ⟨hϑ'i, ThetaPush.isGaussTuple_of_near (ThetaPush.isGaussTuple_pushedPoint Y2 hga) hθ hϑ'n⟩

theorem exists_algHom_thetaPush_of_isAdmissiblePoint (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) {P : K →ₐ[k] Ω} (hP : IsAdmissiblePoint Y P)
    (x : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) : ∃ π : X.C₁.R →ₐ[k] Ω, ∀ b : centerSubring X.C₁,
      π ⟨((b : K) : Ω), b.2⟩ = thetaPush X true P Y.u x b := by
  obtain ⟨πP, hπP, hπP1, -⟩ := exists_isCentredPoint_secondChart_extending Y hF hga hP
  have hxs : ∀ i, ‖x i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y hx
  have htoP : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) πP = restrictPoint P (centerSubring X.C₂) := RingHom.ext fun r => hπP1 _ _ rfl
  refine ⟨(X.mΘ true (fun i => x i / Y.u) (πP.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))).comp
    (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin X.C₁)), fun b => ?_⟩
  have e := letterMove_apply_eq_secondPointMap πP hπP _ hxs ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
  rw [htoP] at e
  rw [AlgHom.comp_apply]
  exact e

theorem div_gaussVariable_add_div (Y : PushedValuation X) (c d : Fin X.e → Ω) :
    ((fun i => c i / Y.u) + fun i => d i / Y.u) = fun i => (c + d) i / Y.u := by
  funext i; simp [add_div]

set_option maxHeartbeats 1600000 in
theorem thetaPush_sub_small_of_isAdmissiblePoint [CompleteSpace Ω] (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    {ϑ : K →ₐ[k] Ω} (hϑ : IsAdmissiblePoint Y ϑ) (hϑR : ∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b)
    (d : Fin X.e → Ω) (hd : ∀ i, ‖d i‖ ≤ 1) :
    (∃ θu : ℝ, θu < 1 ∧ ∀ b : centerSubring X.C₁, ‖thetaPush X true ϑ Y.u d b - thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b‖ ≤ θu) ∧
    (∀ i (b : centerSubring X.C₁), ((b : K) : Ω) = X.C₁.coords i →
      ‖thetaPush X true ϑ Y.u d b - thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b‖₊ ≤ X.θ * ‖X.C₁.logNormalizer i‖₊) := by
  obtain ⟨πQ, hπQ, hπQ1, hπQ2⟩ := exists_isCentredPoint_secondChart_extending Y hF hga (P := pushedPoint Y) ⟨fun _ => rfl, ThetaPush.isGaussTuple_pushedPoint Y hga⟩
  obtain ⟨πϑ, hπϑ, hπϑ1, hπϑ2⟩ := exists_isCentredPoint_secondChart_extending Y hF hga hϑ
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPush.norm_familyParams Y i).le
  have hc : ∀ i, ‖Y.c i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y hcn
  have hdd : ∀ i, ‖d i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y hd
  have hcd : ∀ i, ‖(Y.c + d) i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcn i) (hd i))
  have hQ6 : πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)) ∈ X.Lev 6 := X.lev_top (centerSubalgebraAdjoin_first_le_second X) πQ hπQ
  have htoQ : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) πQ = restrictPoint (pushedPoint Y) (centerSubring X.C₂) := RingHom.ext fun r => hπQ1 _ _ rfl
  have htoϑ : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) πϑ = restrictPoint ϑ (centerSubring X.C₂) := RingHom.ext fun r => hπϑ1 _ _ rfl
  have hR : ∀ b : centerSubring X.C₁, restrictToCenterSubring X.C₁ (centerRing_le_centerSubalgebraAdjoin X.C₁)
      (X.mΘ true (fun i => Y.c i / Y.u) (πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))) b =
      πϑ (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩) := fun b => by
    rw [restrictToCenterSubring_apply]
    have e := letterMove_apply_eq_secondPointMap πQ hπQ _ hc ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
    rw [htoQ] at e
    have e' : X.mΘ true (fun i => Y.c i / Y.u) (πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))
        ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ = thetaPush X true (pushedPoint Y) Y.u Y.c b := e
    rw [e', ← hϑR b]
    exact (hπϑ1 (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩) (b : K)
      (by rw [Subalgebra.coe_inclusion])).symm
  have ha : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i →
      πQ (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) f) = πϑ (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) f) := fun i f hf => by
    rw [hπQ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf),
      hπϑ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf)]
  have hmove := ThetaPush.letterMove_eq_of_agree (h₁ := centerRing_le_centerSubalgebraAdjoin X.C₁) πQ πϑ (fun i => Y.c i / Y.u) hc
    (pointLevel_antitone X (by norm_num) hQ6) hR ha
  have hcl := X.close_add _ (pointLevel_antitone X (by norm_num) hQ6) (fun i => Y.c i / Y.u) (fun i => d i / Y.u) hc hdd
  rw [hmove, X.close_def, div_gaussVariable_add_div] at hcl
  obtain ⟨⟨θu, hθu, h1⟩, h2, -⟩ := hcl
  have hVA : ∀ b : centerSubring X.C₁, X.mΘ true (fun i => d i / Y.u) (πϑ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))
      ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ = thetaPush X true ϑ Y.u d b := fun b => by
    have e := letterMove_apply_eq_secondPointMap πϑ hπϑ _ hdd ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
    rw [htoϑ] at e
    exact e
  have hVB : ∀ b : centerSubring X.C₁, X.mΘ true (fun i => (Y.c + d) i / Y.u) (πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))
      ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ = thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b := fun b => by
    have e := letterMove_apply_eq_secondPointMap πQ hπQ _ hcd ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
    rw [htoQ] at e
    exact e
  refine ⟨⟨θu, hθu, fun b => ?_⟩, fun i b hb => ?_⟩
  · have h := h1 ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩
    rw [hVA, hVB, norm_sub_rev] at h
    exact h
  · have h := h2 i ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ hb
    rw [hVA, hVB, ← nnnorm_neg, neg_sub] at h
    exact h

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
