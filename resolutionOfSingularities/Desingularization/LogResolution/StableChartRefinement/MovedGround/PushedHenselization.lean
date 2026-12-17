import Desingularization.LogResolution.StableChartRefinement.ClosedUnitBallHenselization
import Desingularization.LogResolution.StableChartRefinement.PushedPoint
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.MovedGround.MovedGround
open IntermediateField MvPolynomial
universe u
namespace Desingularization.LogResolution.PushedBall.PushedHenselization.ThetaPushHenselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedFamilies Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem groundField_ite_letter_inverseLetter (X : ChartTower p K a FF ℓA) (bb : Bool) : (if bb then X.Θ else X.Θi).gr = groundComapSubfield κg K := by
  cases bb
  · exact X.grΘ.2.1
  · exact X.grΘ.1

theorem thetaPush_mem_henselizationOver (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y)
    (bb : Bool) (P : K →ₐ[k] Ω) (hP : ∀ f, ‖P f‖ = ‖pushedPoint Y f‖) (x : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1)
    (M : IntermediateField k Ω) (hPM : ∀ r : K, P r ∈ M) (hxM : ∀ i, x i ∈ M) (huM : Y.u ∈ M) (b : centerSubring X.C₁) :
    thetaPush X bb P Y.u x b ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver (movedGround κg P) (normValuation Ω) M := by
  have hadm := isAdmissible_evalPoint_restrictPoint Y hF P hP x hx
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ bb).le.1.1
  have hhf := (X.h₂ bb).hf b ⟨(b : K), hC12 b.2⟩ rfl
  have hle : (if bb then X.Θ else X.Θi).gr.toSubring ≤ centerSubring X.C₂ := fun c hc => hC12 ((X.h₂ bb).gr_le c hc)
  have hg : IsGround (groundPolynomial (if bb then X.Θ else X.Θi).gr (centerSubring X.C₂) X.e) :=
    (IsPresentedFunction.isGround_groundPolynomial_iff hle X.e).2 (if bb then X.Θ else X.Θi).gr_ok.1
  refine apply_mem_henselizationOver hw hhf _ hadm M (fun z => ?_) hg ?_
  · show eval₂ (restrictPoint P (centerSubring X.C₂)) _ z ∈ M
    rw [eval₂_eq']
    refine M.sum_mem fun d _ => M.mul_mem (hPM _) (M.prod_mem fun i _ => pow_mem ?_ _)
    exact M.mul_mem (hPM _) (M.div_mem (hxM i) huM)
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := IsPresentedFunction.mem_groundPolynomial_iff.1 hc
    rw [groundField_ite_letter_inverseLetter X bb] at hr
    show eval₂ (restrictPoint P (centerSubring X.C₂)) _ (C r) ∈ movedGround κg P
    rw [eval₂_C]
    exact ⟨(r : K), hr, rfl⟩

theorem movedGround_pushedPoint (Y : PushedValuation X) : movedGround κg (pushedPoint Y) = Y.pushedGround :=
  (PushedHenselization.MovedGround.movedGround_comp_inclusion le_sup_left X.mem_of_mem_ground Y.Q).symm

theorem exists_norm_sub_le_on_pushedGround_of_thetaPush (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (ϑ : K →ₐ[k] Ω)
    (hϑR : ∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b) (g : Ω ≃ₐ[k] Ω) (hgq : ∀ f : K, g (pushedPoint Y f) = ϑ f)
    (hcn : ∀ i, ‖Y.c i‖ ≤ 1) : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ Y.pushedGround, ‖g c - c‖ ≤ ρ := by
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  obtain ⟨θ, hθ, hb⟩ := (X.h₂ true).lnk _ (isAdmissible_evalPoint_restrictPoint Y hF (pushedPoint Y) (fun _ => rfl) Y.c hcn)
  refine ⟨θ, hθ, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  let r : K := ⟨(d : Ω), X.mem_of_mem_ground _ hd⟩
  have hr : Y.Q d = pushedPoint Y r := congrArg Y.Q (Subtype.ext rfl)
  have hrg : (r : K) ∈ (if true then X.Θ else X.Θi).gr := by rw [groundField_ite_letter_inverseLetter X true]; exact hd
  have hrR : r ∈ centerSubring X.C₁ := (X.h₂ true).gr_le r hrg
  have h1 := hb ⟨r, hrR⟩ ⟨r, hC12 hrR⟩ hrg rfl
  have e : (Desingularization.HenselianFunctions.evalPoint (restrictPoint (pushedPoint Y) (centerSubring X.C₂)) fun i => restrictPoint (pushedPoint Y) (centerSubring X.C₂) X.ν₂ * (Y.c i / Y.u)) (C ⟨r, hC12 hrR⟩) =
      pushedPoint Y r := by simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  rw [e] at h1
  show ‖g (Y.Q d) - Y.Q d‖ ≤ θ
  rw [hr, hgq, hϑR ⟨r, hrR⟩]
  exact h1

end
end Desingularization.LogResolution.PushedBall.PushedHenselization.ThetaPushHenselization
