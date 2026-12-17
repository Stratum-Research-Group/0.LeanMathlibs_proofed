import Desingularization.SemistableReduction.StableCharts.TowerLevels
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem nnnorm_sum_le_of_forall_nnnorm_le {ι : Type*} (S : Finset ι) (f : ι → F) (c : ℝ≥0) (h : ∀ i ∈ S, ‖f i‖₊ ≤ c) :
    ‖∑ i ∈ S, f i‖₊ ≤ c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha IH =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (IH fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : Atlas k K v)

structure LetterChainState (j0 jt : 𝒜.ι) (m : ℕ) (μ : K) (hμ : μ ∈ 𝒜.R jt) (rm : ℝ≥0) (Y : Finset K) (jc : 𝒜.ι)
    (Pt : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc →+* F))
    (Pk : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F))
    (U : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F)
    (Mk : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)) : Prop where
  h0c : 𝒜.R j0 ≤ 𝒜.R jc
  h0t : 𝒜.R j0 ≤ 𝒜.R jt
  hmap : IsHenselianMap (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (HenselianExtensionMap.idealValuationLtOne v (𝒜.R jc) (𝒜.R_le jc)) C (RingHom.id _) Pt
  pts : ∀ π ∈ 𝒜.centredPoints F jt, ∀ σ : Fin m → F, (∀ l, ‖σ l‖ ≤ 1) → Pt (Desingularization.HenselianFunctions.evalPoint π σ) ∈ 𝒜.centredPoints F jc
  iso : ∀ P s, IsPointOverValuation v P → (∀ l, ‖s l‖ ≤ 1) → IsPointOverValuation v (Pk P s) ∧
    Pt (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) = restrictPoint (Pk P s) (𝒜.R jc)
  unit : ∀ x ∈ Y, ∃ (hxt : x ∈ 𝒜.R jt) (hxc : x ∈ 𝒜.R jc), Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (U x) ∧
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) π → Pt π ⟨x, hxc⟩ = π (C ⟨x, hxt⟩) * U x π
  real : ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ s : Fin m → F, (∀ l, ‖s l‖₊ ≤ ρ) →
    Mk s (π.comp (Subring.inclusion h0t)) =
      (Pt (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l)).comp (Subring.inclusion h0c)

theorem letterChainState_nil (j0 jt : 𝒜.ι) (h0t : 𝒜.R j0 ≤ 𝒜.R jt) (m : ℕ) (μ : K) (hμ : μ ∈ 𝒜.R jt) (rm : ℝ≥0)
    (Y : Finset K) (hY : ∀ x ∈ Y, x ∈ 𝒜.R jt) :
    LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y jt (fun π => π.comp C) (fun P _ => P) (fun _ _ => 1) (fun _ Q => Q) where
  h0c := h0t
  h0t := h0t
  hmap := isHenselianMap_comp_C v (𝒜.R jt) (𝒜.R_le jt) m
  pts := fun π hπ σ _ => by
    have : (Desingularization.HenselianFunctions.evalPoint π σ).comp C = π := RingHom.ext fun r => by simp [Desingularization.HenselianFunctions.evalPoint]
    rw [this]; exact hπ
  iso := fun P s hP _ => ⟨hP, RingHom.ext fun r => by simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]⟩
  unit := fun x hx => ⟨hY x hx, hY x hx, ⟨1, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (1 : MvPolynomial (Fin m) (𝒜.R jt))) (fun π _ => by simp)⟩, fun π _ => by simp⟩
  real := fun _ _ π _ s _ => RingHom.ext fun r => by simp [Desingularization.HenselianFunctions.evalPoint]

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
