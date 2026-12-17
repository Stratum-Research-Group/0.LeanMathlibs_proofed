import Desingularization.SemistableReduction.StableCharts.HenselianFunctionArithmetic
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : Atlas k K v)

noncomputable def nextLetterParameter {jt : 𝒜.ι} {m e' : ℕ} (r : 𝒜.R jt) (Uν : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F)
    (w : Fin e' → Fin m → ℤ) (π : MvPolynomial (Fin m) (𝒜.R jt) →+* F) : Fin e' → F :=
  fun i => π (C r) * Uν π * π (∑ l, ((w i l : ℤ) : MvPolynomial (Fin m) (𝒜.R jt)) * X l)

theorem nextLetterParameter_evalPoint_eq {jt jc : 𝒜.ι} {m e' : ℕ} {μ ν : K} (hμ : μ ∈ 𝒜.R jt) (hμ0 : μ ≠ 0) (hνt : ν ∈ 𝒜.R jt)
    (hνc : ν ∈ 𝒜.R jc) (hνμ : ν / μ ∈ 𝒜.R jt)
    (Pt : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc →+* F))
    (Uν : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F) (w : Fin e' → Fin m → ℤ)
    (π' : 𝒜.R jt →+* F) (s : Fin m → F)
    (hU : Pt (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) ⟨ν, hνc⟩ =
      (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) (C ⟨ν, hνt⟩) * Uν (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l)) :
    nextLetterParameter 𝒜 ⟨ν / μ, hνμ⟩ Uν w (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) =
      fun i => Pt (Desingularization.HenselianFunctions.evalPoint π' fun l => π' ⟨μ, hμ⟩ * s l) ⟨ν, hνc⟩ * ∑ l, ((w i l : ℤ) : F) * s l := by
  funext i
  have hr : (⟨ν / μ, hνμ⟩ : 𝒜.R jt) * ⟨μ, hμ⟩ = ⟨ν, hνt⟩ := Subtype.ext (div_mul_cancel₀ ν hμ0)
  rw [hU]
  simp only [nextLetterParameter, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C, map_sum, map_mul, map_intCast, eval₂Hom_X']
  rw [← hr, map_mul]
  have : ∑ l, ((w i l : ℤ) : F) * (π' ⟨μ, hμ⟩ * s l) = π' ⟨μ, hμ⟩ * ∑ l, ((w i l : ℤ) : F) * s l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]
  ring

theorem nnnorm_sum_intCast_mul_le {F : Type u} [NormedField F] [IsUltrametricDist F] {m e' : ℕ} (w : Fin e' → Fin m → ℤ)
    (s : Fin m → F) (c : ℝ≥0) (hs : ∀ l, ‖s l‖₊ ≤ c) (i : Fin e') : ‖∑ l, ((w i l : ℤ) : F) * s l‖₊ ≤ c :=
  nnnorm_sum_le_of_forall_nnnorm_le _ _ c fun l _ => by
    rw [nnnorm_mul]
    calc ‖((w i l : ℤ) : F)‖₊ * ‖s l‖₊ ≤ 1 * c :=
          mul_le_mul' (IsUltrametricDist.nnnorm_intCast_le_one F _) (hs l)
      _ = c := one_mul c

theorem norm_sum_intCast_mul_le_one {F : Type u} [NormedField F] [IsUltrametricDist F] {m e' : ℕ} (w : Fin e' → Fin m → ℤ)
    (s : Fin m → F) (hs : ∀ l, ‖s l‖ ≤ 1) (i : Fin e') : ‖∑ l, ((w i l : ℤ) : F) * s l‖ ≤ 1 := by
  have := nnnorm_sum_intCast_mul_le w s 1 (fun l => by have := hs l; exact_mod_cast this) i
  exact_mod_cast this

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
