import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianMapEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionOverconvergence
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem restrictPoint_comp_inclusion (P : K →ₐ[k] F) {R R' : Subring K} (h : R' ≤ R) :
    (restrictPoint P R).comp (Subring.inclusion h) = restrictPoint P R' := RingHom.ext fun _ => rfl

theorem exists_isHenselianFunctionWithResidue_descent {e : ℕ} (f : (MvPolynomial (Fin e) v.integer →+* F) → F) (hf : IsHenselianFunction (extendedMaximalIdeal v v.integer e) f)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F) (hs₀ : IsGaussPoint (restrictPoint P₀ v.integer) s₀)
    (θ : ℝ≥0) (ϖ : K) (hϖ1 : v ϖ ≤ 1) (hθ : ‖f (evalPoint (restrictPoint P₀ v.integer) s₀)‖₊ ≤ θ) (hθϖ : θ < v ϖ)
    (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < v ν → v ν ≤ 1 → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
      ∀ (R : Subring K), R ≤ v.integer → (↑S : Set K) ⊆ R →
        ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsHenselianFunctionWithResidue (extendedMaximalIdeal v R e) f' 0 ∧
          ∀ (P : K →ₐ[k] F) (s : Fin e → F), IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) →
            f (evalPoint (restrictPoint P v.integer) s) = P ϖ * f' (evalPoint (restrictPoint P R) fun i => P ν * s i) := by
  obtain ⟨ρ, hρ, h⟩ := henselianFunctionOverconvergent_of_henselianFunction henselianFunction_properties K v F e f hf (restrictPoint P₀ v.integer) s₀ θ ⟨ϖ, hϖ1⟩
    (fun r => hP₀ r) hs₀ hθ hθϖ hr
  refine ⟨ρ, hρ, fun ν hν hν1 => ?_⟩
  obtain ⟨S, hS, hS'⟩ := h ⟨ν, hν1⟩ hν
  refine ⟨S, hS, fun R hR hSR => ?_⟩
  obtain ⟨f', hf', hf'e⟩ := hS' R hR hSR
  exact ⟨f', hf', fun P s hP hs => by
    rw [hf'e (restrictPoint P v.integer) s (fun r => hP r) hs, restrictPoint_comp_inclusion]; rfl⟩

def UnitDescendsToChart {e : ℕ} (ℓ : EntireLetter k v F e) (R : Subring K) (x ν : K) : Prop :=
  ∃ c ∈ R, ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsHenselianFunctionWithResidue (extendedMaximalIdeal v R e) f' 0 ∧
    ∀ (P : K →ₐ[k] F) (s : Fin e → F), IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
      ℓ.act P s x = P x * (P c + f' (evalPoint (restrictPoint P R) fun l => P ν * s l))

theorem exists_unitDescendsToChart {e : ℕ} (ℓ : EntireLetter k v F e) (x : K) (hx : x ≠ 0)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F) (hs₀ : IsGaussPoint (restrictPoint P₀ v.integer) s₀)
    (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < v ν → v ν ≤ 1 → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
      ∀ (R : Subring K), R ≤ v.integer → (↑S : Set K) ⊆ R → UnitDescendsToChart ℓ R x ν := by
  classical
  obtain ⟨c, hc1, g, hg, hge⟩ := ℓ.hf x hx
  have hf : IsHenselianFunctionWithResidue (extendedMaximalIdeal v v.integer e) (fun π => g π - π (C c)) 0 :=
    isHenselianFunctionWithResidue_of_sub_mem (isHenselianFunctionWithResidue_congr (isHenselianFunctionWithResidue_add hg (isHenselianFunctionWithResidue_neg (isHenselianFunctionWithResidue_apply (C c)))) (fun _ _ => by ring)) (by simp)
  have hadm := HenselSolutions.isAdmissiblePoint_evalPoint (F := F) v v.integer le_rfl (restrictPoint P₀ v.integer) (fun r => hP₀ r) s₀ hs₀.1
  have hb := (norm_sub_lt_one_and_norm_le_one hf _ hadm).1
  simp only [map_zero, sub_zero] at hb
  have hb' : ‖g (evalPoint (restrictPoint P₀ v.integer) s₀) - (evalPoint (restrictPoint P₀ v.integer) s₀) (C c)‖₊ < 1 := by exact_mod_cast hb
  obtain ⟨ρ, hρ, h⟩ := exists_isHenselianFunctionWithResidue_descent _ ⟨0, hf⟩ P₀ hP₀ s₀ hs₀ _ 1 (by simp) le_rfl (by simpa using hb') hr
  refine ⟨ρ, hρ, fun ν hν hν1 => ?_⟩
  obtain ⟨S, hS, hS'⟩ := h ν hν hν1
  refine ⟨insert (c : K) S, ?_, fun R hR hSR => ?_⟩
  · intro r hr'
    rcases Finset.mem_insert.1 hr' with rfl | hr'
    · exact c.2
    · exact hS r hr'
  obtain ⟨f', hf', hfe⟩ := hS' R hR (fun r hr' => hSR (Finset.mem_insert_of_mem hr'))
  refine ⟨c, hSR (Finset.mem_insert_self _ _), f', hf', fun P s hP hs => ?_⟩
  rw [hge P s hP hs]
  have := hfe P s hP hs
  simp only [map_one, one_mul] at this
  rw [← this]
  simp [evalPoint, restrictPoint]

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
