import Desingularization.LogResolution.StableChartRefinement.TowerExistence
import Desingularization.LogResolution.StableChartRefinement.LetterWordRelations
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

theorem evalWord_append {X F : Type*} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X) (w : LetterWord n e M)
    (a : Fin n × (Fin e → Fin M → ℤ)) (z : Fin M → F) (Q : X) :
    evalWord act (w ++ [a]) z Q = act a.1 (fun i => ∑ m, ((a.2 i m : ℤ) : F) * z m) (evalWord act w z Q) := by
  simp [evalWord, List.foldl_append]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {e n : ℕ}

theorem le_of_forall_le_succ {j : ℕ → 𝒜.ι} {N : ℕ} (hle : ∀ l < N, 𝒜.le (j l) (j (l+1))) :
    ∀ a b, a ≤ b → b ≤ N → 𝒜.le (j a) (j b) := by
  intro a b hab hbN
  induction b, hab using Nat.le_induction with
  | base => exact 𝒜.le_refl _
  | succ b _ ih => exact 𝒜.le_trans _ _ _ (ih (by omega)) (hle b (by omega))

theorem chosenBelow_mem_chartRing {ℓ : Fin n → ParametrizedPointMap k v F e} {j : ℕ → 𝒜.ι} {D : ℕ} (hle : ∀ l < D, 𝒜.le (j l) (j (l+1)))
    {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
    (hlev : ∀ l < D, IsTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψe l)) :
    ∀ l ≤ D, ∀ x ∈ chosenBelow ν l, x ∈ 𝒜.R (j l) := by
  intro l hl x hx
  obtain ⟨l', hl', o, rfl⟩ := mem_chosenBelow_iff.1 hx
  have hm : ν l' o ∈ 𝒜.R (j (l' + 1)) := by
    obtain ⟨-, -, -, ⟨h1, -⟩, -, hlet, -⟩ := hlev l' (by omega)
    cases o with
    | none => exact h1
    | some a => exact (hlet a).2.2.1.1
  exact 𝒜.le_R _ _ (le_of_forall_le_succ 𝒜 hle _ _ (by omega) hl) hm

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
