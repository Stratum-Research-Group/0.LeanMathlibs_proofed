import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.WeakFactorization.Fans.StarFactorization.Chains
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Fans.StarFactorization

open Relation Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem ext_of_cones_eq {A B : RegularFan m} (h : A.cones = B.cones) : A = B := by
  cases A
  cases B
  cases h
  rfl

def IsProjectiveRefinement (Δ₀ A : RegularFan m) : Prop := A.IsRefinement Δ₀ ∧ A.IsProjectiveOver Δ₀

def StarStep (Δ₀ A B : RegularFan m) : Prop :=
  IsProjectiveRefinement Δ₀ A ∧ IsProjectiveRefinement Δ₀ B ∧ ∃ τ, B.IsStarSubdivision A τ ∨ A.IsStarSubdivision B τ

def MoveStep (Δ₀ A B : RegularFan m) : Prop := IsProjectiveRefinement Δ₀ A ∧ IsProjectiveRefinement Δ₀ B ∧ ElementaryMove Δ₀ A B

theorem reflTransGen_starStep_of_moveStep (Δ₀ A B : RegularFan m) (h : MoveStep Δ₀ A B) :
    ReflTransGen (StarStep Δ₀) A B := by
  obtain ⟨hA, hB, hmove⟩ := h
  rcases hmove with hcones | hstar | ⟨C, hCref, hCproj, ⟨τ, hCA⟩, ⟨τ', hCB⟩⟩
  · rw [ext_of_cones_eq hcones]
  · exact ReflTransGen.single ⟨hA, hB, hstar⟩
  · have hC : IsProjectiveRefinement Δ₀ C := ⟨hCref, hCproj⟩
    exact ReflTransGen.head ⟨hA, hC, τ, Or.inl hCA⟩ (ReflTransGen.single ⟨hC, hB, τ', Or.inr hCB⟩)

theorem reflTransGen_starStep_of_reflTransGen_moveStep (Δ₀ : RegularFan m) {A B : RegularFan m}
    (h : ReflTransGen (MoveStep Δ₀) A B) :
    ReflTransGen (StarStep Δ₀) A B := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (reflTransGen_starStep_of_moveStep Δ₀ _ _ hstep)

theorem exists_starSequence_of_moveSequence : MovesFactorIntoStars := by
  intro m Δ₀ l G hG hmoves
  have hchain : ReflTransGen (MoveStep Δ₀) (G 0) (G (Fin.last l)) :=
    reflTransGen_of_chain (MoveStep Δ₀) l G fun i => ⟨hG i.castSucc, hG i.succ, hmoves i⟩
  have hstars := reflTransGen_starStep_of_reflTransGen_moveStep Δ₀ hchain
  obtain ⟨l', F, hF0, hFl, hFP, hFstep⟩ :=
    exists_chain_of_reflTransGen (StarStep Δ₀) (IsProjectiveRefinement Δ₀)
      (fun _ _ hxy _ => hxy.2.1) hstars (hG 0)
  refine ⟨l', F, by rw [hF0], by rw [hFl], hFP, fun i => (hFstep i).2.2⟩

end Desingularization.WeakFactorization.Fans.StarFactorization
