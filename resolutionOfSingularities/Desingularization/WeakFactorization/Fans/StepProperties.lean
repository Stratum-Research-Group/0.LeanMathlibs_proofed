import Desingularization.WeakFactorization.Fans.Defs
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

def CobordismOfProjective : Prop := ∀ (m : ℕ) (Δ₀ Δ' : RegularFan m), Δ'.IsRefinement Δ₀ → Δ'.IsProjectiveOver Δ₀ →
  ∃ (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ), IsToricCobordism S Δ₀ Δ' ∧ IsProjectiveToricCobordism S Δ₀ F

def HasProjectionDesingularization : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ),
  IsToricCobordism S Δ Δ' → IsProjectiveToricCobordism S Δ₀ F →
  ∃ (S' : SimplicialFan (m + 1)) (F' : (Fin (m + 1) → ℚ) → ℚ), IsToricCobordism S' Δ Δ' ∧ IsProjectiveToricCobordism S' Δ₀ F' ∧ ProjectionNonsingular S'

def GenericFunctionExists : Prop := ∀ (m : ℕ) (Δ₀ : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ),
  IsProjectiveToricCobordism S Δ₀ F → ∃ F', IsProjectiveToricCobordism S Δ₀ F' ∧ IsGenericFunction S F'

def MoveSequenceExists : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ),
  Δ.IsRefinement Δ₀ → Δ'.IsRefinement Δ₀ → Δ.IsProjectiveOver Δ₀ → Δ'.IsProjectiveOver Δ₀ →
  IsToricCobordism S Δ Δ' → IsProjectiveToricCobordism S Δ₀ F → IsGenericFunction S F → ProjectionNonsingular S →
  ∃ (l : ℕ) (G : Fin (l + 1) → RegularFan m), (G 0).cones = Δ'.cones ∧ (G (Fin.last l)).cones = Δ.cones ∧
    (∀ i, (G i).IsRefinement Δ₀ ∧ (G i).IsProjectiveOver Δ₀) ∧ ∀ i : Fin l, ElementaryMove Δ₀ (G i.castSucc) (G i.succ)

def MovesFactorIntoStars : Prop := ∀ (m : ℕ) (Δ₀ : RegularFan m) (l : ℕ) (G : Fin (l + 1) → RegularFan m),
  (∀ i, (G i).IsRefinement Δ₀ ∧ (G i).IsProjectiveOver Δ₀) → (∀ i : Fin l, ElementaryMove Δ₀ (G i.castSucc) (G i.succ)) →
  ∃ (l' : ℕ) (F : Fin (l' + 1) → RegularFan m), (F 0).cones = (G 0).cones ∧
    (F (Fin.last l')).cones = (G (Fin.last l)).cones ∧ (∀ i, (F i).IsRefinement Δ₀ ∧ (F i).IsProjectiveOver Δ₀) ∧
    ∀ i : Fin l', ∃ τ, (F i.succ).IsStarSubdivision (F i.castSucc) τ ∨ (F i.castSucc).IsStarSubdivision (F i.succ) τ

def ProjectiveOverSelf : Prop := ∀ (m : ℕ) (Δ₀ : RegularFan m), Δ₀.IsProjectiveOver Δ₀

theorem regularFan_refines_refl {m : ℕ} (Δ : RegularFan m) : Δ.IsRefinement Δ := by
  exact ⟨rfl, fun σ hσ => ⟨σ, hσ, subset_rfl⟩⟩

theorem toricWeakFactorization_of (h1 : CobordismOfProjective) (h2 : HasProjectionDesingularization) (h3 : GenericFunctionExists) (h4 : MoveSequenceExists) (h5 : MovesFactorIntoStars)
    (h6 : ProjectiveOverSelf) : ToricWeakFactorization := by
  intro m Δ₀ Δ' hRef hProj
  obtain ⟨S, F, hCob, hPF⟩ := h1 m Δ₀ Δ' hRef hProj
  obtain ⟨S', F', hCob', hPF', hNS⟩ := h2 m Δ₀ Δ₀ Δ' S F hCob hPF
  obtain ⟨F'', hPF'', hGen⟩ := h3 m Δ₀ S' F' hPF'
  obtain ⟨l, G, hG0, hGl, hGi, hMoves⟩ :=
    h4 m Δ₀ Δ₀ Δ' S' F'' (regularFan_refines_refl Δ₀) hRef (h6 m Δ₀) hProj hCob' hPF'' hGen hNS
  obtain ⟨l', E, hE0, hEl, hEi, hStars⟩ := h5 m Δ₀ l G hGi hMoves
  exact ⟨l', E, hE0.trans hG0, hEl.trans hGl, hEi, hStars⟩

def SliceIsRegularFan : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ),
  Δ.IsRefinement Δ₀ → Δ'.IsRefinement Δ₀ → IsToricCobordism S Δ Δ' → IsProjectiveToricCobordism S Δ₀ F → ProjectionNonsingular S →
  ∀ a, ¬ IsWallValue S F a → ∃ D : RegularFan m, D.cones = sliceCones S F a ∧ D.IsRefinement Δ₀ ∧ D.IsProjectiveOver Δ₀

def ExtremeSlicesAreEnds : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ),
  IsToricCobordism S Δ Δ' → IsProjectiveToricCobordism S Δ₀ F →
  ∃ A : ℚ, ∀ a, A ≤ a → sliceCones S F a = Δ.cones ∧ sliceCones S F (-a) = Δ'.cones

def SliceConstantBetweenWalls : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ),
  IsToricCobordism S Δ Δ' → IsProjectiveToricCobordism S Δ₀ F →
  ∀ a b, a ≤ b → (∀ c, a ≤ c → c ≤ b → ¬ IsWallValue S F c) → sliceCones S F a = sliceCones S F b

def WallsFinite : Prop := ∀ (m : ℕ) (Δ₀ : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ),
  IsProjectiveToricCobordism S Δ₀ F → {a | IsWallValue S F a}.Finite

def WallCrossingIsMove : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ),
  Δ.IsRefinement Δ₀ → Δ'.IsRefinement Δ₀ → IsToricCobordism S Δ Δ' → IsProjectiveToricCobordism S Δ₀ F → IsGenericFunction S F → ProjectionNonsingular S →
  ∀ a b c, a < c → c < b → IsWallValue S F c → (∀ d, a ≤ d → d ≤ b → d ≠ c → ¬ IsWallValue S F d) →
  ∀ A B : RegularFan m, A.cones = sliceCones S F a → B.cones = sliceCones S F b → ElementaryMove Δ₀ A B

def StarSubdivisionPreservesProjective : Prop := ∀ (m : ℕ) (Δ₀ A C : RegularFan m) (τ : Finset (Fin m → ℤ)),
  A.IsRefinement Δ₀ → A.IsProjectiveOver Δ₀ → C.IsStarSubdivision A τ → C.IsRefinement Δ₀ ∧ C.IsProjectiveOver Δ₀

end Desingularization.WeakFactorization.Fans
