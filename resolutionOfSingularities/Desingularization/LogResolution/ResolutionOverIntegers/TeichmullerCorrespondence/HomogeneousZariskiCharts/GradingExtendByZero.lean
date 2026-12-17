import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LogCoordinateMatching
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {jj r : ℕ}

def TailVanishes (m : Fin (jj + r) → ℤ) : Prop := ∀ l' : Fin (jj + r), ¬ (l' : ℕ) < jj → m l' = 0

def truncateDegree (m : Fin (jj + r) → ℤ) : Fin jj → ℤ := fun k => m (Fin.castAdd r k)

theorem truncateDegree_extendWeight (l : Fin jj → ℤ) : truncateDegree (extendWeight jj r l) = l := by
  funext k; simp [truncateDegree, extendWeight, k.2]

theorem tailVanishes_extendWeight (l : Fin jj → ℤ) : TailVanishes (extendWeight jj r l) := by
  intro l' h; simp [extendWeight, h]

theorem extendWeight_truncateDegree {m : Fin (jj + r) → ℤ} (h : TailVanishes m) : extendWeight jj r (truncateDegree m) = m := by
  funext l'
  by_cases hl : (l' : ℕ) < jj
  · simp only [extendWeight, hl, dif_pos, truncateDegree]; rfl
  · simp only [extendWeight, hl, dif_neg, not_false_eq_true]; exact (h l' hl).symm

theorem extendWeight_injective : Function.Injective (extendWeight jj r) := fun a b h => by
  rw [← truncateDegree_extendWeight (r := r) a, h, truncateDegree_extendWeight]

theorem extendWeight_zero : extendWeight jj r 0 = 0 := by funext l'; simp [extendWeight]

theorem extendWeight_add (a b : Fin jj → ℤ) : extendWeight jj r (a + b) = extendWeight jj r a + extendWeight jj r b := by
  funext l'; by_cases h : (l' : ℕ) < jj <;> simp [extendWeight, h]

theorem extendWeight_neg (a : Fin jj → ℤ) : extendWeight jj r (-a) = -extendWeight jj r a := by
  funext l'; by_cases h : (l' : ℕ) < jj <;> simp [extendWeight, h]

def zeroExtendAddHom (jj r : ℕ) : (Fin jj → ℤ) →+ (Fin (jj + r) → ℤ) :=
  { toFun := extendWeight jj r, map_zero' := extendWeight_zero, map_add' := extendWeight_add }

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {jj : ℕ} (r : ℕ)

open Classical in
noncomputable def extendedPiece (G : TorusGrading Λ K jj) (m : Fin (jj + r) → ℤ) : Submodule Λ K :=
  if TailVanishes m then G.pc (truncateDegree m) else ⊥

variable {r}

theorem extendedPiece_extendWeight (G : TorusGrading Λ K jj) (l : Fin jj → ℤ) : extendedPiece r G (extendWeight jj r l) = G.pc l := by
  simp [extendedPiece, tailVanishes_extendWeight, truncateDegree_extendWeight]

theorem mem_extendedPiece {G : TorusGrading Λ K jj} {m : Fin (jj + r) → ℤ} {x : K} (hx : x ∈ extendedPiece r G m) :
    (∃ l, m = extendWeight jj r l ∧ x ∈ G.pc l) ∨ x = 0 := by
  unfold extendedPiece at hx
  split_ifs at hx with h
  · exact Or.inl ⟨truncateDegree m, (extendWeight_truncateDegree h).symm, hx⟩
  · exact Or.inr ((Submodule.mem_bot Λ).1 hx)

theorem iSup_extendedPiece_inf (G : TorusGrading Λ K jj) (A : Submodule Λ K) :
    (⨆ m, extendedPiece r G m ⊓ A) = ⨆ l, G.pc l ⊓ A := by
  apply le_antisymm
  · refine iSup_le fun m => ?_
    unfold extendedPiece
    split_ifs
    · exact le_iSup_of_le (truncateDegree m) le_rfl
    · simp
  · exact iSup_le fun l => le_iSup_of_le (extendWeight jj r l) (by rw [extendedPiece_extendWeight])

noncomputable def torusGradingExtendByZero (G : TorusGrading Λ K jj) : TorusGrading Λ K (jj + r) where
  pc := extendedPiece r G
  one := by rw [← extendWeight_zero (jj := jj) (r := r), extendedPiece_extendWeight]; exact G.one
  mul := by
    intro m m' x y hx hy
    rcases mem_extendedPiece hx with ⟨l, rfl, hx'⟩ | rfl
    · rcases mem_extendedPiece hy with ⟨l', rfl, hy'⟩ | rfl
      · rw [← extendWeight_add, extendedPiece_extendWeight]; exact G.mul _ _ _ _ hx' hy'
      · rw [mul_zero]; exact zero_mem _
    · rw [zero_mul]; exact zero_mem _
  inv := by
    intro m x hx
    rcases mem_extendedPiece hx with ⟨l, rfl, hx'⟩ | rfl
    · rw [← extendWeight_neg, extendedPiece_extendWeight]; exact G.inv _ _ hx'
    · rw [inv_zero]; exact zero_mem _
  indep := by
    intro m
    by_cases hm : TailVanishes m
    · obtain ⟨l, rfl⟩ : ∃ l, m = extendWeight jj r l := ⟨truncateDegree m, (extendWeight_truncateDegree hm).symm⟩
      rw [extendedPiece_extendWeight]
      refine (G.indep l).mono_right (iSup₂_le fun m' hm' => ?_)
      unfold extendedPiece
      split_ifs with h'
      · refine le_iSup₂_of_le (truncateDegree m') (fun he => hm' ?_) le_rfl
        rw [← extendWeight_truncateDegree h', he]
      · exact bot_le
    · have : extendedPiece r G m = ⊥ := by simp [extendedPiece, hm]
      rw [this]; exact disjoint_bot_left
  frac := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
    have hle : (⨆ l, G.pc l) ≤ ⨆ m, extendedPiece r G m :=
      iSup_le fun l => le_iSup_of_le (extendWeight jj r l) (by rw [extendedPiece_extendWeight])
    exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩

theorem torusGradingExtendByZero_piece_extendWeight (G : TorusGrading Λ K jj) (l : Fin jj → ℤ) : (torusGradingExtendByZero (r := r) G).pc (extendWeight jj r l) = G.pc l :=
  extendedPiece_extendWeight G l

theorem torusGradingExtendByZero_isHomogeneous_iff (G : TorusGrading Λ K jj) (A : Subalgebra Λ K) : (torusGradingExtendByZero (r := r) G).IsHomogeneous A ↔ G.IsHomogeneous A := by
  unfold TorusGrading.IsHomogeneous
  show _ ≤ ⨆ m, extendedPiece r G m ⊓ _ ↔ _
  rw [iSup_extendedPiece_inf]

noncomputable def boundaryVarietyExtendByZero (F : EquivariantBoundaryVariety Λ K jj) : EquivariantBoundaryVariety Λ K (jj + r) where
  X := F.X
  G := torusGradingExtendByZero F.G
  π := F.π
  var := F.var
  inv := fun R hR => by
    obtain ⟨A, hA, hi, h1, h2⟩ := F.inv R hR
    exact ⟨A, hA, (torusGradingExtendByZero_isHomogeneous_iff F.G A).2 hi, h1, h2⟩
  idl := F.idl
  πinv := fun A hA hi hs => by
    obtain ⟨S, hS, hh, he⟩ := F.πinv A hA ((torusGradingExtendByZero_isHomogeneous_iff F.G A).1 hi) hs
    exact ⟨S, hS, fun f hf => by
      obtain ⟨l, hl⟩ := hh f hf
      exact ⟨extendWeight jj r l, by rw [torusGradingExtendByZero_piece_extendWeight]; exact hl⟩, he⟩
  reg := F.reg
  p := F.p
  p_prime := F.p_prime
  p_nonunit := F.p_nonunit
  pπ := F.pπ
  πdeg0 := fun R hR => by
    obtain ⟨A, hA, hi, h1, h2, S, hS, h0, he⟩ := F.πdeg0 R hR
    exact ⟨A, hA, (torusGradingExtendByZero_isHomogeneous_iff F.G A).2 hi, h1, h2, S, hS, fun f hf => by
      show f ∈ extendedPiece r F.G 0
      rw [← extendWeight_zero (jj := jj) (r := r), extendedPiece_extendWeight]; exact h0 f hf, he⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
