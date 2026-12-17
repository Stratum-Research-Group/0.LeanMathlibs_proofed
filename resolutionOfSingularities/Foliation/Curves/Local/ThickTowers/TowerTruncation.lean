import Foliation.Curves.Local.Derivations.TowerSnoc
namespace Foliation.Curves.Local.ThickTowers end Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem _root_.Foliation.Curves.Local.ThickTowers.range_comp_finCast {q q' : ℕ} (e : q = q') (y : Fin q' → Ω) :
    Set.range (fun t : Fin q => y (Fin.cast e t)) = Set.range y := by
  subst e; rfl

namespace BlockTower

def trunc (T : BlockTower Ω) (n : ℕ) (hn : n ≤ T.numBlocks) : BlockTower Ω where
  numBlocks := n
  blockLen j := T.blockLen (Fin.castLE hn j)
  generator j := T.generator (Fin.castLE hn j)

theorem trunc_L (F : MonomialFrame K) (T : BlockTower Ω) (n : ℕ) (hn : n ≤ T.numBlocks) :
    ∀ j ≤ n, (T.trunc n hn).stageField F j = T.stageField F j
  | 0, _ => rfl
  | j + 1, hj => by
    have h1 : j < (T.trunc n hn).numBlocks := by show j < n; omega
    have h2 : j < T.numBlocks := by omega
    show (if h : j < (T.trunc n hn).numBlocks then
      relAlgClosureAdjoin ((T.trunc n hn).stageField F j) (Set.range ((T.trunc n hn).generator ⟨j, h⟩))
      else (T.trunc n hn).stageField F j) = T.stageField F (j + 1)
    rw [dif_pos h1, trunc_L F T n hn j (le_of_lt (show j < n from h1))]
    show _ = (if h : j < T.numBlocks then relAlgClosureAdjoin (T.stageField F j) (Set.range (T.generator ⟨j, h⟩)) else T.stageField F j)
    rw [dif_pos h2]
    rfl

theorem trunc_isTower (F : MonomialFrame K) (T : BlockTower Ω) (n : ℕ) (hn : n ≤ T.numBlocks) (hT : T.IsBlockTower F) :
    (T.trunc n hn).IsBlockTower F := by
  intro j
  rw [trunc_L F T n hn j j.2.le]
  exact hT (Fin.castLE hn j)

theorem trunc_thick (F : MonomialFrame K) (T : BlockTower Ω) (n : ℕ) (hn : n ≤ T.numBlocks) (hT : T.IsThick F) :
    (T.trunc n hn).IsThick F := by
  rintro ⟨j, t⟩
  have := hT ⟨Fin.castLE hn j, t⟩
  simp only [breadthAt, elemAt] at this ⊢
  rw [trunc_L F T n hn j j.2.le]
  exact this

theorem thick_snoc (F : MonomialFrame K) (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω) (hT : T.IsThick F)
    (hz : ∀ t, breadth (T.stageField F T.numBlocks) (z t) ≠ ⊤) : (T.snoc z).IsThick F := by
  intro p
  rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨t, rfl⟩
  · rw [T.b_castSuccIdx z F p']; exact hT p'
  · rw [T.b_lastIdx z F t]; exact hz t

end BlockTower

end Foliation.Curves.Local.Derivations
