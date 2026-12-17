import Foliation.AllRanks.Local.TerminalTower.Statements

universe u

namespace Foliation.AllRanks.Local.TerminalTower

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem terminalTower_normalForm_of_steps (K : IntermediateField k Ω) (F : MonomialFrame K) (hT : TerminalTowerExists K F) (hC : ExistsRulesForNormalForm K F)
    (hU : ExistsChartMeetingRules K F) : Statement.ExistsThickTowerForRescaledDerivations K F := by
  intro hStd ρ gam D0 abar bbar hD
  obtain ⟨A, hA⟩ := hT hStd ρ gam D0 abar bbar hD
  obtain ⟨hmu, heps, -, -, -, -, -⟩ := minMu_minEps_bounds (fun b : Fin A.tower.numBlocks => A.μ b) (fun b => A.ε b) A.τ
    (A.τ / 2) A.hτ rfl A.μ_pos A.ε_pos
  have hη : 0 < A.etaBound := min_eps_mu_div_ten_pos _ _ heps hmu
  refine ⟨A.tower, A.exponent, A.τ, A.etaBound, A.maxThick, fun p => ⟨A.exponent_mem_closure p, A.xpow_neg_mul_mem p⟩, A.hτ, A.hτ1, hη, ?_⟩
  intro R0 hR0 hR0η Dsh hDsh Q hQ
  have hCi := fun i : Fin ρ => hC hStd ρ gam D0 abar bbar hD A hA R0 hR0 hR0η i (Dsh i) (hDsh i)
  choose Qi hQi hQiC using hCi
  classical
  let QQ : Fin (ρ + 1) → RequirementRules A.tower := fun j => if h : j.val < ρ then Qi ⟨j.val, h⟩ else Q
  have hQQ : ∀ j, (QQ j).IsAdmissible F := by
    intro j
    by_cases h : j.val < ρ
    · simp only [QQ, dif_pos h]; exact hQi _
    · simp only [QQ, dif_neg h]; exact hQ
  have hbeq : ∀ (b : Fin A.tower.numBlocks) (t t' : Fin (A.tower.blockLen b)), A.tower.breadthAt F ⟨b, t⟩ = A.tower.breadthAt F ⟨b, t'⟩ :=
    fun b t t' => by rw [A.breadth_eq, A.breadth_eq]
  obtain ⟨R, hR, hadm, hm, hlat, hkap, hu⟩ := hU hStd A.tower A.maxThick hbeq R0 hR0 (ρ + 1) QQ hQQ
  have hmQ : Q.Meets R := by
    have := hm (Fin.last ρ)
    simpa [QQ] using this
  have hmi : ∀ i : Fin ρ, (Qi i).Meets R := fun i => by
    have := hm ⟨i.val, by omega⟩
    simpa [QQ, i.isLt] using this
  have hci := fun i : Fin ρ => (hQiC i R hR hadm (hmi i)).2.2.2
  refine ⟨R, hR, hmQ, hlat, hkap, hu, fun i => (hci i).1, fun i => ⟨(hci i).2.1, (hci i).2.2.1, (hci i).2.2.2.1,
    (hci i).2.2.2.2⟩⟩

end Foliation.AllRanks.Local.TerminalTower
