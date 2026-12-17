import Foliation.AllRanks.Local.TerminalTower.TowerConstruction

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers Foliation.AllRanks.Local.TerminalTower

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem terminalTowerExists_of_lemmas (F : MonomialFrame K) (hSI : SplittingSemiInvariant K F) (hA : ∀ S : SplittingDatum K, LieDerivativeResBound F S)
    (hB : ∀ S : SplittingDatum K, GradedLieOperatorExistsUnique F S) : TerminalTowerExists K F := by
  intro hStd ρ gam D0 abar bbar hT
  have hCF := chartFacts_of_std K F hStd
  have hO := omegaFacts_of_std K F hStd
  obtain ⟨τ, hτ, hτ1, hra, hrb⟩ := exists_uniform_tau hT
  obtain ⟨Tn, hTn, hTnK, cn, hcn, hcnη, hcnKh⟩ :=
    exists_splitting_chart hStd hCF hO (ε := τ / 4) (by linarith)
  let Dp : Fin ρ → Derivation k Ω Ω := fun i => splitDerivationNoTie cn (abar i) (bbar i) (F.valuePow (gam i) • D0 i)
  have hDp := fun i => splitting_properties hStd hCF hO hT hTn cn hcn hτ hcnη hra hrb i
  have H : TowerHypotheses F ρ gam Dp τ :=
    { std := hStd, omegaFacts := hO,
      isStandard := fun i => isStandard_splittingDatumOf hStd hO (hDp i).1 (hDp i).2.1 (hDp i).2.2 hτ,
      exponent_mem_divisibleValueGroup := hT.exponent_mem_divisibleValueGroup,
      semiInvariant := fun i γ hγ h hh =>
        hSI hStd ρ gam D0 abar bbar hT Tn hTn hTnK cn hcn hcnKh τ hτ hcnη hra hrb i γ hγ h hh,
      lieDerivativeResBound := fun i => hA _, gradedLieOperator := fun i => hB _ }
  obtain ⟨C, cs, g, J, hS, htop⟩ := exists_cyclicData_breadth_top H Tn hTn
  have hL := towerOfData_L F C J
  have hb : ∀ p : (towerOfData C J).Index, (towerOfData C J).breadthAt F p = ((C.β p.1 : ℝ) : EReal) := by
    intro p
    show breadth ((towerOfData C J).stageField F p.1) (C.elem p.1 p.2) = _
    rw [hL p.1 p.1.isLt.le]
    exact (hS.1 p.1 p.1.isLt).2.1 p.2
  refine ⟨{ tower := towerOfData C J,
            maxThick := ⟨fun j => ?_, fun p => ?_, ?_⟩,
            exponent := fun p => g p.1 p.2,
            exponent_mem_closure := fun p => (hS.2.2.2 p.1 p.1.isLt p.2 p.2.isLt).1,
            xpow_neg_mul_mem := fun p => (hS.2.2.2 p.1 p.1.isLt p.2 p.2.isLt).2,
            τ := τ, hτ := hτ, hτ1 := hτ1, tau_le_nu_coord_x := hra, tau_le_nu_coord_t := hrb,
            splitTower := Tn, splitTower_maxThick := hTn, splitTower_mem := hTnK, splitChart := cn, splitChart_isChart := hcn, splitChart_eta_lt := hcnη,
            splitChart_center_mem_Kh := hcnKh,
            β := fun b => C.β b,
            coeff := fun i p s => cs i p.1 p.2 s,
            μ := fun b => C.μ b,
            ε := fun b => C.ε b,
            μ_pos := fun b => (hS.1 b b.isLt).2.2.2.2.1,
            ε_pos := fun b => (hS.1 b b.isLt).2.2.2.2.2,
            breadth_eq := hb,
            orthogonal_differentials := fun b => ⟨fun t => ?_, ?_⟩,
            coeff_mem_residueCoordAlgClosure := fun i p s => hS.2.1 i p.1 p.1.isLt p.2 s }, ?_⟩
  · show IsBreadthBlock K ((towerOfData C J).stageField F j) (C.blockFamily j)
    rw [hL j j.isLt.le]; exact (hS.1 j j.isLt).1
  · rw [hb p]; exact EReal.coe_ne_top _
  · show ∀ z ∈ K, breadth ((towerOfData C J).stageField F J) z = ⊤
    rw [hL J le_rfl]; exact htop
  · rw [hb ⟨b, t⟩]
    show differentialVal ((towerOfData C J).stageField F b) (boundedDifferential ((towerOfData C J).stageField F b) (C.elem b t)) = _
    rw [hL b b.isLt.le]; exact (hS.1 b b.isLt).2.2.2.1 t
  · show IsValuationOrthogonal ((towerOfData C J).stageField F b) (fun t : Fin (C.blockSize b) => boundedDifferential ((towerOfData C J).stageField F b) (C.elem b t))
    rw [hL b b.isLt.le]; exact (hS.1 b b.isLt).2.2.1
  ·
    intro i p ω hω hv
    obtain ⟨l, t⟩ := p
    have hH := (lieNextBound_withCoeff_iff.mp (hS.2.2.1 i)) l l.isLt t t.isLt ω
    have hnext : blockMatrixComb (towerOfData C J) (fun p s => cs i p.1 p.2 s) (towerOfData C J).elemAt ⟨l, t⟩ =
        ∑ s ∈ Finset.range (C.blockSize l), cs i l t s * C.elem l s :=
      Fin.sum_univ_eq_sum_range (fun s => cs i l t s * C.elem l s) (C.blockSize l)
    show (towerOfData C J).breadthAt F ⟨l, t⟩ + ((C.μ l : ℝ) : EReal) ≤
      differentialVal ((towerOfData C J).stageField F l) (restrictForm (frameFieldAlgClosure F) ((towerOfData C J).stageField F l) (lieDerivative (frameFieldAlgClosure F) (Dp i) ω) -
                     boundedDifferential ((towerOfData C J).stageField F l) (blockMatrixComb (towerOfData C J) (fun p s => cs i p.1 p.2 s) (towerOfData C J).elemAt ⟨l, t⟩))
    rw [hnext, hb ⟨l, t⟩, hL l l.isLt.le, ← EReal.coe_add]
    refine hH ?_ ?_
    · have := hω; rw [hL l l.isLt.le] at this; exact this
    · have := hv; rw [hb ⟨l, t⟩, ← EReal.coe_sub] at this; exact this

end

end Foliation.AllRanks.Local.TerminalTower
