import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GroupLawIsometricEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussTupleEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem groupLawPassesToRepresentingAutomorphism_of_existsIsometricEvaluation (hEv : ExistsIsometricEvaluation vk) : GroupLawPassesToRepresentingAutomorphism vk := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e Φ hEmb hBig hP hL hfin hG _ _ _ hF hRep
  classical
  have hR : η.R = ⊤ := hP.1
  have hfix : ∀ f d, η.v (coeff d (p.τ f)) ≤ η.v f := fun f d => by
    have := (hF.isInvariantUnderUnitPolydisc f (by rw [hR]; trivial)).2 d
    rwa [IsometricAutomorphisms.radiusPow_one, mul_one] at this
  have hid : ∀ f, constantCoeff (p.τ f) = f := p.id0
  have hτE : ∀ f, p.τ f ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) := hRep.1
  have hT : η.v p.T ≤ 1 := hF.T_le
  have hmem : ∀ y, P y ∈ L := fun y => (hL _).2 ⟨y, rfl⟩
  let c : Fin N → L := fun j => if h : ∃ i, e i = j ∧ p.ε i = true then ⟨P p.T, hmem _⟩ else 0
  have hce : ∀ i, (c (e i) : Ω) = if p.ε i then P p.T else 0 := by
    intro i
    by_cases hε : p.ε i = true
    · have : ∃ i', e i' = e i ∧ p.ε i' = true := ⟨i, rfl, hε⟩
      simp only [c, dif_pos this, if_pos hε]
    · have : ¬ ∃ i', e i' = e i ∧ p.ε i' = true := by
        rintro ⟨i', h1, h2⟩; rw [e.injective h1] at h2; exact hε h2
      simp only [c, dif_neg this, if_neg hε, ZeroMemClass.coe_zero]
  have hc : ∀ j, ‖(c j : Ω)‖ ≤ 1 := by
    intro j
    by_cases h : ∃ i, e i = j ∧ p.ε i = true
    · simp only [c, dif_pos h]; rw [hP.2.1]; exact hT
    · simp only [c, dif_neg h, ZeroMemClass.coe_zero, norm_zero]; exact zero_le_one
  refine ⟨c, hc, ?_⟩
  rintro a' a'' hGa Q₁ Q₂ Q₃ ⟨j1, hj1n, hj1L, hj1a, hQ1⟩ ⟨j2, hj2n, hj2L, hj2a, hQ2⟩ ⟨j3, hj3n, hj3L, hj3a, hQ3⟩
  let b : Fin (p.N + p.N) → Ω := Fin.append (fun i => a' (e i)) (fun i => a'' (e i))
  let E2 : Fin (p.N + p.N) ↪ Fin (N + N) :=
    (finSumFinEquiv.symm.toEmbedding.trans (Function.Embedding.sumMap e e)).trans finSumFinEquiv.toEmbedding
  have hbE : (fun j => Fin.append a' a'' (E2 j)) = b := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [E2, b, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, finSumFinEquiv_symm_apply_castAdd,
        Fin.append_left]
      show Fin.append a' a'' (finSumFinEquiv (Sum.inl (e i))) = a' (e i)
      rw [finSumFinEquiv_apply_left, Fin.append_left]
    · simp only [E2, b, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, finSumFinEquiv_symm_apply_natAdd,
        Fin.append_right]
      show Fin.append a' a'' (finSumFinEquiv (Sum.inr (e i))) = a'' (e i)
      rw [finSumFinEquiv_apply_right, Fin.append_right]
  have hGb : IsGaussTuple (normValuation Ω) L.val b 1 := hbE ▸ MapBoundedAlgebraicSeries.isGaussTuple_comp_embedding (normValuation Ω) L.val (Fin.append a' a'') E2 hGa
  obtain ⟨ι2, hι2⟩ := hEv η P L b hEmb hBig hP hL hfin hGb
  have hι := isIsometricEvaluation_comp_renameAlgHom_finSumFinEquiv hP b ι2 hι2
  set ι := ι2.comp (IsometricAutomorphisms.renameAlgHom finSumFinEquiv.toEmbedding η)
  have hbl : ∀ i, b (finSumFinEquiv (Sum.inl i)) = a' (e i) := fun i => by
    simp only [b, finSumFinEquiv_apply_left, Fin.append_left]
  have hbr : ∀ i, b (finSumFinEquiv (Sum.inr i)) = a'' (e i) := fun i => by
    simp only [b, finSumFinEquiv_apply_right, Fin.append_right]
  have hgn : ∀ {σ' : Type} (F : boundedAlgebraicSeriesAlgebra η σ'), IsometricAutomorphisms.IsBoundedCoeff η F.1 := fun F => IsometricAutomorphisms.isBoundedCoeff_of_mem hP F.2
  let inlE : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] boundedAlgebraicSeriesAlgebra η (Fin p.N ⊕ Fin p.N) := IsometricAutomorphisms.renameAlgHom Function.Embedding.inl η
  have R1 : ∀ f, j1 (Φ.g (P f)) = ι (inlE ⟨p.τ f, hRep.1 f⟩) := by
    refine map_apply_eq_of_represents hRep ι inlE j1 hj1n (fun y h => ?_) (fun i h => ?_) (fun F => ?_)
    · have : inlE ⟨_, h⟩ = ⟨C y, BoundedAlgebraicSeries.C_mem_boundedAlgebraicSeriesAlgebra hR y⟩ := Subtype.ext (by rw [IsometricAutomorphisms.coe_renameAlgHom_apply, rename_C])
      rw [this, hι.1]; exact (hj1L ⟨P y, hmem y⟩).symm
    · have : inlE ⟨_, h⟩ = ⟨X (Sum.inl i), BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra hR _⟩ :=
        Subtype.ext (by rw [IsometricAutomorphisms.coe_renameAlgHom_apply, rename_X]; rfl)
      rw [this, hι.2.1]
      show b (finSumFinEquiv (Sum.inl i)) = j1 (a (e i))
      rw [hbl, hj1a]
    · rw [hι.2.2, IsometricAutomorphisms.coe_renameAlgHom_apply, IsometricAutomorphisms.gaussNorm_rename _ (hgn F)]
  have R2 : ∀ f, j2 (Φ.g (P f)) = ι (expandCoeffsOnBoundedAlgebraic hR p.τ hfix hid hτE ⟨p.τ f, hRep.1 f⟩) := by
    refine map_apply_eq_of_represents hRep ι (expandCoeffsOnBoundedAlgebraic hR p.τ hfix hid hτE) j2 hj2n (fun y h => ?_) (fun i h => ?_) (fun F => ?_)
    · have : expandCoeffsOnBoundedAlgebraic hR p.τ hfix hid hτE ⟨_, h⟩ = inlE ⟨p.τ y, hRep.1 y⟩ :=
        Subtype.ext (by rw [coe_expandCoeffsOnBoundedAlgebraic, expandCoeffsAlgHom_apply, expandCoeffsFun_C, IsometricAutomorphisms.coe_renameAlgHom_apply]; rfl)
      rw [this, ← R1 y]
      calc j1 (Φ.g (P y)) = Q₁ ⟨P y, hmem y⟩ := (hQ1 ⟨P y, hmem y⟩).symm
        _ = j2 (P y) := (hj2L ⟨P y, hmem y⟩).symm
    · have : expandCoeffsOnBoundedAlgebraic hR p.τ hfix hid hτE ⟨_, h⟩ = ⟨X (Sum.inr i), BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra hR _⟩ :=
        Subtype.ext (by rw [coe_expandCoeffsOnBoundedAlgebraic, expandCoeffsAlgHom_apply, expandCoeffsFun_X])
      rw [this, hι.2.1]
      show b (finSumFinEquiv (Sum.inr i)) = j2 (a (e i))
      rw [hbr, hj2a]
    · rw [hι.2.2, coe_expandCoeffsOnBoundedAlgebraic, gaussNorm_expandCoeffsAlgHom p.τ hfix hid (hgn F)]
  have R3 : ∀ f, j3 (Φ.g (P f)) = ι (substGroupLawOnBoundedAlgebraic hR p.T hT p.ε ⟨p.τ f, hRep.1 f⟩) := by
    refine map_apply_eq_of_represents hRep ι (substGroupLawOnBoundedAlgebraic hR p.T hT p.ε) j3 hj3n (fun y h => ?_) (fun i h => ?_) (fun F => ?_)
    · have : substGroupLawOnBoundedAlgebraic hR p.T hT p.ε ⟨_, h⟩ = ⟨C y, BoundedAlgebraicSeries.C_mem_boundedAlgebraicSeriesAlgebra hR y⟩ :=
        Subtype.ext (by rw [coe_substGroupLawOnBoundedAlgebraic, substGroupLawAlgHom_apply, subst_C])
      rw [this, hι.1]; exact (hj3L ⟨P y, hmem y⟩).symm
    · have hlw : groupLaw p.T p.ε i ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N ⊕ Fin p.N) := by
        have := (substGroupLawOnBoundedAlgebraic hR p.T hT p.ε ⟨_, h⟩).2
        rwa [coe_substGroupLawOnBoundedAlgebraic, substGroupLawAlgHom_apply, subst_X (hasSubst_groupLaw p.T p.ε)] at this
      have : substGroupLawOnBoundedAlgebraic hR p.T hT p.ε ⟨_, h⟩ = ⟨groupLaw p.T p.ε i, hlw⟩ :=
        Subtype.ext (by rw [coe_substGroupLawOnBoundedAlgebraic, substGroupLawAlgHom_apply, subst_X (hasSubst_groupLaw p.T p.ε)])
      rw [this, apply_groupLaw_of_isIsometricEvaluation hR _ ι hι p.T p.ε i hlw]
      show _ = j3 (a (e i))
      simp only [hj3a, hce, hbl, hbr]
      split_ifs <;> ring
    · rw [hι.2.2, coe_substGroupLawOnBoundedAlgebraic, gaussNorm_substGroupLawAlgHom hR p.T hT p.ε (hgn F)]
  have key : ∀ h : K, Q₂ ⟨P h, hmem h⟩ = Q₃ ⟨P h, hmem h⟩ := by
    intro h
    have hts : expandCoeffsOnBoundedAlgebraic hR p.τ hfix hid hτE ⟨p.τ h, hRep.1 h⟩ = substGroupLawOnBoundedAlgebraic hR p.T hT p.ε ⟨p.τ h, hRep.1 h⟩ :=
      Subtype.ext (by rw [coe_expandCoeffsOnBoundedAlgebraic, coe_substGroupLawOnBoundedAlgebraic, expandCoeffsAlgHom_apply, substGroupLawAlgHom_apply]; exact hF.grp h)
    calc Q₂ ⟨P h, hmem h⟩ = j2 (Φ.g (P h)) := hQ2 ⟨P h, hmem h⟩
      _ = j3 (Φ.g (P h)) := by rw [R2, R3, hts]
      _ = Q₃ ⟨P h, hmem h⟩ := (hQ3 ⟨P h, hmem h⟩).symm
  refine ⟨0, zero_lt_one, fun f => ?_⟩
  obtain ⟨h, hh⟩ := (hL f).1 f.2
  obtain rfl : f = ⟨P h, hmem h⟩ := Subtype.ext hh.symm
  rw [key, sub_self, norm_zero, zero_mul]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
