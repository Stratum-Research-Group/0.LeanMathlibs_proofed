import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomialClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem coeff_single_map_of_extendsPresentationFixingVars (i : K →ₐ[k] K') (v : ι → K') {q : LocalPresentation vk K} {q' : LocalPresentation vk K'} (hInd : ExtendsPresentationFixingVars i v q q')
    (hq : q'.N = q.N) (t : Fin q.N) (f : K) :
    coeff (Finsupp.single (Fin.cast hq.symm t) 1) (q'.τ (i f)) = i (coeff (Finsupp.single t 1) (q.τ f)) := by
  obtain ⟨hq0, -, -, hc⟩ := hInd.1
  obtain ⟨hf, e⟩ := hc ⟨f, trivial⟩ (Finsupp.single (Fin.cast hq.symm t) 1)
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, Finsupp.equivMapDomain_single,
    AlgHom.restrictScalars_apply] at e
  rw [e]
  have hcast : (finCongr hq0) (Fin.cast hq.symm t) = t := by ext; simp
  rw [hcast]

def torusWordVarsMap {j j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) {N N' M M' : ℕ} (h : N = j) (h' : N' = j') (hq : M' = M) :
    Fin N ⊕ (Fin M ⊕ Empty) → Fin N' ⊕ (Fin M' ⊕ Empty) :=
  Sum.elim (fun t => Sum.inl (Fin.cast h'.symm (σ.symm (Sum.inl (Fin.cast h t)))))
    (Sum.elim (fun t => Sum.inr (Sum.inl (Fin.cast hq.symm t))) (fun e => e.elim))

def cubeTorusVar {j j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) {N' M' : ℕ} (h' : N' = j') (b : ι) : Fin N' ⊕ (Fin M' ⊕ Empty) :=
  Sum.inl (Fin.cast h'.symm (σ.symm (Sum.inr b)))

theorem coeff_single_expansionOfList_torus_cube [Fintype ι] [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading vk K j)
    (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    {tor q : LocalPresentation vk K} {tor' q' : LocalPresentation vk K'} (hT : IsTorusPresentation G tor) (hT' : IsTorusPresentation G' tor')
    (hInd : ExtendsPresentationFixingVars i v q q') (h : tor.N = j) (h' : tor'.N = j') (hq : q'.N = q.N) :
    (∀ u f, coeff (Finsupp.single (torusWordVarsMap σ h h' hq u) 1) ((expansionOfList [tor', q']).τ (i f)) =
      i (coeff (Finsupp.single u 1) ((expansionOfList [tor, q]).τ f))) ∧
    (∀ b f, coeff (Finsupp.single (cubeTorusVar (M' := q'.N) σ h' b) 1) ((expansionOfList [tor', q']).τ (i f)) = 0) ∧
    (∀ b u, coeff (Finsupp.single (torusWordVarsMap σ h h' hq u) 1) ((expansionOfList [tor', q']).τ (v b)) = 0) ∧
    (∀ b b', coeff (Finsupp.single (cubeTorusVar (M' := q'.N) σ h' b') 1) ((expansionOfList [tor', q']).τ (v b)) =
      if b = b' then v b else 0) := by
  obtain ⟨c1, c2, c3⟩ := coeff_single_torusExpansion_cube i v G G' σ hpc hT hT' h h'
  refine ⟨fun u f => ?_, fun b f => ?_, fun b u => ?_, fun b b' => ?_⟩
  · rcases u with t | t | e
    · exact (coeff_single_inl_expansionOfList_pair tor' q' _ (i f)).trans ((c1 t f).trans (congrArg i (coeff_single_inl_expansionOfList_pair tor q t f).symm))
    · exact (coeff_single_inr_expansionOfList_pair tor' q' _ (i f)).trans
        ((coeff_single_map_of_extendsPresentationFixingVars i v hInd hq t f).trans (congrArg i (coeff_single_inr_expansionOfList_pair tor q t f).symm))
    · exact e.elim
  · exact (coeff_single_inl_expansionOfList_pair tor' q' _ (i f)).trans (c2 b f)
  · rcases u with t | t | e
    · refine (coeff_single_inl_expansionOfList_pair tor' q' _ (v b)).trans ?_
      rw [c3]; simp
    · refine (coeff_single_inr_expansionOfList_pair tor' q' _ (v b)).trans ?_
      rw [hInd.2 b, MvPowerSeries.coeff_C]; simp
    · exact e.elim
  · refine (coeff_single_inl_expansionOfList_pair tor' q' _ (v b)).trans ?_
    rw [c3]
    by_cases hb : b = b'
    · subst hb; simp
    · simp [hb, Ne.symm hb]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
