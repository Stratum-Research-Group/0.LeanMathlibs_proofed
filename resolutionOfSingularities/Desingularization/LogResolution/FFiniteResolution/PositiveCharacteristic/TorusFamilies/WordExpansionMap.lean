import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LaurentMonomial
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem coeff_single_expansion_map_of_induces (i : K →ₐ[k] K') (v : ι → K') {q : LocalPresentation k K} {q' : LocalPresentation k K'} (hInd : InducesFixingVariables i v q q')
    (hq : q'.N = q.N) (t : Fin q.N) (f : K) :
    coeff (Finsupp.single (Fin.cast hq.symm t) 1) (q'.τ (i f)) = i (coeff (Finsupp.single t 1) (q.τ f)) := by
  obtain ⟨hq0, -, -, hc⟩ := hInd.1
  obtain ⟨hf, e⟩ := hc ⟨f, trivial⟩ (Finsupp.single (Fin.cast hq.symm t) 1)
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, Finsupp.equivMapDomain_single] at e
  rw [e]
  have : (finCongr hq0) (Fin.cast hq.symm t) = t := by ext; simp
  rw [this]

def wordVarMap {j j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) {N N' M M' : ℕ} (h : N = j) (h' : N' = j') (hq : M' = M) :
    Fin N ⊕ (Fin M ⊕ Empty) → Fin N' ⊕ (Fin M' ⊕ Empty) :=
  Sum.elim (fun t => Sum.inl (Fin.cast h'.symm (σ.symm (Sum.inl (Fin.cast h t)))))
    (Sum.elim (fun t => Sum.inr (Sum.inl (Fin.cast hq.symm t))) (fun e => e.elim))

def torusVarOfCubeVar {j j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) {N' M' : ℕ} (h' : N' = j') (b : ι) : Fin N' ⊕ (Fin M' ⊕ Empty) :=
  Sum.inl (Fin.cast h'.symm (σ.symm (Sum.inr b)))

theorem coeff_wordExpansion_map_of_induces [Fintype ι] [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading k K j)
    (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    {tor q : LocalPresentation k K} {tor' q' : LocalPresentation k K'} (hT : IsTorusPresentation G tor) (hT' : IsTorusPresentation G' tor')
    (hInd : InducesFixingVariables i v q q') (h : tor.N = j) (h' : tor'.N = j') (hq : q'.N = q.N) :
    (∀ u f, coeff (Finsupp.single (wordVarMap σ h h' hq u) 1) ((wordExpansion [tor', q']).τ (i f)) =
      i (coeff (Finsupp.single u 1) ((wordExpansion [tor, q]).τ f))) ∧
    (∀ b f, coeff (Finsupp.single (torusVarOfCubeVar (M' := q'.N) σ h' b) 1) ((wordExpansion [tor', q']).τ (i f)) = 0) ∧
    (∀ b u, coeff (Finsupp.single (wordVarMap σ h h' hq u) 1) ((wordExpansion [tor', q']).τ (v b)) = 0) ∧
    (∀ b b', coeff (Finsupp.single (torusVarOfCubeVar (M' := q'.N) σ h' b') 1) ((wordExpansion [tor', q']).τ (v b)) =
      if b = b' then v b else 0) := by
  obtain ⟨c1, c2, c3⟩ := coeff_single_expansion_cube_of_isTorusPresentation i v G G' σ hpc hT hT' h h'
  refine ⟨fun u f => ?_, fun b f => ?_, fun b u => ?_, fun b b' => ?_⟩
  · rcases u with t | t | e
    · exact (coeff_single_inl_wordExpansion_pair tor' q' _ (i f)).trans ((c1 t f).trans (congrArg i (coeff_single_inl_wordExpansion_pair tor q t f).symm))
    · exact (coeff_single_inr_wordExpansion_pair tor' q' _ (i f)).trans ((coeff_single_expansion_map_of_induces i v hInd hq t f).trans (congrArg i (coeff_single_inr_wordExpansion_pair tor q t f).symm))
    · exact e.elim
  · exact (coeff_single_inl_wordExpansion_pair tor' q' _ (i f)).trans (c2 b f)
  · rcases u with t | t | e
    · refine (coeff_single_inl_wordExpansion_pair tor' q' _ (v b)).trans ?_
      rw [c3]; simp
    · refine (coeff_single_inr_wordExpansion_pair tor' q' _ (v b)).trans ?_
      rw [hInd.2 b, MvPowerSeries.coeff_C]; simp
    · exact e.elim
  · refine (coeff_single_inl_wordExpansion_pair tor' q' _ (v b)).trans ?_
    rw [c3]
    by_cases hb : b = b'
    · subst hb; simp
    · simp [hb, Ne.symm hb]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
