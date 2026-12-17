import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointLaurentMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointOnModel

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube IsBase)

universe u

variable (k : Type u) [CommRing k]

structure ModelHypotheses [IsLocalRing k] : Prop where
  ptf : ValuativePointProperties k
  nv : NormalizedBlowupIsVariety k
  refl : OpenMoveRefl k
  xeq : SpaceEquivariant k
  frac : ModelLocalRingFractionOfRegular k

variable {k}

theorem gaussPointEqSupOpenMovesOnModel [IsLocalRing k] (H : ModelHypotheses k) : GaussPointEqSupOpenMovesOnModel k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP g hg W U hW hUW hUinv hEU
    Q hQ R hR hc f hf
  obtain ⟨a, s, R', hR', hc', ha, hs, hfs, hs0, hsc⟩ :=
    H.frac K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP W U hW hUW hUinv hEU Q hQ R hR hc f hf
  have hQt : Q ∈ untiltTube (V := V) (t := tB) X'.F X'.F.X := hQ.2.1
  have hQU : Q ∈ untiltTube (V := V) (t := tB) X'.F U := ⟨hQt.1, hQt.2.1, ⟨R, hR, hc⟩, hQt.2.2.2⟩
  have hE := H.xeq K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig
  have hQQ := H.refl K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig Q hQt
  have hWv : IsNormalVariety W := by
    obtain ⟨J, hJ, rfl⟩ := hW
    exact (H.nv K' l X'.F X'.F.X J X'.F.var X'.F.inv hJ.1 hJ.2.1).1
  have hRQ' : ∀ Q', IsMove (some N) X' Q Q' true → f ∈ Q'.R ∧ s ∈ Q'.R := by
    intro Q' hQ'
    obtain ⟨R'', hR'', hsg, -⟩ := hEU.2 Q hQU Q' hQ'
    obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tB K' p O V hCy Q
    have e : R'' = R := H.ptf.cen_uniq hWv (hUW.1 hR'') (hUW.1 hR)
      ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hsg.1) ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc)
    exact ⟨(e ▸ hsg.2.1).1 hf,
      (GaussPointExistence.isCenter_of_openMove (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) H.ptf hCy hE hQt hR' hc' hQ').1 hs⟩
  have hga : g.v a = supOpenMoves V N X' Q a := hg.2 Q hQ R' hR' hc' a ha
  have hgs : g.v s = Q.seminorm s := by
    rw [hg.2 Q hQ R' hR' hc' s hs]
    unfold supOpenMoves
    have : {r | ∃ Q' : UntiltPoint V k K' tB, IsMove (some N) X' Q Q' true ∧ r = Q'.seminorm s} = {Q.seminorm s} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨Q', hQ', rfl⟩
        exact hsc Q' hQ'
      · rintro rfl
        exact ⟨Q, hQQ, rfl⟩
    rw [this, csSup_singleton]
  have hmulQ : ∀ Q', IsMove (some N) X' Q Q' true → Q'.seminorm a = Q'.seminorm f * Q.seminorm s := by
    intro Q' hQ'
    rw [← hfs, GaussPointExistence.seminorm_mul (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) hCy Q' (hRQ' Q' hQ').1 (hRQ' Q' hQ').2,
      hsc Q' hQ']
  have hsupa : supOpenMoves V N X' Q a = supOpenMoves V N X' Q f * Q.seminorm s := by
    unfold supOpenMoves
    have : {r | ∃ Q' : UntiltPoint V k K' tB, IsMove (some N) X' Q Q' true ∧ r = Q'.seminorm a} =
        Q.seminorm s • {r | ∃ Q' : UntiltPoint V k K' tB, IsMove (some N) X' Q Q' true ∧ r = Q'.seminorm f} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨Q', hQ', rfl⟩
        exact ⟨Q'.seminorm f, ⟨Q', hQ', rfl⟩, by rw [hmulQ Q' hQ', mul_comm]⟩
      · rintro ⟨x, ⟨Q', hQ', rfl⟩, rfl⟩
        exact ⟨Q', hQ', by rw [hmulQ Q' hQ', mul_comm]⟩
    rw [this, Real.sSup_smul_of_nonneg hs0.le, smul_eq_mul, mul_comm]
  have hgm : g.v a = g.v f * g.v s := by
    rw [← hfs]
    exact g.mul f (by rw [hg.1]; trivial) s (by rw [hg.1]; trivial)
  rw [hga, hsupa, hgs] at hgm
  exact (mul_right_cancel₀ hs0.ne' hgm).symm

theorem gaussPointHomogeneousSummandLe [IsLocalRing k] (hL : GaussPointLaurentMonomialLe k) : GaussPointHomogeneousSummandLe k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP g hg s f hf d hd
  classical
  let hfun : (Fin l → ℤ) → K := fun d =>
    if h : f d ∈ X'.F.G.pc d then Classical.choose (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X' h) else 0
  have hfe : ∀ d ∈ s, f d = algebraMap K K' (hfun d) * ∏ i, X'.v i ^ d i := by
    intro d hd
    simp only [hfun, dif_pos (hf d hd)]
    exact Classical.choose_spec (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X' (hf d hd))
  rw [Finset.sum_congr rfl hfe, hfe d hd]
  exact hL K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP g hg s hfun d hd

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointOnModel
