import Foliation.AllRanks.Local.LieAlgebroid.CyclicBlockDecomposition
import Foliation.AllRanks.Local.LieAlgebroid.LieAlgebroidFrame
import Foliation.AllRanks.Local.TerminalCase.AnchorPreservesResidueField

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Splitting TerminalCase

theorem existsCyclicBlockCompletion : ExistsCyclicBlockCompletion.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hIm bd hbd hB2K hB2deg g X hgK hg0 hh htt hfc hanc hhor h2
  classical
  have hV : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  have hP := hok.isParameterCompletion
  set B : Matrix (Fin ch.complementLength) (Fin ch.complementLength) Ω := bd.secondNormalModule.connMatrixAt g with hBdef
  have hBapply : ∀ l l', B l l' = ∑ j, g j * bd.secondConnectionMatrix j l l' := by
    intro l l'; simp [hBdef, AlgebroidModule.connMatrixAt, Matrix.sum_apply]
  have hBK : ∀ l l', B l l' ∈ D.residueField := fun l l' => by
    rw [hBapply]; exact D.residueField.sum_mem fun j _ => D.residueField.mul_mem (hgK j) (hB2K j l l')
  have hBc : ∀ l l', B l l' ≠ 0 → ch.complementDegreeClass l' = ch.complementDegreeClass l := by
    intro l l' h
    rw [hBapply] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hg : g j ≠ 0 := left_ne_zero_of_mul hj
    have hb : bd.secondConnectionMatrix j l l' ≠ 0 := right_ne_zero_of_mul hj
    have hdx : ch.basisDegreeClass j = 0 := by by_contra hd; exact hg (hg0 j hd)
    by_contra hne
    exact hb (hB2deg j l l' (by rw [hdx, add_zero]; exact hne))
  have hDK : ∀ a ∈ D.residueField, bd.toAlgebroid.anchor g a ∈ D.residueField := anchor_maps_KT hV htt hanc
  have hD0 : ∃ a ∈ D.residueField, bd.toAlgebroid.anchor g a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : IsResidueDerivation D X 0 := by
      refine ⟨(boundedDerivations k Ω).zero_mem, fun z hz w w' hw hw' => ?_⟩
      have := hanc.2 z hz w w' hw hw'
      rw [hcon w (TerminalCase.isResidue_mem_KT hw)] at this
      rw [← this]; rfl
    obtain ⟨-, δ, -, huniq⟩ := (lieAlgebroidFrameDecomposition.{u} k Ω E n ρ D ch hok hIm).1 X htt
    have e1 := huniq _ h0
    have e2 := huniq _ hanc
    have hz : bd.toAlgebroid.anchor g = 0 := e2.trans e1.symm
    have : bd.toAlgebroid.anchorOrder g = ⊤ := by unfold AlgebroidData.anchorOrder; rw [hz]; exact phi_zero_eq_top
    rw [this] at hhor
    exact not_top_lt hhor
  obtain ⟨W, pos, blk, qlen, α, hWK, hWu, hWc, hblk, hpos, huniq, hαK, hnext, hlast, hsN⟩ :=
    exists_cyclic_blocks_slope_gt D.residueField (bd.toAlgebroid.anchor g) hDK hD0 B hBK ch.complementDegreeClass hBc (bd.toAlgebroid.anchorOrder g) h2
  obtain ⟨b, bnew, hbO, hbres, hPnew, hbdeg⟩ :=
    exists_exact_completion_of_unit_matrix hV hP W hWK hWu ch.complementDegreeClass (fun i l h => hWc i l h)
  have hresb : ∀ l, (fun l'' => sharpResidue D (b l l'')) = W l := fun l =>
    funext fun l'' => sharpResidue_eq hV (hbO l l'') (hbres l l'')
  have hnlO : ∀ l, ch.complement l ∈ D.boundaryNormalization := fun l => (hP.mem_maxIdeal l).1
  refine ⟨fun i => ∑ l, b i l * ch.complement l, bnew, pos, blk, qlen, α, hPnew,
    ⟨hpos, huniq, fun l l' h => ?_, hαK, fun l l' h1 h2' => ?_, fun l h => ?_⟩, hsN⟩
  · rw [hbdeg, hbdeg]; exact (hblk l l').1 h
  ·
    obtain ⟨γ, hγO, hγJ, hγr⟩ := derivation_apply_lifted_combination hV hbd hP hfc htt hanc (b l) (hbO l)
    have hγW : ∀ l'', sharpResidue D (γ l'') = W l' l'' := by
      intro l''
      rw [hγr, hresb, hnext l l' h1 h2']
    have e1 : X (∑ l'', b l l'' * ch.complement l'') - ∑ l'', b l' l'' * ch.complement l'' =
        (X (∑ l'', b l l'' * ch.complement l'') - ∑ l'', γ l'' * ch.complement l'') + ∑ l'', (γ l'' - b l' l'') * ch.complement l'' := by
      rw [show ∑ l'', (γ l'' - b l' l'') * ch.complement l'' = ∑ l'', γ l'' * ch.complement l'' - ∑ l'', b l' l'' * ch.complement l'' by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l'' _ => sub_mul _ _ _]
      ring
    show MemMaxSqAddBoundary D (X (∑ l'', b l l'' * ch.complement l'') - ∑ l'', b l' l'' * ch.complement l'')
    rw [e1]
    refine TerminalCase.memMaxSqAddBoundary_add hγJ (memMaxSqAddBoundary_sum_mul_of_isInMaximalIdeal hV (fun l'' => ?_) fun l'' => hP.mem_maxIdeal l'')
    refine isInMaximalIdeal_of_sharpResidue_eq_zero hV (D.boundaryNormalization.sub_mem (hγO l'') (hbO l' l'')) ?_
    rw [sharpResidue_sub_of_mem_osharp hV (hγO l'') (hbO l' l''), hγW, sharpResidue_eq hV (hbO l' l'') (hbres l' l''), sub_self]
  ·
    have hβ : ∀ l', ∃ β : E, β ∈ D.boundaryNormalization ∧ (blk l' ≠ blk l → β = 0) ∧
        (blk l' = blk l → IsResidue D β (α (blk l) (pos l'))) := by
      intro l'
      by_cases hb : blk l' = blk l
      · have hlt : pos l' < qlen (blk l) := hb ▸ hpos l'
        obtain ⟨x, y, hy, hxy⟩ := exists_frac_of_mem_KT hV (hαK l (pos l') hlt)
        exact ⟨(x : E) / (y : E), frac_mem_boundaryNormalization hV x y hy, fun h => absurd hb h,
          fun _ => by rw [hxy]; exact isResidue_frac hV x y hy⟩
      · exact ⟨0, D.boundaryNormalization.zero_mem, fun _ => rfl, fun h => absurd h hb⟩
    choose β hβO hβ0 hβr using hβ
    have hβres : ∀ l', sharpResidue D (β l') = if blk l' = blk l then α (blk l) (pos l') else 0 := by
      intro l'
      by_cases hb : blk l' = blk l
      · rw [if_pos hb]; exact sharpResidue_eq hV (hβO l') (hβr l' hb)
      · rw [if_neg hb, hβ0 l' hb]; exact sharpResidue_zero_of_validBase hV
    refine ⟨β, hβO, hβ0, hβr, ?_⟩
    obtain ⟨γ, hγO, hγJ, hγr⟩ := derivation_apply_lifted_combination hV hbd hP hfc htt hanc (b l) (hbO l)
    set δc : Fin ch.complementLength → E := fun l'' => γ l'' + ∑ l', β l' * b l' l'' with hδc
    have hδO : ∀ l'', δc l'' ∈ D.boundaryNormalization := fun l'' =>
      D.boundaryNormalization.add_mem (hγO l'') (D.boundaryNormalization.sum_mem fun l' _ => D.boundaryNormalization.mul_mem (hβO l') (hbO l' l''))
    have hδr : ∀ l'', sharpResidue D (δc l'') = 0 := by
      intro l''
      have hL := congrFun (hlast l h) l''
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hL
      rw [hδc]
      simp only
      rw [sharpResidue_add_of_mem_osharp hV (hγO l'') (D.boundaryNormalization.sum_mem fun l' _ => D.boundaryNormalization.mul_mem (hβO l') (hbO l' l'')),
        sharpResidue_sum_of_mem_osharp hV _ fun l' _ => D.boundaryNormalization.mul_mem (hβO l') (hbO l' l''), hγr, hresb]
      rw [← hL]
      congr 1
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [sharpResidue_mul_of_mem_osharp hV (hβO l') (hbO l' l''), hβres, sharpResidue_eq hV (hbO l' l'') (hbres l' l'')]
    have e1 : X (∑ l'', b l l'' * ch.complement l'') + ∑ l', β l' * ∑ l'', b l' l'' * ch.complement l'' =
        (X (∑ l'', b l l'' * ch.complement l'') - ∑ l'', γ l'' * ch.complement l'') + ∑ l'', δc l'' * ch.complement l'' := by
      have e2 : ∑ l', β l' * ∑ l'', b l' l'' * ch.complement l'' = ∑ l'', (∑ l', β l' * b l' l'') * ch.complement l'' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l'' _ => Finset.sum_congr rfl fun l' _ => by ring
      rw [e2]
      simp only [hδc, add_mul, Finset.sum_add_distrib]
      ring
    show MemMaxSqAddBoundary D (X (∑ l'', b l l'' * ch.complement l'') + ∑ l', β l' * ∑ l'', b l' l'' * ch.complement l'')
    rw [e1]
    exact TerminalCase.memMaxSqAddBoundary_add hγJ (memMaxSqAddBoundary_sum_mul_of_isInMaximalIdeal hV (fun l'' => isInMaximalIdeal_of_sharpResidue_eq_zero hV (hδO l'') (hδr l''))
      fun l'' => hP.mem_maxIdeal l'')

end Foliation.AllRanks.Local.LieAlgebroid
