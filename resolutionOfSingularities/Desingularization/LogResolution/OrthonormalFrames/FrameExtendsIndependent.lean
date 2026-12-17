import Desingularization.LogResolution.OrthonormalFrames.SpanImageSubring
import Desingularization.LogResolution.OrthonormalFrames.UnitBallPBasis
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse

set_option maxHeartbeats 1600000 in
theorem frameExtendsIndependent {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hW : ExistsOrthonormalFlagBasis k p) (hI : KernelInSqAddPolyRelations.{u} p) (hTG : TateSubmoduleNormedGenerators.{u}) (hEt : ExistsEtalePresentation.{u} p)
    (hMonomialsIndep : PBasisMonomialsIndependent.{u} p) : FrameExtendsIndependent k p := by
  intro K P _ _ _ _ _ η n n' j m T hHyp r h₀ h00 hli
  classical
  have : CompleteSpace P := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CompleteSpace T.K' := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete T.sph
  have hK := isClosed_coeffField T.toUltrametricSetting
  have hKA := mem_closedGeneratedSubring_of_mem_coeffField T.toUltrametricSetting
  set CL := Subring.closure ((T.K' : Set P) ∪ Set.range η) with hCL
  have hCLA : CL ≤ closedGeneratedSubring T.toUltrametricSetting := Subring.le_topologicalClosure _
  obtain ⟨M1, h1, A1, hWF1, hAffW, -, -⟩ := hHyp ∅
  obtain ⟨W, s, b, hW1, hGw, hbA, hdec⟩ := hAffW
  set x1 : Fin M1 → P := fun a => ∑ l, A1 a l * η (h1 l) with hx1
  set w : Fin m → P := fun l => MvPolynomial.eval x1 (W l) with hw
  have hx1S : ∀ a, x1 a ∈ CL := fun a => Subring.sum_mem _ fun l _ =>
    Subring.mul_mem _ (Subring.subset_closure (Or.inl (hWF1.mem a l)))
      (Subring.subset_closure (Or.inr ⟨h1 l, rfl⟩))
  have hwS : ∀ l, w l ∈ CL := fun l => by
    obtain ⟨Wf, hWf⟩ := exists_map_subtype_eq_of_coeff_mem T.K' (W l) fun I => (hW1 l I).1
    have e : w l = MvPolynomial.eval₂ T.K'.subtype x1 Wf := by
      rw [hw]; simp only; rw [← hWf, MvPolynomial.eval_map]
    rw [e]
    refine (Subring.closure_le.2 ?_) (eval₂_mem_closure T.toUltrametricSetting x1 Wf)
    rintro z (hz | ⟨a, rfl⟩)
    · exact Subring.subset_closure (Or.inl hz)
    · exact hx1S a
  have hb' : ∀ i, ∃ b' ∈ CL, ‖b i - b'‖ < 1 := fun i => by
    obtain ⟨b', hb', hd⟩ := Metric.mem_closure_iff.1 (hbA i).1 1 one_pos
    exact ⟨b', hb', by rw [← dist_eq_norm]; exact hd⟩
  choose b' hb'S hb'1 using hb'
  choose Sw hSw using fun l => exists_finset_of_mem_span T.toUltrametricSetting (mem_span_of_mem_closure T.toUltrametricSetting (hwS l))
  choose Sb hSb using fun i => exists_finset_of_mem_span T.toUltrametricSetting (mem_span_of_mem_closure T.toUltrametricSetting (hb'S i))
  obtain ⟨y, hy⟩ := T.ysep
  set S0 : Finset K := Finset.univ.image h₀ ∪ Finset.univ.biUnion Sw ∪ Finset.univ.biUnion Sb ∪
    Finset.univ.image (fun c => (T.an.ss c : K)) with hS0
  obtain ⟨Mg, g, hSg, htbg, hyg, hfrac, τA, hτA, hτpb⟩ :=
    exists_ringAdjoin_pBasis_of_finset T.an.kst T.an.s0 T.an.ss T.an.pbst T.an.fin T.tb y hy S0
  set G : Finset K := Finset.univ.image g with hGdef
  have hgG : ∀ i, g i ∈ G := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hSG : ∀ z ∈ S0, z ∈ G := fun z hz => by obtain ⟨i, rfl⟩ := hSg z hz; exact hgG i
  obtain ⟨M, hr, h, initialFrame, hWF0, hpre, hS, hspanG⟩ := exists_isOrthonormalFlagBasis_extend_span hW T.toUltrametricSetting T.big h₀ hli G
  have hM0 : 0 < M := lt_of_lt_of_le (Nat.succ_pos r) hr
  have hh0 : h ⟨0, hM0⟩ = 1 := by
    have e1 : (⟨0, hM0⟩ : Fin M) = Fin.castLE hr 0 := Fin.ext rfl
    rw [e1, hpre, h00]
  obtain ⟨A, hOrthonormalFlag, hA00⟩ := exists_isOrthonormalFlagBasis_apply_zero_zero_eq_one T.toUltrametricSetting hWF0 hM0 hh0
  set x : Fin M → P := fun a => ∑ l, A a l * η (h l) with hxdef
  have hhG : ∀ l, h l ∈ G := by
    intro l
    by_cases hl : r + 1 ≤ (l : ℕ)
    · exact hS l hl
    · have e : l = Fin.castLE hr ⟨l, by omega⟩ := Fin.ext rfl
      rw [e, hpre]
      exact hSG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  set V := Submodule.span T.K' (Set.range fun a => η (h a)) with hV
  have hx : ∀ a, ‖x a‖ ≤ 1 := hOrthonormalFlag.le
  have hxS : ∀ a, x a ∈ CL := fun a => Subring.sum_mem _ fun l _ =>
    Subring.mul_mem _ (Subring.subset_closure (Or.inl (hOrthonormalFlag.mem a l)))
      (Subring.subset_closure (Or.inr ⟨h l, rfl⟩))
  have hxA : ∀ a, x a ∈ closedGeneratedSubring T.toUltrametricSetting := fun a => hCLA (hxS a)
  have hwV : ∀ l, w l ∈ V := fun l => hSw l V fun g' hg' => hspanG g' (hSG _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hg'⟩)))))
  have hb'V : ∀ i, b' i ∈ V := fun i => hSb i V fun g' hg' => hspanG g' (hSG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hg'⟩))))
  have linInTate : ∀ z ∈ V, MemTateAlgebra T.K' x ‖z‖ z := fun z hz => by
    obtain ⟨Q, hQ, hQn⟩ := exists_mvPolynomial_bounded_of_isOrthonormalFlagBasis T.toUltrametricSetting hOrthonormalFlag z hz
    have := memTateAlgebra_eval T.K' x (ofPolynomial Q) hQn
    rwa [eval_ofPolynomial, hQ] at this
  have hw1 : ∀ l, ‖w l‖ ≤ 1 := hGw.1
  have hbn : ∀ i, ‖b' i‖ ≤ 1 := fun i => by
    have e : b' i = b i + -(b i - b' i) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hbA i).2 ?_)
    rw [norm_neg]; exact (hb'1 i).le
  have haffx : ∀ z ∈ closedGeneratedSubring T.toUltrametricSetting, MemTateAlgebra T.K' x ‖z‖ z :=
    memTateAlgebra_of_mem_of_decomposition T.K' hK (closedGeneratedSubring T.toUltrametricSetting) (isClosed_closedGeneratedSubring _) x w b b' hx hxA hKA
      (fun l => TateFractionField.memTateAlgebra_mono (linInTate _ (hwV l)) (hw1 l))
      (fun i => TateFractionField.memTateAlgebra_mono (linInTate _ (hb'V i)) (hbn i)) (fun i => (hbA i).1) hb'1 hdec
  have hgV : ∀ i, η (g i) ∈ V := fun i => hspanG _ (hgG i)
  choose ca hca using fun i => (Submodule.mem_span_range_iff_exists_fun T.K').1 (hgV i)
  obtain ⟨N, hN⟩ := exists_degree_bound_of_norm_eval_lt_one T.K' x
  obtain ⟨nf, f, hf⟩ := exists_finite_generators_ker (MvPolynomial.eval₂Hom T.an.kst.subtype (Sum.elim h g))
  have hAR : Subring.closure ((T.an.kst : Set K) ∪ Set.range h ∪ Set.range g) =
      Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin T.an.kst g := by
    apply le_antisymm
    · rw [Subring.closure_le]
      rintro z ((hz | ⟨l, rfl⟩) | ⟨i, rfl⟩)
      · exact Subring.subset_closure (Or.inl hz)
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hhG l)
        rw [← hi]; exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
      · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
    · rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin, Subring.closure_le]
      rintro z (hz | ⟨i, rfl⟩)
      · exact Subring.subset_closure (Or.inl (Or.inl hz))
      · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  refine ⟨{
      M := M
      h := h
      A := A
      A_mem := hOrthonormalFlag.mem
      diag := hOrthonormalFlag.diag
      tri := hOrthonormalFlag.tri
      one := ⟨⟨0, hM0⟩, rfl, hh0⟩
      x := x
      x_eq := fun a => rfl
      x_le := hOrthonormalFlag.le
      orth := hOrthonormalFlag.orth
      aff := fun z hz => haffx z hz
      gen := trivial
      N := N
      rel := hN
      M1 := Mg
      h1 := g
      a := Matrix.of fun i l => ((ca i l : T.K') : P)
      a_mem := fun i l => (ca i l).2
      a_eq := fun i => by
        rw [← hca i]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Subfield.smul_def, smul_eq_mul, Matrix.of_apply]
      tb_mem := htbg
      ss_mem := fun c => Or.inr (hSg _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
      Aring := Subring.closure ((T.an.kst : Set K) ∪ Set.range h ∪ Set.range g)
      Aring_eq := rfl
      frac := by rw [hAR]; exact hfrac
      ypb := ⟨m, y, fun i => by
          obtain ⟨i', hi'⟩ := hyg i
          rw [← hi']; exact Subring.subset_closure (Or.inr ⟨i', rfl⟩),
        by rw [hAR]; exact existsUnique_pBasis_expansion_of_isPBasis _ _ τA hτA hτpb⟩
      nf := nf
      f := f
      f_ker := fun F' => by rw [← hf F', MvPolynomial.coe_eval₂Hom]
      A00 := hA00 }, hr, fun s' => hpre s'⟩

end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
