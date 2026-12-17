import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.SpanImageSubring
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse

set_option maxHeartbeats 1600000 in
theorem frameExtension_of_tateDivisionWithBounds {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hW : ExistsOrthonormalFlag k p) (hI : KernelIdempotentRelation.{u} p) (hTG : TateDivisionWithBounds.{u}) (hEt : ExistsEtalePresentation.{u} p)
    (hMonomialsIndep : PBasisMonomialsIndependent.{u} p) : FrameExtension k p := by
  intro K P _ _ _ _ _ η n n' j m T hE hHyp r h₀ h00 hli
  classical
  have : CompleteSpace P := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace T.K' := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.completeSpace_of_sphericallyComplete T.sph
  have hK := isClosed_coeffField T.toTangentSetting
  have hKA := mem_adjoinClosureSubring_of_mem_coeffField T.toTangentSetting
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have hι : ∀ c : T.K', ‖T.K'.subtype c‖ ≤ ‖c‖ := fun c => le_rfl
  set CL := Subring.closure ((T.K' : Set P) ∪ Set.range η) with hCL
  have hCLA : CL ≤ adjoinClosureSubring T.toTangentSetting := Subring.le_topologicalClosure _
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
    refine (Subring.closure_le.2 ?_) (eval₂_mem_closure_union_range T.toTangentSetting x1 Wf)
    rintro z (hz | ⟨a, rfl⟩)
    · exact Subring.subset_closure (Or.inl hz)
    · exact hx1S a
  have hb' : ∀ i, ∃ b' ∈ CL, ‖b i - b'‖ < 1 := fun i => by
    obtain ⟨b', hb', hd⟩ := Metric.mem_closure_iff.1 (hbA i).1 1 one_pos
    exact ⟨b', hb', by rw [← dist_eq_norm]; exact hd⟩
  choose b' hb'S hb'1 using hb'
  choose Sw hSw using fun l => exists_finset_of_mem_span T.toTangentSetting (mem_span_of_mem_closure_union_range T.toTangentSetting (hwS l))
  choose Sb hSb using fun i => exists_finset_of_mem_span T.toTangentSetting (mem_span_of_mem_closure_union_range T.toTangentSetting (hb'S i))
  obtain ⟨y, hyI, hysep⟩ := T.ysep
  have : CharP T.B₀ p := charP_of_injective_algebraMap (algebraMap k T.B₀).injective p
  have : Algebra.EssFiniteType k K := hE
  have : Algebra.EssFiniteType T.B₀ K := Algebra.EssFiniteType.of_comp k T.B₀ K
  obtain ⟨G, hSG, hyG, hgen, hpres⟩ := hEt T.B₀ K m y
    (Finset.univ.image h₀ ∪ Finset.univ.biUnion Sw ∪ Finset.univ.biUnion Sb) hyI hysep
  obtain ⟨M, hr, h, A, hOrthonormalFlag, hpre, hS, hspanG⟩ := exists_isOrthonormalFlag_extending hW T.toTangentSetting T.big h₀ hli G
  set x : Fin M → P := fun a => ∑ l, A a l * η (h l) with hxdef
  have hhG : ∀ l, h l ∈ G := by
    intro l
    by_cases hl : r + 1 ≤ (l : ℕ)
    · exact hS l hl
    · have e : l = Fin.castLE hr ⟨l, by omega⟩ := Fin.ext rfl
      rw [e, hpre]
      exact hSG (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  set V := Submodule.span T.K' (Set.range fun a => η (h a)) with hV
  have hVx : ∀ z ∈ V, z ∈ Submodule.span T.K' (Set.range x) := fun z hz => by
    obtain ⟨c, hc, rfl⟩ := exists_coords_norm_le_of_isOrthonormalFlag T.toTangentSetting hOrthonormalFlag z hz
    refine Submodule.sum_mem _ fun a _ => ?_
    have e : c a * x a = (⟨c a, (hc a).1⟩ : T.K') • x a := by rw [Subfield.smul_def, smul_eq_mul]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hGx : ∀ g ∈ (G : Set K), η g ∈ Submodule.span T.K' (Set.range x) := fun g hg =>
    hVx _ (hspanG g hg)
  have hx : ∀ a, ‖x a‖ ≤ 1 := hOrthonormalFlag.le
  have hxS : ∀ a, x a ∈ CL := fun a => Subring.sum_mem _ fun l _ =>
    Subring.mul_mem _ (Subring.subset_closure (Or.inl (hOrthonormalFlag.mem a l)))
      (Subring.subset_closure (Or.inr ⟨h l, rfl⟩))
  have hxA : ∀ a, x a ∈ adjoinClosureSubring T.toTangentSetting := fun a => hCLA (hxS a)
  have hwV : ∀ l, w l ∈ V := fun l => hSw l V fun g hg => hspanG g (hSG (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hg⟩))))
  have hb'V : ∀ i, b' i ∈ V := fun i => hSb i V fun g hg => hspanG g (hSG (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hg⟩)))
  have linInTate : ∀ z ∈ V, MemTateAlgebra T.K' x ‖z‖ z := fun z hz => by
    obtain ⟨Q, hQ, hQn⟩ := exists_mvPolynomial_norm_le_of_isOrthonormalFlag T.toTangentSetting hOrthonormalFlag z hz
    have := memTateAlgebra_tateEval T.K' x (ofPolynomial Q) hQn
    rwa [tateEval_ofPolynomial, hQ] at this
  have hw1 : ∀ l, ‖w l‖ ≤ 1 := hGw.1
  have hbn : ∀ i, ‖b' i‖ ≤ 1 := fun i => by
    have e : b' i = b i + -(b i - b' i) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hbA i).2 ?_)
    rw [norm_neg]; exact (hb'1 i).le
  have haffx : ∀ z ∈ adjoinClosureSubring T.toTangentSetting, MemTateAlgebra T.K' x ‖z‖ z :=
    memTateAlgebra_of_mem_of_decomposition T.K' hK (adjoinClosureSubring T.toTangentSetting) (isClosed_adjoinClosureSubring _) x w b b' hx hxA hKA
      (fun l => TateClosure.memTateAlgebra_mono (linInTate _ (hwV l)) (hw1 l))
      (fun i => TateClosure.memTateAlgebra_mono (linInTate _ (hb'V i)) (hbn i)) (fun i => (hbA i).1) hb'1 hdec
  choose yt hyt using fun l => exists_mvPolynomial_eval_of_mem_adjoin T.toTangentSetting x (G : Set K) hGx (y l)
    (Algebra.subset_adjoin (hyG l))
  have hE1 : ∀ a, x a ∈ frobeniusSpanSet p T.K'.subtype x T.u yt := fun a => by
    show (∑ l, A a l * η (h l)) ∈ _
    apply sum_mem_frobeniusSpanSet; intro l _
    apply mul_mem_frobeniusSpanSet
    · have := map_mem_frobeniusSpanSet (ι := T.K'.subtype) (x := x) (u := T.u) (yt := yt) (p := p) T.opb.1
        ⟨A a l, hOrthonormalFlag.mem a l⟩
      simpa using this
    · exact point_mem_frobeniusSpanSet T.toTangentSetting x y yt hyt (G : Set K) hGx hpres (h l)
        (Algebra.subset_adjoin (hhG l))
  obtain ⟨s', Gk, ε, hε, hGε, hIRC⟩ := exists_vanishesOnRestrictedRelations hI hMonomialsIndep T.toTangentSetting x hx hxA yt hE1 haffx w b hGw
    (fun l => hCLA (hwS l)) (fun i => (hbA i).1) hdec
  set S := (Algebra.adjoin T.B₀ (G : Set K)).toSubring with hSdef
  have hGS : ∀ g ∈ G, g ∈ S := fun g hg => Algebra.subset_adjoin hg
  have hxS' : ∀ a, x a ∈ Subring.closure ((T.K' : Set P) ∪ η '' S) := fun a =>
    Subring.sum_mem _ fun l _ => Subring.mul_mem _ (Subring.subset_closure (Or.inl (hOrthonormalFlag.mem a l)))
      (Subring.subset_closure (Or.inr ⟨h l, hGS _ (hhG l), rfl⟩))
  have hcl : Subring.closure ((T.K' : Set P) ∪ Set.range x) ≤ spanImageSubring T.toTangentSetting S := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨a, rfl⟩)
    · exact closure_le_spanImageSubring T.toTangentSetting S (Subring.subset_closure (Or.inl hz))
    · exact closure_le_spanImageSubring T.toTangentSetting S (hxS' a)
  choose S1 hS1mem hS1 using fun l =>
    exists_finset_subset_of_mem_span_image T.toTangentSetting S (hcl (eval₂_mem_closure_union_range T.toTangentSetting x (Gk l)))
  obtain ⟨M', hr', h', A', hWF', hpre', hS', hspan'⟩ :=
    exists_isOrthonormalFlag_extending hW T.toTangentSetting T.big h (linearIndependent_of_isOrthonormalFlag T.toTangentSetting hOrthonormalFlag) (Finset.univ.biUnion S1)
  set x' : Fin M' → P := fun b => ∑ l, A' b l * η (h' l) with hx'def
  have hh'S : ∀ l, h' l ∈ S := by
    intro l
    by_cases hl : M ≤ (l : ℕ)
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hS' l hl)
      exact hS1mem i _ hi
    · have e : l = Fin.castLE hr' ⟨l, by omega⟩ := Fin.ext rfl
      rw [e, hpre']; exact hGS _ (hhG _)
  set V' := Submodule.span T.K' (Set.range fun a => η (h' a)) with hV'
  have hVV' : V ≤ V' := by
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨Fin.castLE hr' a, by simp only [hpre']⟩
  have hxV : ∀ a, x a ∈ V := fun a => Submodule.sum_mem _ fun l _ => by
    have e : A a l * η (h l) = (⟨A a l, hOrthonormalFlag.mem a l⟩ : T.K') • η (h l) := by
      rw [Subfield.smul_def, smul_eq_mul]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hx' : ∀ b, ‖x' b‖ ≤ 1 := hWF'.le
  have hx'S : ∀ b, x' b ∈ CL := fun b => Subring.sum_mem _ fun l _ =>
    Subring.mul_mem _ (Subring.subset_closure (Or.inl (hWF'.mem b l)))
      (Subring.subset_closure (Or.inr ⟨h' l, rfl⟩))
  have hx'A : ∀ b, x' b ∈ adjoinClosureSubring T.toTangentSetting := fun b => hCLA (hx'S b)
  choose ℓ hℓ hℓ1 using fun a => exists_mvPolynomial_norm_le_of_isOrthonormalFlag T.toTangentSetting hWF' (x a) (hVV' (hxV a))
  have hℓ1' : ∀ a, ‖(ofPolynomial (ℓ a) : TateAlgebra (Fin M') T.K')‖ ≤ 1 := fun a => (hℓ1 a).trans (hx a)
  choose Qh hQh using fun l => exists_mvPolynomial_eval_of_mem_adjoin T.toTangentSetting x (G : Set K) hGx (h' l) (hh'S l)
  have hq : ∀ b, MvPolynomial.eval₂ T.K'.subtype x
      (∑ l, MvPolynomial.C (⟨A' b l, hWF'.mem b l⟩ : T.K') * Qh l) = x' b := fun b => by
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, hQh]; rfl
  choose d hd1 hd using fun b => exists_tateEval_eq_of_memTateAlgebra T.K' x (haffx (x' b) (hx'A b))
  have hG : ∀ l, ∃ L : MvPolynomial (Fin M') T.K', ‖(ofPolynomial L : TateAlgebra (Fin M') T.K')‖ ≤ ε ∧
      MvPolynomial.eval₂ T.K'.subtype x' L = MvPolynomial.eval₂ T.K'.subtype x (Gk l) := fun l => by
    have hz : MvPolynomial.eval₂ T.K'.subtype x (Gk l) ∈ V' := hS1 l V' fun g hg =>
      hspan' g (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hg⟩)
    obtain ⟨L, hL, hLn⟩ := exists_mvPolynomial_norm_le_of_isOrthonormalFlag T.toTangentSetting hWF' _ hz
    exact ⟨L, hLn.trans (hGε l), hL⟩
  have hJ := mem_closedRelationIdeal_of_tateEval_eq_zero hι hx Gk ε hIRC ℓ hℓ hℓ1' _ hq d (fun b => (hd1 b).trans (hx' b)) hd hG
  have haffx' : ∀ z ∈ adjoinClosureSubring T.toTangentSetting, ∃ f : TateAlgebra (Fin M') T.K', ‖f‖ ≤ ‖z‖ ∧
      tateEval T.K'.subtype x' f = z := fun z hz =>
    exists_tateEval_eq_of_memTateAlgebra_comp T.K' hK x' hx' x (fun a => ofPolynomial (ℓ a)) hℓ1' (fun a => by rw [tateEval_ofPolynomial, hℓ]) (haffx z hz)
  have hcl' : ∀ Q : MvPolynomial (Fin M') T.K', MvPolynomial.eval₂ T.K'.subtype x' Q ∈ adjoinClosureSubring T.toTangentSetting :=
    fun Q => hCLA ((Subring.closure_le.2 (by
      rintro z (hz | ⟨b, rfl⟩)
      · exact Subring.subset_closure (Or.inl hz)
      · exact hx'S b)) (eval₂_mem_closure_union_range T.toTangentSetting x' Q))
  obtain ⟨N, hN⟩ := exists_degree_bound_approx_by_relations hTG (coeffField_exists_norm_eq T.toTangentSetting) hι hx' hJ (fun Gp hGp => by
    obtain ⟨f, hf1, hf⟩ := haffx' _ (hcl' Gp)
    exact ⟨f, hf1.trans_lt hGp, hf⟩)
  have cle : ∀ (Q : MvPolynomial (Fin M') T.K') I, ‖Q.coeff I‖ ≤ ‖(ofPolynomial Q : TateAlgebra (Fin M') T.K')‖ :=
    fun Q I => by have := norm_coeff_toSeries_le (ofPolynomial Q) I; rwa [toSeries_ofPolynomial, MvPolynomial.coeff_coe] at this
  have hM'0 : 0 < M' := lt_of_lt_of_le (Nat.succ_pos r) (hr.trans hr')
  refine ⟨⟨M', h', A', hWF'.mem, hWF'.diag, hWF'.tri, ⟨⟨0, hM'0⟩, rfl, ?_⟩, x', fun a => rfl,
      hWF'.le, hWF'.orth, ?_, ?_, N, ?_⟩, hr.trans hr', fun s' => ?_⟩
  · have e1 : (⟨0, hM'0⟩ : Fin M') = Fin.castLE hr' (Fin.castLE hr 0) := Fin.ext rfl
    rw [e1, hpre', hpre, h00]
  · intro z hz
    obtain ⟨f, hf1, hf⟩ := haffx' z hz
    have := memTateAlgebra_tateEval T.K' x' f hf1
    rw [hf] at this
    exact this
  · intro g
    obtain ⟨b0, hb0, hbS, hgbS⟩ := hgen g
    have hG' : ∀ g ∈ (G : Set K), η g ∈ Submodule.span T.K' (Set.range fun l => η (h' l)) :=
      fun g hg => hVV' (hspanG g hg)
    obtain ⟨Q1, hQ1⟩ := exists_mvPolynomial_eval_of_mem_adjoin T.toTangentSetting (fun l => η (h' l)) (G : Set K) hG' b0 hbS
    obtain ⟨Q2, hQ2⟩ := exists_mvPolynomial_eval_of_mem_adjoin T.toTangentSetting (fun l => η (h' l)) (G : Set K) hG' (g * b0) hgbS
    refine ⟨b0, hb0, ?_, ?_⟩
    · rw [← hQ1]; exact eval₂_mem_closure_union_range T.toTangentSetting _ Q1
    · rw [← hQ2]; exact eval₂_mem_closure_union_range T.toTangentSetting _ Q2
  · intro Gp hGp hGp1
    obtain ⟨Gf, hGf⟩ := exists_map_subtype_eq_of_coeff_mem T.K' Gp fun I => (hGp I).1
    have hGf1 : ‖(ofPolynomial Gf : TateAlgebra (Fin M') T.K')‖ ≤ 1 := by
      rw [norm_eq_supNorm_toSeries, toSeries_ofPolynomial]
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => ?_
      rw [MvPolynomial.coeff_coe]
      have := (hGp I).2
      rw [← hGf, MvPolynomial.coeff_map] at this
      exact this
    have hev : MvPolynomial.eval₂ T.K'.subtype x' Gf = MvPolynomial.eval x' Gp := by
      rw [← hGf, MvPolynomial.eval_map]
    obtain ⟨r0, Rr, H, hRH, hdeg, hlt⟩ := hN Gf hGf1 (by rw [hev]; exact hGp1)
    refine ⟨r0, fun s => MvPolynomial.map T.K'.subtype (Rr s),
      fun s => MvPolynomial.map T.K'.subtype (H s), fun s I => ⟨?_, ?_, ?_, ?_⟩, fun s => ⟨?_, ?_⟩,
      fun I => ?_⟩
    · rw [MvPolynomial.coeff_map]; exact (MvPolynomial.coeff I (Rr s)).2
    · rw [MvPolynomial.coeff_map]; exact (cle _ I).trans (hRH s).1
    · rw [MvPolynomial.coeff_map]; exact (MvPolynomial.coeff I (H s)).2
    · rw [MvPolynomial.coeff_map]; exact (cle _ I).trans (hRH s).2
    · exact (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (hdeg s).1
    · rw [MvPolynomial.eval_map]; exact (hdeg s).2
    · have e : Gp - ∑ s, MvPolynomial.map T.K'.subtype (H s) * MvPolynomial.map T.K'.subtype (Rr s) =
          MvPolynomial.map T.K'.subtype (Gf - ∑ s, H s * Rr s) := by
        rw [← hGf]; simp only [map_sub, map_sum, map_mul]
      rw [e, MvPolynomial.coeff_map]
      exact (cle _ I).trans_lt hlt
  · have e1 : Fin.castLE (hr.trans hr') s' = Fin.castLE hr' (Fin.castLE hr s') := Fin.ext rfl
    show h' _ = _
    rw [e1, hpre', hpre]

end Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
