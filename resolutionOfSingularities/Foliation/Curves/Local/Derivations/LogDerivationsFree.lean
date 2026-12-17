import Foliation.Curves.Local.Derivations.LogDerivationRestriction

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

open TowerChart in

theorem chartDerivationLatticeBasis (hs : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hL7 : ChartRingsRegularHenselisation K F) (hE2e : HenselizationInUnionAbsorbs K)
    (hE2f : DerivationPreservesHenselizationIn K) (hDE : Algebra.DerivationExtendsUniquelyAlgebraic.{u, u, u, u}) : ChartDerivationLatticeBasis K F := by
  classical
  intro T hT c hc
  have H : c.DerivationLatticeBasisHypotheses := ⟨hs, hL1, hL7, hE2e, hE2f, hDE, hT, hc⟩
  haveI := hs.1.1
  refine ⟨H.existsUnique_isBasisDerivation, H.basisDerivation_mem_Lam, ?_, fun g hg => H.sum_smul_basisDerivation_mem_Lam g hg, ?_, ?_, ?_, ?_⟩
  ·
    intro θ hθ
    choose gi hgiR hgi using fun i => hθ.2 i ⟨c.monomial i, H.coord_mem (Sum.inl i)⟩ rfl
    let g : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks :=
      Sum.elim (fun i => ⟨gi i, H.mem_towerTopField_of_mem_R _ (hgiR i)⟩) (fun x => θ ⟨c.coord (Sum.inr x), H.coord_mem _⟩)
    refine ⟨g, fun e => ?_, H.derivation_ext_coord _ _ fun e' => ?_⟩
    · rcases e with i | x
      · exact hgiR i
      · exact hθ.1 _ (H.coord_mem_R _)
    · rw [H.sum_smul_basisDerivation_apply_coord]
      rcases e' with i | x
      · apply Subtype.ext
        change (θ ⟨c.monomial i, _⟩ : Ω) = gi i * (H.derivationBasisScale (Sum.inl i) : Ω)
        rw [hgi i, mul_comm]
        unfold TowerChart.DerivationLatticeBasisHypotheses.derivationBasisScale
        simp only [Sum.isLeft_inl, ↓reduceIte]
        rfl
      · show θ ⟨c.coord (Sum.inr x), _⟩ = g (Sum.inr x) * H.derivationBasisScale (Sum.inr x)
        unfold TowerChart.DerivationLatticeBasisHypotheses.derivationBasisScale
        rw [if_neg (by simp), mul_one]; rfl
  ·
    rw [Fintype.linearIndependent_iff]
    intro g hg e
    have := congrArg (fun D : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks) => D ⟨c.coord e, H.coord_mem e⟩) hg
    rw [H.sum_smul_basisDerivation_apply_coord, Derivation.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right (H.derivationBasisScale_ne_zero e)
  ·
    rw [eq_top_iff]
    intro θ _
    rw [H.eq_sum_smul_basisDerivation θ]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  ·
    intro θ θ' h
    exact H.derivation_ext_coord _ _ fun e => h _ (H.coord_mem_R e)
  ·
    intro V hV
    choose gi hgiR hgi using fun i => hV i ⟨c.monomial i, c.xp_mem_R i _⟩ rfl
    let gV : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks :=
      Sum.elim (fun i => ⟨gi i, H.mem_towerTopField_of_mem_R _ (hgiR i)⟩)
        (fun x => ⟨(V ⟨c.coord (Sum.inr x), H.coord_mem_R _⟩ : Ω), H.mem_towerTopField_of_mem_R _ (V _).2⟩)
    have hgV : ∀ e, (gV e : Ω) ∈ c.stageRing T.numBlocks := by
      rintro (i | x)
      · exact hgiR i
      · exact (V _).2
    set θ := ∑ e, gV e • c.basisDerivation e with hθdef
    have hθL := H.sum_smul_basisDerivation_mem_Lam gV hgV
    have hcoord : ∀ e, (θ ⟨c.coord e, H.coord_mem e⟩ : Ω) = (V ⟨c.coord e, H.coord_mem_R e⟩ : Ω) := by
      intro e
      rw [hθdef, H.sum_smul_basisDerivation_apply_coord]
      rcases e with i | x
      · change ((gi i : Ω) * (H.derivationBasisScale (Sum.inl i) : Ω)) = (V ⟨c.monomial i, _⟩ : Ω)
        rw [hgi i, mul_comm]
        unfold TowerChart.DerivationLatticeBasisHypotheses.derivationBasisScale
        simp only [Sum.isLeft_inl, ↓reduceIte]
        rfl
      · show ((gV (Sum.inr x) * H.derivationBasisScale (Sum.inr x) : T.stageField F T.numBlocks) : Ω) = _
        unfold TowerChart.DerivationLatticeBasisHypotheses.derivationBasisScale
        rw [if_neg (by simp), mul_one]; rfl

    let Dκ : Derivation k c.residueField Ω :=
      { toFun := fun a => (θ ⟨a, H.kap_le_towerTopField a.2⟩ : Ω) - (V ⟨a, c.kap_subset_R _ a.2⟩ : Ω)
        map_add' := fun a b => by
          have h1 : (⟨(a + b : c.residueField), H.kap_le_towerTopField (a + b).2⟩ : T.stageField F T.numBlocks) =
            ⟨a, H.kap_le_towerTopField a.2⟩ + ⟨b, H.kap_le_towerTopField b.2⟩ := rfl
          have h2 : (⟨(a + b : c.residueField), c.kap_subset_R _ (a + b).2⟩ : c.stageRing T.numBlocks) =
            ⟨a, c.kap_subset_R _ a.2⟩ + ⟨b, c.kap_subset_R _ b.2⟩ := rfl
          simp only [h1, h2, map_add]
          push_cast; ring
        map_smul' := fun r a => by
          have h1 : (⟨(r • a : c.residueField), H.kap_le_towerTopField (r • a).2⟩ : T.stageField F T.numBlocks) = r • ⟨a, H.kap_le_towerTopField a.2⟩ := rfl
          have h2 : (⟨(r • a : c.residueField), c.kap_subset_R _ (r • a).2⟩ : c.stageRing T.numBlocks) =
            r • ⟨a, c.kap_subset_R _ a.2⟩ := rfl
          rw [h1, h2, Derivation.map_smul, Derivation.map_smul, RingHom.id_apply, smul_sub]; rfl
        map_one_eq_zero' := by
          change (θ ⟨1, H.kap_le_towerTopField c.residueField.one_mem⟩ : Ω) - (V ⟨1, c.kap_subset_R _ c.residueField.one_mem⟩ : Ω) = 0
          have h1 : (⟨1, H.kap_le_towerTopField c.residueField.one_mem⟩ : T.stageField F T.numBlocks) = 1 := rfl
          have h2 : (⟨1, c.kap_subset_R _ c.residueField.one_mem⟩ : c.stageRing T.numBlocks) = 1 := rfl
          rw [h1, h2, Derivation.map_one_eq_zero, Derivation.map_one_eq_zero]; simp
        leibniz' := fun a b => by
          change (θ ⟨(a * b : c.residueField), _⟩ : Ω) - (V ⟨(a * b : c.residueField), _⟩ : Ω) =
            a • ((θ ⟨b, _⟩ : Ω) - (V ⟨b, _⟩ : Ω)) + b • ((θ ⟨a, _⟩ : Ω) - (V ⟨a, _⟩ : Ω))
          have h1 : (⟨(a * b : c.residueField), H.kap_le_towerTopField (a * b).2⟩ : T.stageField F T.numBlocks) =
            ⟨a, H.kap_le_towerTopField a.2⟩ * ⟨b, H.kap_le_towerTopField b.2⟩ := rfl
          have h2 : (⟨(a * b : c.residueField), c.kap_subset_R _ (a * b).2⟩ : c.stageRing T.numBlocks) =
            ⟨a, c.kap_subset_R _ a.2⟩ * ⟨b, c.kap_subset_R _ b.2⟩ := rfl
          rw [h1, h2, Derivation.leibniz, Derivation.leibniz]
          simp only [smul_eq_mul, Algebra.smul_def]
          push_cast
          simp only [IntermediateField.algebraMap_apply]
          ring }
    have hkap : ∀ a (ha : a ∈ c.residueField), (θ ⟨a, H.kap_le_towerTopField ha⟩ : Ω) = (V ⟨a, c.kap_subset_R _ ha⟩ : Ω) := by
      intro a ha
      set F0 := IntermediateField.adjoin k (Set.range F.residueCoord)
      have hF0 : F0 ≤ derivationKernelField Dκ := by
        refine adjoin_le_derivationKernelField _ ?_
        rintro _ ⟨j, rfl⟩
        refine ⟨TowerChart.t_mem_kap hc j, ?_⟩
        change (θ ⟨F.residueCoord j, _⟩ : Ω) - (V ⟨F.residueCoord j, _⟩ : Ω) = 0
        rw [sub_eq_zero]; exact hcoord (Sum.inr (Sum.inl j))
      have hint : IsIntegral F0 a := (mem_relAlgClosure_iff F0 a).1 (hc.isBaseChart.residueField_le ha)
      obtain ⟨_, h0⟩ := mem_derivationKernelField_of_isIntegral Dκ hF0 ha hint
      exact sub_eq_zero.mp h0

    let δ : c.stageRing T.numBlocks → c.stageRing T.numBlocks := fun r =>
      ⟨(θ ⟨r, H.mem_towerTopField_of_mem_R _ r.2⟩ : Ω) - (V r : Ω), Subalgebra.sub_mem _ (hθL.1 _ r.2) (V r).2⟩
    have hδadd : ∀ a b, δ (a + b) = δ a + δ b := by
      intro a b; apply Subtype.ext
      have h1 : (⟨((a + b : c.stageRing T.numBlocks) : Ω), H.mem_towerTopField_of_mem_R _ (a + b).2⟩ : T.stageField F T.numBlocks) =
        ⟨a, H.mem_towerTopField_of_mem_R _ a.2⟩ + ⟨b, H.mem_towerTopField_of_mem_R _ b.2⟩ := rfl
      simp only [δ, h1, map_add]; push_cast; ring
    have hδmul : ∀ a b, δ (a * b) = a * δ b + b * δ a := by
      intro a b; apply Subtype.ext
      have h1 : (⟨((a * b : c.stageRing T.numBlocks) : Ω), H.mem_towerTopField_of_mem_R _ (a * b).2⟩ : T.stageField F T.numBlocks) =
        ⟨a, H.mem_towerTopField_of_mem_R _ a.2⟩ * ⟨b, H.mem_towerTopField_of_mem_R _ b.2⟩ := rfl
      simp only [δ, h1, Derivation.leibniz, smul_eq_mul]; push_cast; ring
    have hδS : ∀ Q, δ (TowerChart.polyEvalInChartRing H.powerSeriesEmbeddingHypotheses Q) = 0 := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a =>
        apply Subtype.ext
        change (θ ⟨MvPolynomial.aeval c.coords (MvPolynomial.C a), _⟩ : Ω) -
          (V (TowerChart.polyEvalInChartRing H.powerSeriesEmbeddingHypotheses (MvPolynomial.C a)) : Ω) = 0
        have e1 : (TowerChart.polyEvalInChartRing H.powerSeriesEmbeddingHypotheses (MvPolynomial.C a)) = ⟨a, c.kap_subset_R _ a.2⟩ :=
          Subtype.ext (TowerChart.polyEvalInChartRing_C H.powerSeriesEmbeddingHypotheses a)
        have e2 : (⟨MvPolynomial.aeval c.coords (MvPolynomial.C a), H.mem_towerTopField_of_mem_R _ (TowerChart.polyEvalInChartRing H.powerSeriesEmbeddingHypotheses _).2⟩ :
          T.stageField F T.numBlocks) = ⟨a, H.kap_le_towerTopField a.2⟩ := Subtype.ext (TowerChart.polyEvalInChartRing_C H.powerSeriesEmbeddingHypotheses a)
        rw [e2, e1, sub_eq_zero]; exact hkap a a.2
      | add p q hp hq => rw [TowerChart.polyEvalInChartRing_add, hδadd, hp, hq, add_zero]
      | mul_X p e hp =>
        rw [TowerChart.polyEvalInChartRing_mul, TowerChart.polyEvalInChartRing_X, hδmul, hp, mul_zero, add_zero]
        have : δ (TowerChart.regularParameter e) = 0 := by
          apply Subtype.ext
          rcases e with i | q
          · change (θ ⟨c.coord (Sum.inl i), _⟩ : Ω) - (V ⟨c.coord (Sum.inl i), _⟩ : Ω) = 0
            rw [sub_eq_zero]; exact hcoord (Sum.inl i)
          · change (θ ⟨c.coord (Sum.inr (Sum.inr q)), _⟩ : Ω) -
              (V ⟨c.coord (Sum.inr (Sum.inr q)), _⟩ : Ω) = 0
            rw [sub_eq_zero]; exact hcoord (Sum.inr (Sum.inr q))
        rw [this, mul_zero]
    have hδ := H.eq_zero_of_leibniz_of_polyEvalInChartRing_eq_zero δ hδadd hδmul hδS
    refine ⟨θ, hθL, fun s s' hss' => ?_⟩
    have := congrArg Subtype.val (hδ s')
    have hs' : s = ⟨s', H.mem_towerTopField_of_mem_R _ s'.2⟩ := Subtype.ext hss'
    rw [hs']
    exact sub_eq_zero.mp this

end Foliation.Curves.Local.Derivations
