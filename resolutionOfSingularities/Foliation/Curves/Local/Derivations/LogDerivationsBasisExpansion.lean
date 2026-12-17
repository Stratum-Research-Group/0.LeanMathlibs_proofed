import Foliation.Curves.Local.Derivations.BasisDerivationsPreserveChartRing

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T}

theorem finsetSum_derivation_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (a : T.stageField F T.numBlocks) : (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

variable (H : c.DerivationLatticeBasisHypotheses)
include H

noncomputable def DerivationLatticeBasisHypotheses.derivationBasisScale (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : T.stageField F T.numBlocks :=
  if e.isLeft then ⟨c.coord e, H.coord_mem e⟩ else 1

theorem DerivationLatticeBasisHypotheses.derivationBasisScale_ne_zero (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : H.derivationBasisScale e ≠ 0 := by
  unfold derivationBasisScale
  split_ifs with h
  · rcases e with i | j | p
    · intro h0; exact c.xp_ne_zero H.isStandardFramedSetup.2 H.isChart.isBaseChart i (congrArg Subtype.val h0)
    · simp at h
    · simp at h
  · exact one_ne_zero

theorem DerivationLatticeBasisHypotheses.sum_smul_basisDerivation_apply_coord (g : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks) (e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    (∑ e, g e • c.basisDerivation e) ⟨c.coord e', H.coord_mem e'⟩ = g e' * H.derivationBasisScale e' := by
  classical
  rw [finsetSum_derivation_apply, Finset.sum_eq_single e']
  · rw [Derivation.smul_apply, smul_eq_mul]
    congr 1
    apply Subtype.ext
    rw [H.basisDerivation_apply_coord, if_pos rfl]
    unfold derivationBasisScale; split_ifs <;> rfl
  · intro e _ he
    rw [Derivation.smul_apply, smul_eq_mul]
    have : c.basisDerivation e ⟨c.coord e', H.coord_mem e'⟩ = 0 := by
      apply Subtype.ext; rw [H.basisDerivation_apply_coord, if_neg he]; rfl
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ e') h

theorem DerivationLatticeBasisHypotheses.eq_sum_smul_basisDerivation (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    θ = ∑ e, (θ ⟨c.coord e, H.coord_mem e⟩ / H.derivationBasisScale e) • c.basisDerivation e := by
  refine H.derivation_ext_coord _ _ fun e' => ?_
  rw [H.sum_smul_basisDerivation_apply_coord, div_mul_cancel₀ _ (H.derivationBasisScale_ne_zero e')]

theorem DerivationLatticeBasisHypotheses.coord_mem_R (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.coord e ∈ c.stageRing T.numBlocks := by
  rcases e with i | j | p
  · exact c.xp_mem_R i _
  · exact c.kap_subset_R _ (t_mem_kap H.isChart j)
  · exact c.u_mem_R p p.1.isLt

theorem DerivationLatticeBasisHypotheses.sum_smul_basisDerivation_mem_Lam (g : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks)
    (hg : ∀ e, (g e : Ω) ∈ c.stageRing T.numBlocks) : ∑ e, g e • c.basisDerivation e ∈ c.logDerivations := by
  classical
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · rw [finsetSum_derivation_apply]
    push_cast
    refine Subalgebra.sum_mem _ fun e _ => ?_
    change ((g e * c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ _
    push_cast
    exact Subalgebra.mul_mem _ (hg e) (H.basisDerivation_mem_R e s hs)
  · have : s = ⟨c.coord (Sum.inl i), H.coord_mem _⟩ := Subtype.ext hs
    refine ⟨g (Sum.inl i), hg _, ?_⟩
    rw [this, H.sum_smul_basisDerivation_apply_coord]
    unfold derivationBasisScale
    simp only [Sum.isLeft_inl, if_true]
    push_cast
    rw [mul_comm]; rfl

end TowerChart

end Foliation.Curves.Local.Derivations
