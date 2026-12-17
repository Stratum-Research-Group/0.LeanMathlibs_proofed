import Foliation.AllRanks.Global.Stages.GaloisTwistIntoLocalRingStatement
import Foliation.AllRanks.Global.Stages.RingCoreFromTwist
import Foliation.AllRanks.Global.Stages.ZigzagNextFromRingCore

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification

universe u

private theorem subalgebra_le_rootChart {k E : Type u} [Field k] [Field E] [Algebra k E]
    (B : Subalgebra k E) (J : Set E) (ph s : E) : B ≤ rootChart B J ph s := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) := Algebra.subset_adjoin (Or.inl hx)
  refine Algebra.mem_inf.2 ⟨?_, ?_⟩
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (R := Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) (x := ⟨x, hx'⟩)
  · exact IntermediateField.subset_adjoin k _ (Or.inl hx)

private theorem le_awayE_self {k E : Type u} [Field k] [Field E] [Algebra k E] (B : Subalgebra k E) (g : E) :
    B ≤ awayE B g := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

private theorem fibreProductNormalization_mono {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (σ : E ≃ₐ[K] E) {B1 B2 D1 D2 : Subalgebra k E} (h1 : B1 ≤ D1) (h2 : B2 ≤ D2) :
    fibreProductNormalization K B1 B2 σ ≤ fibreProductNormalization K D1 D2 σ := by
  have hA : Algebra.adjoin k ((B1 : Set E) ∪ autImage K σ B2) ≤ Algebra.adjoin k ((D1 : Set E) ∪ autImage K σ D2) := by
    apply Algebra.adjoin_mono
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Or.inl (h1 hx)
    · exact Or.inr ⟨y, h2 hy, rfl⟩
  intro x hx
  rw [fibreProductNormalization, mem_normE_iff] at hx ⊢
  refine ⟨?_, IntermediateField.adjoin.mono k _ _ (fun y hy => hA hy) hx.2⟩
  obtain ⟨p, hpm, hp⟩ := hx.1
  refine ⟨p.map (Subalgebra.inclusion hA).toRingHom, hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem piecesJoinOverFibreProductRingLevel_of_galoisTwistIntoLocalRingExists (hT : GaloisTwistIntoLocalRingExists.{u}) (k E : Type u) [Field k] [Field E] [Algebra k E] :
    PiecesJoinOverFibreProductRingLevel k E := by
  intro _hk hk0 hE K hKE σ C C' hC hC' hCK _hC'K B'' Q'' hQ'' hFB hB''n hEtB hEtB' jC jC' g g' ph t ph' t' e he
    hgC hg0 hgC' hg0' hjC hjC' hph hph0 ht hph' hph0' ht' hglue Nc Nc' hNc hNc' P'' hP'' hPQ
  haveI := hk0
  have hF0n : IsNormalDomE (fibreProductNormalization K C C' σ) := isNormalDomE_fibreProductNormalization K σ hC.1 hC'.1
  have hCNc : C ≤ Nc := by
    rw [hNc]; exact le_trans (le_awayE_self C g) (subalgebra_le_rootChart _ _ _ _)
  have hC'Nc' : C' ≤ Nc' := by
    rw [hNc']; exact le_trans (le_awayE_self C' g') (subalgebra_le_rootChart _ _ _ _)
  obtain ⟨τ, hτ, Lo, mLo, hmLo, hNnLo, hPLo, hunit, hic, hBLo⟩ :=
    hT hk0 hE K hKE C (fibreProductNormalization K C C' σ) (fibreProductNormalization K Nc Nc' σ) B'' hCK (le_fibreProductNormalization K C C' σ) hF0n
      (fibreProductNormalization_mono K σ hCNc hC'Nc') hFB hB''n.1 Q'' P'' hQ'' hP'' hEtB hPQ
  exact piecesJoinOverFibreProductRingLevel_of_twist hE K σ C C' hC hC' B'' Q'' hQ'' hFB hB''n hEtB hEtB' jC jC' g g' ph t ph' t' e he
    hgC hg0 hgC' hg0' hjC hjC' hph hph0 ht hph' hph0' ht' hglue Nc Nc' hNc hNc' P'' hP'' τ hτ Lo mLo hmLo
    hNnLo hPLo hunit hic hBLo

theorem zigzagNextStage_of_galoisTwistIntoLocalRingExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hT : GaloisTwistIntoLocalRingExists.{u}) (hBC : BaseChangeMoveTransformsJoin.{u}) (hRes : RestrictionMoveTransformsJoin.{u}) : ZigzagNextStage Good :=
  zigzagNextStage_of_piecesJoinOverFibreProductRingLevel Good (piecesJoinOverFibreProductRingLevel_of_galoisTwistIntoLocalRingExists hT k E) hBC hRes

end Foliation.AllRanks.Global.Stages

end
