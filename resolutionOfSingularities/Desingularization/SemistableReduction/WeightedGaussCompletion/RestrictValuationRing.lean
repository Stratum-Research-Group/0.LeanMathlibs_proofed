import Desingularization.SemistableReduction.WeightedGaussCompletion.LiftOfImageFixingIsometry
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
  {σ : (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot ≃+* (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot}
  (hσ : IsImageFixingIsometry (simpleRootSetup Z θ g hm hg1 hg0 hgd) σ) (τ : K1 →+* K1)
  (hτ : ∀ c, subfieldEmbedding Z K1 (τ c) = σ (subfieldToAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c))

include hσ hτ

theorem norm_map_eq_norm (c : K1) : ‖τ c‖ = ‖c‖ := by
  have : ‖subfieldEmbedding Z K1 (τ c)‖ = ‖subfieldEmbedding Z K1 c‖ := by rw [hτ, hσ.iso]; rfl
  exact this

theorem norm_map_sub_lt_one (c : K1) (hc : ‖c‖ ≤ 1) : ‖τ c - c‖ < 1 := by
  have h := hσ.kres (subfieldToAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c) (subfieldEmbedding_mem_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c) hc
  have : ‖subfieldEmbedding Z K1 (τ c - c)‖ < 1 := by rw [map_sub, hτ]; exact h
  exact this

noncomputable def restrictValuationRing : normValuationSubring K1 →+* normValuationSubring K1 where
  toFun x := ⟨τ x, mem_normValuationSubring_iff.2 (by rw [norm_map_eq_norm Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ]; exact mem_normValuationSubring_iff.1 x.2)⟩
  map_one' := Subtype.ext (map_one τ)
  map_mul' a b := Subtype.ext (map_mul τ _ _)
  map_zero' := Subtype.ext (map_zero τ)
  map_add' a b := Subtype.ext (map_add τ _ _)

theorem residue_comp_restrictValuationRing : (IsLocalRing.residue (normValuationSubring K1)).comp (restrictValuationRing Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ) =
    IsLocalRing.residue (normValuationSubring K1) := by
  ext x
  simp only [RingHom.comp_apply]
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]
  exact norm_map_sub_lt_one Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ x (mem_normValuationSubring_iff.1 x.2)

end ResidueFieldFrameSetup

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
  {σ : (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot ≃+* (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot}
  (hσ : IsImageFixingIsometry (simpleRootSetup Z θ g hm hg1 hg0 hgd) σ) (τ : K1 →+* K1)
  (hτ : ∀ c, subfieldEmbedding Z K1 (τ c) = σ (subfieldToAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c))

include hσ hτ

theorem map_mem_relations (G : MvPolynomial (Fin Z.F.m) K1) (hG : G ∈ relations Z K1) :
    MvPolynomial.map τ G ∈ relations Z K1 := by
  have hhH : ∀ l, Z.h l ∈ (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot := fun l =>
    (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositum_le_compositumClosureAdjoinRoot ((simpleRootSetup Z θ g hm hg1 hg0 hgd).imageSubfield_le_compositum (Z.h_mem l))
  let hH : Fin Z.F.m → (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot := fun l => ⟨Z.h l, hhH l⟩
  let ψ := subfieldToAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1
  have e1 : MvPolynomial.eval₂ (subfieldEmbedding Z K1) Z.h G =
      (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot.subtype (MvPolynomial.eval₂ ψ hH G) := by
    rw [MvPolynomial.hom_eval₂]; rfl
  have h0 : MvPolynomial.eval₂ ψ hH G = 0 := by
    apply Subtype.val_injective
    have := hG.2
    change MvPolynomial.eval₂ (subfieldEmbedding Z K1) Z.h G = 0 at this
    rw [e1] at this; simpa using this
  refine ⟨(totalDegree_map_le τ G).trans hG.1, ?_⟩
  change MvPolynomial.eval₂ (subfieldEmbedding Z K1) Z.h (MvPolynomial.map τ G) = 0
  rw [MvPolynomial.eval₂_map]
  have e2 : MvPolynomial.eval₂ ((subfieldEmbedding Z K1).comp τ) Z.h G =
      ((simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot.subtype.comp σ.toRingHom) (MvPolynomial.eval₂ ψ hH G) := by
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c; exact hτ c
    · funext l
      change Z.h l = ((σ (hH l) : (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot) : KK)
      rw [hσ.lfix (hH l) (Z.h_mem l)]
  rw [e2, h0, map_zero]

theorem map_mem_span_relations (Q : MvPolynomial (Fin Z.F.m) K1) (hQ : Q ∈ Submodule.span K1 (relations Z K1)) :
    MvPolynomial.map τ Q ∈ Submodule.span K1 (relations Z K1) := by
  induction hQ using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (map_mem_relations Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ x hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul_eq]; exact Submodule.smul_mem _ _ hx

theorem linearSubst_mem_initialReductions {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsLowerTriangularWithDiagIn K1 (fun a => Z.F.M a a) M')
    (A1 : Matrix (Fin Z.F.m) (Fin Z.F.m) (normValuationSubring K1))
    (hAM : A1.map (normValuationSubring K1).subtype * frameMatrix hM' = (frameMatrix hM').map τ) :
    ∀ Gb ∈ initialReductions (frameMatrix hM') (relations Z K1), linearSubst (A1.map (IsLocalRing.residue (normValuationSubring K1))) Gb ∈ initialReductions (frameMatrix hM') (relations Z K1) := by
  intro Gb hGb
  obtain ⟨G, hG, hRed⟩ := hGb
  obtain ⟨Gt, hGt, rfl⟩ := exists_integral_lift_of_reduction hRed
  set τO := restrictValuationRing Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ
  set Gt' := MvPolynomial.map τO Gt
  have hsubO : (normValuationSubring K1).subtype.comp τO = τ.comp (normValuationSubring K1).subtype := by ext; rfl
  have hGτ : MvPolynomial.map τ G = MvPolynomial.map (normValuationSubring K1).subtype Gt' := by
    rw [← hGt, MvPolynomial.map_map, MvPolynomial.map_map, hsubO]
  refine ⟨linearSubst (A1.map (normValuationSubring K1).subtype) (MvPolynomial.map τ G), ?_, ?_⟩
  · rw [linearSubst_linearSubst, hAM, ← map_linearSubst]
    exact map_mem_span_relations Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ _ hG
  · rw [hGτ, ← map_linearSubst]
    have h2 : MvPolynomial.map (IsLocalRing.residue (normValuationSubring K1)) (linearSubst A1 Gt') =
        linearSubst (A1.map (IsLocalRing.residue (normValuationSubring K1))) (MvPolynomial.map (IsLocalRing.residue (normValuationSubring K1)) Gt) := by
      rw [map_linearSubst, MvPolynomial.map_map, residue_comp_restrictValuationRing]
    rw [← h2]; exact reduction_of_map_subtype_eq rfl

end ResidueFieldFrameSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
