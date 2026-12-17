import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.CohomologyMap
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace CompletionRamification
variable (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
  {σ : (mkScalar Z θ g hm hg1 hg0 hgd).subgroup ≃+* (mkScalar Z θ g hm hg1 hg0 hgd).subgroup}
  (hσ : GaloisData (mkScalar Z θ g hm hg1 hg0 hgd) σ) (τ : K1 →+* K1)
  (hτ : ∀ c, forwardMap Z K1 (τ c) = σ (backwardMap Z θ g hm hg1 hg0 hgd K1 hK1 c))

include hσ hτ

theorem norm_automorphism (c : K1) : ‖τ c‖ = ‖c‖ := by
  have : ‖forwardMap Z K1 (τ c)‖ = ‖forwardMap Z K1 c‖ := by rw [hτ, hσ.iso]; rfl
  exact this

theorem automorphism_residue (c : K1) (hc : ‖c‖ ≤ 1) : ‖τ c - c‖ < 1 := by
  have h := hσ.kres (backwardMap Z θ g hm hg1 hg0 hgd K1 hK1 c) (map_mem Z θ g hm hg1 hg0 hgd K1 hK1 c) hc
  have : ‖forwardMap Z K1 (τ c - c)‖ < 1 := by rw [map_sub, hτ]; exact h
  exact this

noncomputable def integerAutomorphism : extensionIntegers K1 →+* extensionIntegers K1 where
  toFun x := ⟨τ x, Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension.mem_integers.2 (by rw [norm_automorphism Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ]; exact Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension.mem_integers.1 x.2)⟩
  map_one' := Subtype.ext (map_one τ)
  map_mul' a b := Subtype.ext (map_mul τ _ _)
  map_zero' := Subtype.ext (map_zero τ)
  map_add' a b := Subtype.ext (map_add τ _ _)

theorem residue_automorphism_integers : (IsLocalRing.residue (extensionIntegers K1)).comp (integerAutomorphism Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ) =
    IsLocalRing.residue (extensionIntegers K1) := by
  ext x
  simp only [RingHom.comp_apply]
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]
  exact automorphism_residue Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ x (Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension.mem_integers.1 x.2)

end CompletionRamification

namespace CompletionRamification
variable (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
  {σ : (mkScalar Z θ g hm hg1 hg0 hgd).subgroup ≃+* (mkScalar Z θ g hm hg1 hg0 hgd).subgroup}
  (hσ : GaloisData (mkScalar Z θ g hm hg1 hg0 hgd) σ) (τ : K1 →+* K1)
  (hτ : ∀ c, forwardMap Z K1 (τ c) = σ (backwardMap Z θ g hm hg1 hg0 hgd K1 hK1 c))

include hσ hτ

theorem ideal_stable (G : MvPolynomial (Fin Z.F.m) K1) (hG : G ∈ ideal Z K1) :
    MvPolynomial.map τ G ∈ ideal Z K1 := by
  have hhH : ∀ l, Z.h l ∈ (mkScalar Z θ g hm hg1 hg0 hgd).subgroup := fun l =>
    (mkScalar Z θ g hm hg1 hg0 hgd).extension_le_ambient ((mkScalar Z θ g hm hg1 hg0 hgd).lower_le_extension (Z.h_mem l))
  let hH : Fin Z.F.m → (mkScalar Z θ g hm hg1 hg0 hgd).subgroup := fun l => ⟨Z.h l, hhH l⟩
  let ψ := backwardMap Z θ g hm hg1 hg0 hgd K1 hK1
  have e1 : MvPolynomial.eval₂ (forwardMap Z K1) Z.h G =
      (mkScalar Z θ g hm hg1 hg0 hgd).subgroup.subtype (MvPolynomial.eval₂ ψ hH G) := by
    rw [MvPolynomial.hom_eval₂]; rfl
  have h0 : MvPolynomial.eval₂ ψ hH G = 0 := by
    apply Subtype.val_injective
    have := hG.2
    change MvPolynomial.eval₂ (forwardMap Z K1) Z.h G = 0 at this
    rw [e1] at this; simpa using this
  refine ⟨(totalDegree_map_le τ G).trans hG.1, ?_⟩
  change MvPolynomial.eval₂ (forwardMap Z K1) Z.h (MvPolynomial.map τ G) = 0
  rw [MvPolynomial.eval₂_map]
  have e2 : MvPolynomial.eval₂ ((forwardMap Z K1).comp τ) Z.h G =
      ((mkScalar Z θ g hm hg1 hg0 hgd).subgroup.subtype.comp σ.toRingHom) (MvPolynomial.eval₂ ψ hH G) := by
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c; exact hτ c
    · funext l
      change Z.h l = ((σ (hH l) : (mkScalar Z θ g hm hg1 hg0 hgd).subgroup) : KK)
      rw [hσ.lfix (hH l) (Z.h_mem l)]
  rw [e2, h0, map_zero]

theorem span_stable (Q : MvPolynomial (Fin Z.F.m) K1) (hQ : Q ∈ Submodule.span K1 (ideal Z K1)) :
    MvPolynomial.map τ Q ∈ Submodule.span K1 (ideal Z K1) := by
  induction hQ using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (ideal_stable Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ x hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul_ring]; exact Submodule.smul_mem _ _ hx

theorem reduction_stable {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsFramedIn K1 (fun a => Z.F.M a a) M')
    (A1 : Matrix (Fin Z.F.m) (Fin Z.F.m) (extensionIntegers K1))
    (hAM : A1.map (extensionIntegers K1).subtype * submodule hM' = (submodule hM').map τ) :
    ∀ Gb ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction (submodule hM') (ideal Z K1), substitution (A1.map (IsLocalRing.residue (extensionIntegers K1))) Gb ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction (submodule hM') (ideal Z K1) := by
  intro Gb hGb
  obtain ⟨G, hG, hRed⟩ := hGb
  obtain ⟨Gt, hGt, rfl⟩ := reduction_iff hRed
  set τO := integerAutomorphism Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ
  set Gt' := MvPolynomial.map τO Gt
  have hsubO : (extensionIntegers K1).subtype.comp τO = τ.comp (extensionIntegers K1).subtype := by ext; rfl
  have hGτ : MvPolynomial.map τ G = MvPolynomial.map (extensionIntegers K1).subtype Gt' := by
    rw [← hGt, MvPolynomial.map_map, MvPolynomial.map_map, hsubO]
  refine ⟨substitution (A1.map (extensionIntegers K1).subtype) (MvPolynomial.map τ G), ?_, ?_⟩
  · rw [substitution_comp, hAM, ← map_substitution]
    exact span_stable Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ _ hG
  · rw [hGτ, ← map_substitution]
    have h2 : MvPolynomial.map (IsLocalRing.residue (extensionIntegers K1)) (substitution A1 Gt') =
        substitution (A1.map (IsLocalRing.residue (extensionIntegers K1))) (MvPolynomial.map (IsLocalRing.residue (extensionIntegers K1)) Gt) := by
      rw [map_substitution, MvPolynomial.map_map, residue_automorphism_integers]
    rw [← h2]; exact reduction_of rfl

end CompletionRamification

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
