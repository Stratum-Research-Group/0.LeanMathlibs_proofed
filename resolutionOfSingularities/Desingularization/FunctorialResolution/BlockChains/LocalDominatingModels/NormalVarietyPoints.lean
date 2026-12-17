import Desingularization.SemistableReduction.LocalDominatingModels.NormalVarietyPoints
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.GaussNormBounds
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.apply_subset_of_isCoherentIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R :=
  (L.idls.at_pt (isOpenSubspace_self L.var hX) hJ hR).1

end

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.dominates_of_mem_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {y : Subalgebra k A.K} (hy : y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) {z : Subalgebra k B.K}
    (hzl : BirationalAlgebra.IsLocalSubalgebra z) (hyz : Desingularization.LogRegularModels.Dominates z (y.map i)) {R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ A.space)
    (h1 : Desingularization.LogRegularModels.Dominates z (R₁.map i)) : Desingularization.LogRegularModels.Dominates y R₁ := by
  obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := hy
  have := L.var.dom_eq A.F.var hR₂ hR₁ (isLocalSubalgebra_comap hzl) (dominates_trans (dominates_comap_of_dominates_map hyz) hd) (dominates_comap_of_dominates_map h1)
  rw [← this]; exact hd

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.hasCoeffsIn_expand_of_isBallPresentation (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {s : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {y : Subalgebra k A.K} (hyV : y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (hyPt : BirationalAlgebra.IsPoint y) {p : LocalPresentation k B.K}
    (hp : IsBallPresentation i A.uniformizerIdeal y ![T] T p) {z : Subalgebra k B.K} (hzPt : BirationalAlgebra.IsPoint z) (hyz : Desingularization.LogRegularModels.Dominates z (y.map i))
    {R₀ : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hR₀z : Desingularization.LogRegularModels.Dominates z R₀) :
    ∀ f ∈ R₀, HasCoeffsIn (z : Set B.K) (p.τ f) := by
  have hzl : BirationalAlgebra.IsLocalSubalgebra z := (L.base.pt hzPt).1
  obtain ⟨c, τ₀, e, hτ0, hτT, hkeep, hcoef⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_logCoordinates_of_isBallPresentation L FC i A.uniformizerIdeal hyPt hp
  have hTz : T ∈ z := hR₀z.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mem_monomials_boundaryIdeal_of_isOneVariableCube Fm hcube R₀ hR₀).1
  have hT0 : T ≠ 0 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mem_monomials_boundaryIdeal_of_isOneVariableCube Fm hcube R₀ hR₀).2.1
  have hpT : p.τ T = C T := by rw [← hp.1]; exact p.expand_radius
  have hR₀' := hR₀
  change R₀ ∈ B.F.X at hR₀'
  rw [hcube.X_eq] at hR₀'
  obtain ⟨R₁, hR₁, h01, hspec⟩ := hR₀'
  have h1z := dominates_trans hR₀z h01
  have hy1 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.dominates_of_mem_normalizedBlowup L hyV hzl hyz hR₁ h1z
  have hDR₀ := le_of_mem_spec L.base hspec
  apply (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.taylorBalls_of_familyResults L FC).into p.τ _ R₀ z p.id0 hzPt ?_ ?_ hspec hR₀z.1
  · apply spansFractionField_of_adjoin_eq_top
    rw [eq_top_iff, ← hcube.gen, IntermediateField.adjoin_le_iff]
    rintro x (⟨a, rfl⟩ | ⟨_, rfl⟩)
    · obtain ⟨r, hr, t, ht, -, rfl⟩ := (L.base.pt (isPoint_of_mem_of_isNormalVariety L.var A.F.var hR₁)).2.2.1 a
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl (Or.inl
        ((apply_mem_map_iff (i := i)).2 hr))))) (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin
        (Or.inl (Or.inl ((apply_mem_map_iff (i := i)).2 ht)))))
    · exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))
  · apply FC.keep.kadjoin p.τ
    rintro x ((hx | hx) | hx)
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      intro d
      rw [hcoef]
      exact z.mul_mem (z.pow_mem hTz _) (hyz.1 ((apply_mem_map_iff (i := i)).2 (hkeep r (hy1.1 hr) _)))
    · obtain ⟨_, rfl⟩ := hx
      intro d
      rw [hpT, coeff_C]
      split_ifs
      · exact hTz
      · exact z.zero_mem
    · rw [Set.mem_iUnion] at hx
      obtain ⟨_, f, hf, rfl⟩ := hx
      have hfR₁ : f ∈ R₁ := mem_of_mem_powIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.apply_subset_of_isCoherentIdeal L A.F.var A.F.idl hR₁) hf
      have hmem : i f / T ∈ R₀ := hDR₀ (le_normalization _ (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2
        ⟨(), f, hf, rfl⟩))))
      intro d
      show coeff d (p.τ (i f / T)) ∈ (z : Set B.K)
      rw [div_eq_mul_inv, map_mul, expand_inv p hT0 hpT, coeff_mul_C, hcoef]
      by_cases hd : d = 0
      · subst hd
        rw [Finsupp.equivMapDomain_zero, coeff_zero_eq_constantCoeff_apply, hτ0, map_zero, pow_zero,
          one_mul, ← div_eq_mul_inv]
        exact hR₀z.1 hmem
      · have h1 : 1 ≤ Finsupp.degree d := by
          rw [Nat.one_le_iff_ne_zero]; intro h; exact hd ((Finsupp.degree_eq_zero_iff d).1 h)
        have : T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) * T⁻¹ =
            T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
          rw [hm, pow_add, pow_one, Nat.add_sub_cancel_left]
          field_simp
        rw [this]
        exact z.mul_mem (z.pow_mem hTz _) (hyz.1 ((apply_mem_map_iff (i := i)).2 (hkeep f (hy1.1 hfR₁) _)))
end

end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
