import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BoundedMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isPoint_of_mem_variety (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    CommutativeAlgebra.IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

theorem le_of_mem_spec (hB : CommutativeAlgebra.SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ normalization A := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem span_pow_le_one {R : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ R) (n : ℕ) :
    (Submodule.span R S) ^ n ≤ (1 : Submodule R K) := by
  have h1 : Submodule.span R S ≤ 1 := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_one]
    exact ⟨⟨x, hS hx⟩, rfl⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h1).trans (by rw [one_mul])

theorem mem_of_mem_idealPow {R : Subalgebra vk.integer K} {I : IdealSheaf vk K} (hI : I R ⊆ R) {n : ℕ} {f : K} (hf : f ∈ idealPow I n R) :
    f ∈ R := by
  have := span_pow_le_one hI n hf
  rw [Submodule.mem_one] at this
  obtain ⟨r, rfl⟩ := this
  exact r.2

theorem isFractionSubalgebra_of_adjoin_eq_top {D : Subalgebra vk.integer K} (h : IntermediateField.adjoin k (D : Set K) = ⊤) : CommutativeAlgebra.IsFractionSubalgebra D := by
  intro x
  have hle : IntermediateField.adjoin k (D : Set K) ≤ BallFamilies.fractionIntermediateField D :=
    IntermediateField.adjoin_le_iff.2 fun y hy => ⟨y, hy, 1, D.one_mem, one_ne_zero, (div_one y).symm⟩
  exact hle (by rw [h]; trivial)

theorem subset_of_isCoherentIdealSheaf (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : J R ⊆ R :=
  (L.idls.at_pt (isOpenSubspace_self L.var hX) hJ hR).1

theorem expansion_inv_eq_C (p : LocalPresentation vk K) {T : K} (hT : T ≠ 0) (h : p.τ T = C T) : p.τ T⁻¹ = C T⁻¹ := by
  have h1 : p.τ T⁻¹ * C T = 1 := by rw [← h, ← map_mul, inv_mul_cancel₀ hT, map_one]
  calc p.τ T⁻¹ = p.τ T⁻¹ * (C T * C T⁻¹) := by rw [← map_mul, mul_inv_cancel₀ hT, map_one, mul_one]
    _ = C T⁻¹ := by rw [← mul_assoc, h1, one_mul]
end

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem dominates_of_mem_normalizedBlowup_of_dominates (L : AlgebraicLemmas vk) {s : IdealSheaf vk A.K} {y : Subalgebra vk.integer A.K} (hy : y ∈ normalizedBlowup A.variety s) {z : Subalgebra vk.integer B.K}
    (hzl : CommutativeAlgebra.IsLocalSubalgebra z) (hyz : Dominates z (y.map (i.restrictScalars vk.integer))) {R₁ : Subalgebra vk.integer A.K} (hR₁ : R₁ ∈ A.variety)
    (h1 : Dominates z (R₁.map (i.restrictScalars vk.integer))) : Dominates y R₁ := by
  obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := hy
  have := L.var.dom_eq A.F.var hR₂ hR₁ (isLocalSubalgebra_comap hzl) (dominates_trans (dominates_comap_of_dominates_map hyz) hd) (dominates_comap_of_dominates_map h1)
  rw [← this]; exact hd

theorem hasCoeffsIn_expansion_of_mem_of_dominates (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) (Fm : CubeFamilyProperties vk) (hcube : IsCubeInOneVariable A B i T N) {s : IdealSheaf vk A.K}
    {y : Subalgebra vk.integer A.K} (hyV : y ∈ normalizedBlowup A.variety s) (hyPt : CommutativeAlgebra.IsPoint y) {p : LocalPresentation vk B.K}
    (hp : IsBallPresentation i A.boundaryIdeal y ![T] T p) {z : Subalgebra vk.integer B.K} (hzPt : CommutativeAlgebra.IsPoint z) (hyz : Dominates z (y.map (i.restrictScalars vk.integer)))
    {R₀ : Subalgebra vk.integer B.K} (hR₀ : R₀ ∈ B.variety) (hR₀z : Dominates z R₀) :
    ∀ f ∈ R₀, HasCoeffsIn (z : Set B.K) (p.τ f) := by
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := (L.base.pt hzPt).1
  obtain ⟨c, τ₀, e, hτ0, hτT, hkeep, hcoef⟩ := exists_isLogTranslation_of_isBallPresentation L FC i A.boundaryIdeal hyPt hp
  have hTz : T ∈ z := hR₀z.1 (mem_monomials_of_isCubeInOneVariable Fm hcube R₀ hR₀).1
  have hT0 : T ≠ 0 := (mem_monomials_of_isCubeInOneVariable Fm hcube R₀ hR₀).2.1
  have hpT : p.τ T = C T := by rw [← hp.1]; exact p.expansion_radius
  have hR₀' := hR₀
  change R₀ ∈ B.F.X at hR₀'
  rw [hcube.X_eq] at hR₀'
  obtain ⟨R₁, hR₁, h01, hspec⟩ := hR₀'
  have h1z := dominates_trans hR₀z h01
  have hy1 := dominates_of_mem_normalizedBlowup_of_dominates L hyV hzl hyz hR₁ h1z
  have hDR₀ := le_of_mem_spec L.base hspec
  apply (ballPresentationProperties L FC).into p.τ _ R₀ z p.id0 hzPt ?_ ?_ hspec hR₀z.1
  · apply isFractionSubalgebra_of_adjoin_eq_top
    rw [eq_top_iff, ← hcube.gen, IntermediateField.adjoin_le_iff]
    rintro x (⟨a, rfl⟩ | ⟨_, rfl⟩)
    · obtain ⟨r, hr, t, ht, -, rfl⟩ := (L.base.pt (isPoint_of_mem_variety L.var A.F.var hR₁)).2.2.1 a
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl (Or.inl
        ((mem_map_iff (i := i)).2 hr))))) (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin
        (Or.inl (Or.inl ((mem_map_iff (i := i)).2 ht)))))
    · exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))
  · apply FC.keep.kadjoin p.τ
    rintro x ((hx | hx) | hx)
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      intro d
      show coeff d (p.τ (i r)) ∈ (z : Set B.K)
      rw [hcoef]
      exact z.mul_mem (z.pow_mem hTz _) (hyz.1 ((mem_map_iff (i := i)).2 (hkeep r (hy1.1 hr) _)))
    · obtain ⟨_, rfl⟩ := hx
      intro d
      rw [hpT, coeff_C]
      split_ifs
      · exact hTz
      · exact z.zero_mem
    · rw [Set.mem_iUnion] at hx
      obtain ⟨_, f, hf, rfl⟩ := hx
      have hfR₁ : f ∈ R₁ := mem_of_mem_idealPow (subset_of_isCoherentIdealSheaf L A.F.var A.F.idl hR₁) hf
      have hmem : i f / T ∈ R₀ := hDR₀ (le_normalization _ (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2
        ⟨(), f, hf, rfl⟩))))
      intro d
      show coeff d (p.τ (i f / T)) ∈ (z : Set B.K)
      rw [div_eq_mul_inv, map_mul, expansion_inv_eq_C p hT0 hpT, coeff_mul_C, hcoef]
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
        exact z.mul_mem (z.pow_mem hTz _) (hyz.1 ((mem_map_iff (i := i)).2 (hkeep f (hy1.1 hfR₁) _)))
end

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
