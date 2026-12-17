import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.BoundedMove
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isPoint_of_mem_variety (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalSubalgebras.IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

theorem le_of_mem_spec (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem le_normalization (A : Subalgebra k K) : A ≤ normalization A := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem span_pow_le_one {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) (n : ℕ) :
    (Submodule.span R S) ^ n ≤ (1 : Submodule R K) := by
  have h1 : Submodule.span R S ≤ 1 := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_one]
    exact ⟨⟨x, hS hx⟩, rfl⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h1).trans (by rw [one_mul])

theorem mem_of_mem_powIdeal {R : Subalgebra k K} {I : IdealSheaf k K} (hI : I R ⊆ R) {n : ℕ} {f : K} (hf : f ∈ powIdeal I n R) :
    f ∈ R := by
  have := span_pow_le_one hI n hf
  rw [Submodule.mem_one] at this
  obtain ⟨r, rfl⟩ := this
  exact r.2

theorem isFractionSubalgebra_of_adjoin_eq_top {D : Subalgebra k K} (h : IntermediateField.adjoin k (D : Set K) = ⊤) : BirationalSubalgebras.IsFractionSubalgebra D := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k (D : Set K) := by rw [h]; trivial
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hx
  obtain ⟨r, hr, s, hs, rfl⟩ := hx
  by_cases h0 : s = 0
  · exact ⟨0, D.zero_mem, 1, D.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem apply_subset_of_isCoherentIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R :=
  (L.idls.at_pt (isOpenIn_self L.var hX) hJ hR).1

theorem expansion_inv_eq_C (p : LocalPresentation k K) {T : K} (hT : T ≠ 0) (h : p.τ T = C T) : p.τ T⁻¹ = C T⁻¹ := by
  have h1 : p.τ T⁻¹ * C T = 1 := by rw [← h, ← map_mul, inv_mul_cancel₀ hT, map_one]
  calc p.τ T⁻¹ = p.τ T⁻¹ * (C T * C T⁻¹) := by rw [← map_mul, mul_inv_cancel₀ hT, map_one, mul_one]
    _ = C T⁻¹ := by rw [← mul_assoc, h1, one_mul]
end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem dominates_of_dominates_map (L : CommutativeAlgebraHypotheses k) {s : IdealSheaf k A.K} {y : Subalgebra k A.K} (hy : y ∈ normalizedBlowup A.space s) {z : Subalgebra k B.K}
    (hzl : BirationalSubalgebras.IsLocalSubalgebra z) (hyz : Dominates z (y.map i)) {R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ A.space)
    (h1 : Dominates z (R₁.map i)) : Dominates y R₁ := by
  obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := hy
  have := L.var.dom_eq A.F.var hR₂ hR₁ (isLocalSubalgebra_comap hzl) (dominates_trans (dominates_comap_of_dominates_map hyz) hd) (dominates_comap_of_dominates_map h1)
  rw [← this]; exact hd

theorem hasCoeffsIn_expansion_of_mem_dominated (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (Fm : FamilyProperties k) (hcube : IsCubeOneVariable A B i T N) {s : IdealSheaf k A.K}
    {y : Subalgebra k A.K} (hyV : y ∈ normalizedBlowup A.space s) (hyPt : BirationalSubalgebras.IsPoint y) {p : LocalPresentation k B.K}
    (hp : IsBallPresentation i A.boundaryIdeal y ![T] T p) {z : Subalgebra k B.K} (hzPt : BirationalSubalgebras.IsPoint z) (hyz : Dominates z (y.map i))
    {R₀ : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hR₀z : Dominates z R₀) :
    ∀ f ∈ R₀, HasCoeffsIn (z : Set B.K) (p.τ f) := by
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := (L.base.pt hzPt).1
  obtain ⟨c, τ₀, e, hτ0, hτT, hkeep, hcoef⟩ := exists_logTaylor_of_isBallPresentation L FC i A.boundaryIdeal hyPt hp
  have hTz : T ∈ z := hR₀z.1 (mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R₀ hR₀).1
  have hT0 : T ≠ 0 := (mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R₀ hR₀).2.1
  have hpT : p.τ T = C T := by rw [← hp.1]; exact p.apply_radius
  have hR₀' := hR₀
  change R₀ ∈ B.F.X at hR₀'
  rw [hcube.X_eq] at hR₀'
  obtain ⟨R₁, hR₁, h01, hspec⟩ := hR₀'
  have h1z := dominates_trans hR₀z h01
  have hy1 := dominates_of_dominates_map L hyV hzl hyz hR₁ h1z
  have hDR₀ := le_of_mem_spec L.base hspec
  apply (ballTranslationProperties L FC).into p.τ _ R₀ z p.id0 hzPt ?_ ?_ hspec hR₀z.1
  · apply isFractionSubalgebra_of_adjoin_eq_top
    rw [eq_top_iff, ← hcube.gen, IntermediateField.adjoin_le_iff]
    rintro x (⟨a, rfl⟩ | ⟨_, rfl⟩)
    · obtain ⟨r, hr, t, ht, -, rfl⟩ := (L.base.pt (isPoint_of_mem_variety L.var A.F.var hR₁)).2.2.1 a
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl (Or.inl
        ((map_mem_map_iff (i := i)).2 hr))))) (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin
        (Or.inl (Or.inl ((map_mem_map_iff (i := i)).2 ht)))))
    · exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))
  · apply FC.keep.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) p.τ
    rintro x ((hx | hx) | hx)
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      intro d
      rw [hcoef]
      exact z.mul_mem (z.pow_mem hTz _) (hyz.1 ((map_mem_map_iff (i := i)).2 (hkeep r (hy1.1 hr) _)))
    · obtain ⟨_, rfl⟩ := hx
      intro d
      rw [hpT, coeff_C]
      split_ifs
      · exact hTz
      · exact z.zero_mem
    · rw [Set.mem_iUnion] at hx
      obtain ⟨_, f, hf, rfl⟩ := hx
      have hfR₁ : f ∈ R₁ := mem_of_mem_powIdeal (apply_subset_of_isCoherentIdeal L A.F.var A.F.idl hR₁) hf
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
        exact z.mul_mem (z.pow_mem hTz _) (hyz.1 ((map_mem_map_iff (i := i)).2 (hkeep f (hy1.1 hfR₁) _)))
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
