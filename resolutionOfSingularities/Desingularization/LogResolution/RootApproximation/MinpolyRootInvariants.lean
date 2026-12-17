import Desingularization.LogResolution.RootApproximation.GoodCharts
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.GoodCharts
namespace GaloisDisplacement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable (E : IntermediateField k Ω) (M : IntermediateField E Ω)

noncomputable def invariantsIntermediateField (H : Subgroup (M ≃ₐ[E] M)) : IntermediateField k Ω :=
  ((fixedField H).map M.val).restrictScalars k

variable {E M}

theorem mem_invariantsIntermediateField_iff {H : Subgroup (M ≃ₐ[E] M)} {z : Ω} :
    z ∈ invariantsIntermediateField E M H ↔ ∃ x : M, (∀ σ ∈ H, σ x = x) ∧ (x : Ω) = z := by
  simp only [invariantsIntermediateField, mem_restrictScalars, mem_map, mem_fixedField_iff]
  rfl

theorem le_invariantsIntermediateField (H : Subgroup (M ≃ₐ[E] M)) : E ≤ invariantsIntermediateField E M H := by
  intro c hc
  rw [mem_invariantsIntermediateField_iff]
  exact ⟨algebraMap E M ⟨c, hc⟩, fun σ _ => σ.commutes _, rfl⟩

theorem mem_of_mem_invariantsIntermediateField {H : Subgroup (M ≃ₐ[E] M)} {z : Ω} (hz : z ∈ invariantsIntermediateField E M H) : z ∈ M := by
  obtain ⟨x, -, rfl⟩ := mem_invariantsIntermediateField_iff.1 hz
  exact x.2

theorem exists_mem_apply_eq_of_root_minpoly_invariants [FiniteDimensional E M] (H : Subgroup (M ≃ₐ[E] M)) (t : M) (z : Ω)
    (hz : aeval z (minpoly (invariantsIntermediateField E M H) (t : Ω)) = 0) : ∃ σ ∈ H, ((σ t : M) : Ω) = z := by
  classical
  let Q : M[X] := ∏ σ : H, (X - C ((σ : M ≃ₐ[E] M) t))
  have hQ : ∀ τ ∈ H, ∀ i, τ (Q.coeff i) = Q.coeff i := by
    intro τ hτ i
    have hm : Q.map (τ : M →+* M) = Q := by
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      exact Equiv.prod_comp (Equiv.mulLeft (⟨τ, hτ⟩ : H)) (fun σ : H => X - C ((σ : M ≃ₐ[E] M) t))
    have := congrArg (fun P => P.coeff i) hm
    simpa [coeff_map] using this
  let Q' : Polynomial Ω := Q.map (algebraMap M Ω)
  have hlift : Q' ∈ lifts (algebraMap (invariantsIntermediateField E M H) Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hn : Q'.coeff n ∈ invariantsIntermediateField E M H := by
      rw [mem_invariantsIntermediateField_iff]
      exact ⟨Q.coeff n, fun σ hσ => hQ σ hσ n, by simp [Q', coeff_map]⟩
    exact ⟨⟨Q'.coeff n, hn⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts _).1 hlift
  have hev : ∀ y : Ω, aeval y R = Q'.eval y := by
    intro y; rw [← hR, eval_map, aeval_def]
  have ht : aeval (t : Ω) R = 0 := by
    rw [hev]
    show eval (algebraMap M Ω t) (Q.map (algebraMap M Ω)) = 0
    rw [eval_map, eval₂_at_apply]
    have : Q.eval t = 0 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
    rw [this, map_zero]
  have hdvd := minpoly.dvd (invariantsIntermediateField E M H) (t : Ω) ht
  have hzR : aeval z R = 0 := by
    obtain ⟨S, hS⟩ := hdvd
    rw [hS, map_mul, hz, zero_mul]
  rw [hev] at hzR
  simp only [Q', Q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub,
    eval_X, eval_C] at hzR
  obtain ⟨σ, -, hσ⟩ := Finset.prod_eq_zero_iff.1 hzR
  exact ⟨σ, σ.2, (sub_eq_zero.1 hσ).symm⟩

end GaloisDisplacement
end Desingularization.LogResolution.GoodCharts

namespace Desingularization.LogResolution.GoodCharts
namespace GaloisDisplacement
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable {E : IntermediateField k Ω} {M : IntermediateField E Ω}

theorem minpoly_coe (x : M) : minpoly E (x : Ω) = minpoly E x :=
  minpoly.algebraMap_eq (algebraMap M Ω).injective x

theorem isIntegral_coe [FiniteDimensional E M] (x : M) : IsIntegral E (x : Ω) :=
  (Algebra.IsIntegral.isIntegral x).map (IsScalarTower.toAlgHom E M Ω)

theorem isSeparable_coe [IsGalois E M] (x : M) : IsSeparable E (x : Ω) := by
  unfold IsSeparable; rw [minpoly_coe]; exact Algebra.IsSeparable.isSeparable E x

theorem exists_algEquiv_apply_eq_of_root_minpoly [IsGalois E M] (x : M) (y : Ω) (hy : aeval y (minpoly E (x : Ω)) = 0) :
    ∃ σ : M ≃ₐ[E] M, ((σ x : M) : Ω) = y := by
  have hyi : IsIntegral E y := by
    refine ⟨_, (minpoly.monic (isSeparable_coe x).isIntegral), ?_⟩
    rwa [← aeval_def]
  have hmy : minpoly E (x : Ω) = minpoly E y :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (isSeparable_coe x).isIntegral) hy
      (minpoly.monic (isSeparable_coe x).isIntegral)
  have hyM : y ∈ M := by
    apply hyi.mem_intermediateField_of_minpoly_splits
    rw [← hmy, minpoly_coe]
    exact Normal.splits inferInstance x
  have h2 : minpoly E (⟨y, hyM⟩ : M) = minpoly E x := by
    rw [← minpoly_coe, ← minpoly_coe]; exact hmy.symm
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := M)).1 h2
  exact ⟨σ, congrArg Subtype.val hσ⟩

theorem valuation_algEquiv_apply_coe_eq (w : Valuation Ω ℝ≥0) (hG : HasIsometricConjugates w E) [FiniteDimensional E M] (σ : M ≃ₐ[E] M) (x : M) :
    w ((σ x : M) : Ω) = w (x : Ω) := by
  apply hG _ _ (isIntegral_coe x)
  rw [minpoly_coe, ← minpoly.algEquiv_eq σ x]
  have : aeval (σ x) (minpoly E (σ x)) = 0 := minpoly.aeval _ _
  rw [show ((σ x : M) : Ω) = algebraMap M Ω (σ x) from rfl, aeval_algebraMap_apply, this, map_zero]

noncomputable def adjoinMinpolyRootSet (E : IntermediateField k Ω) (t : Ω) : IntermediateField E Ω :=
  adjoin E ((minpoly E t).rootSet Ω)

theorem isSplittingField_adjoinMinpolyRootSet [IsAlgClosed Ω] (E : IntermediateField k Ω) (t : Ω) :
    (minpoly E t).IsSplittingField E (adjoinMinpolyRootSet E t) :=
  adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

theorem finiteDimensional_adjoinMinpolyRootSet [IsAlgClosed Ω] (E : IntermediateField k Ω) (t : Ω) :
    FiniteDimensional E (adjoinMinpolyRootSet E t) := by
  have := isSplittingField_adjoinMinpolyRootSet E t
  exact IsSplittingField.finiteDimensional _ (minpoly E t)

theorem isGalois_adjoinMinpolyRootSet_of_isSeparable [IsAlgClosed Ω] (E : IntermediateField k Ω) (t : Ω) (ht : IsSeparable E t) :
    IsGalois E (adjoinMinpolyRootSet E t) := by
  have := isSplittingField_adjoinMinpolyRootSet E t
  exact IsGalois.of_separable_splitting_field ht

theorem self_mem_adjoinMinpolyRootSet (E : IntermediateField k Ω) (t : Ω) (ht : IsSeparable E t) : t ∈ adjoinMinpolyRootSet E t := by
  have : Module.IsTorsionFree E Ω := DivisionSemiring.to_moduleIsTorsionFree
  apply subset_adjoin
  rw [mem_rootSet]
  exact ⟨minpoly.ne_zero ht.isIntegral, minpoly.aeval _ _⟩

end GaloisDisplacement
end Desingularization.LogResolution.GoodCharts
