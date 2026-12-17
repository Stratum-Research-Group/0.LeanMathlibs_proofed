import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.RegularQuotient
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.JacobianCriterion
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.RegularFunctionFieldModels
open IsLocalRing MvPolynomial
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.SmoothRegularity

theorem isRegularLocalRing_localization_of_isStandardSmooth (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B] (hB : Algebra.IsStandardSmooth k B)
    (𝔭 : Ideal B) [h𝔭 : 𝔭.IsPrime] : IsRegularLocalRing (Localization.AtPrime 𝔭) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨Pr⟩⟩ := hB.out
  letI : Fintype σ := Fintype.ofFinite σ
  let φ : MvPolynomial ι k →+* B := algebraMap Pr.Ring B
  have hφ : Function.Surjective φ := Pr.algebraMap_surjective
  let q : Ideal (MvPolynomial ι k) := 𝔭.comap φ
  have hq : q.IsPrime := Ideal.comap_isPrime φ 𝔭
  have hrel0 : ∀ j, φ (Pr.relation j) = 0 := fun j => by
    have := Pr.aeval_val_relation j
    rwa [← Pr.algebraMap_apply] at this
  have hrel : ∀ j, Pr.relation j ∈ q := fun j => by
    show φ (Pr.relation j) ∈ 𝔭
    rw [hrel0 j]; exact 𝔭.zero_mem
  have hdet : (Matrix.of fun i j => pderiv (Pr.map i) (Pr.relation j)).det ∉ q := by
    intro h
    have h1 : Pr.jacobiMatrix = Matrix.of fun i j => pderiv (Pr.map i) (Pr.relation j) := by
      ext i j; rw [Pr.jacobiMatrix_apply i j]; rfl
    rw [← h1] at h
    have h2 : Pr.jacobian ∈ 𝔭 := by rw [Pr.jacobian_eq_jacobiMatrix_det]; exact h
    exact h𝔭.ne_top (𝔭.eq_top_of_isUnit_mem h2 Pr.jacobian_isUnit)
  let I : Ideal (MvPolynomial ι k) := RingHom.ker φ
  have hI : I = Ideal.span (Set.range Pr.relation) := Pr.span_range_relation_eq_ker.symm
  let e := Fintype.equivFin σ
  let F : Fin (Fintype.card σ) → Localization.AtPrime q :=
    fun j => algebraMap _ (Localization.AtPrime q) (Pr.relation (e.symm j))
  have hreg : IsRegularLocalRing (Localization.AtPrime q ⧸ Ideal.span (Set.range F)) := by
    refine Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity.isRegularLocalRing_quotient_span_of_independent_mod_sq _ _ F (fun j => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 (hrel _)) ?_
    intro a ha j
    have h1 := Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity.mem_maximalIdeal_of_sum_mul_mem_sq_of_det_notMem q Pr.relation hrel Pr.map hdet (fun j => a (e j)) (by
      rw [← Equiv.sum_comp e.symm]
      simpa [F] using ha) (e.symm j)
    simpa using h1
  have hmap : I.map (algebraMap _ (Localization.AtPrime q)) = Ideal.span (Set.range F) := by
    rw [hI, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨e j, by simp [F]⟩
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
  rw [← hmap] at hreg
  let ε : (MvPolynomial ι k ⧸ I) ≃+* B := RingHom.quotientKerEquivOfSurjective hφ
  have H : (Algebra.algebraMapSubmonoid (MvPolynomial ι k ⧸ I) q.primeCompl).map ε.toMonoidHom = 𝔭.primeCompl := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hφ y
      exact ⟨_, ⟨x, hy, rfl⟩, rfl⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (M := Algebra.algebraMapSubmonoid (MvPolynomial ι k ⧸ I) q.primeCompl)
      (T := 𝔭.primeCompl) (Localization.AtPrime q ⧸ I.map (algebraMap _ (Localization.AtPrime q)))
      (Localization.AtPrime 𝔭) ε H)

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.SmoothRegularity
