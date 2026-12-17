import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CoefficientSubring
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {k K Kb : Type u} [Field k] [Field K] [Algebra k K] [Field Kb] [Algebra k Kb] {N : ℕ}

noncomputable def evalAt (ι : Kb →ₐ[k] K) (β : Fin N → K) : MvPolynomial (Fin N) Kb →+* K :=
  MvPolynomial.eval₂Hom ι.toRingHom β

noncomputable def affineSubstPoly {n : ℕ} (β : Fin N → K) (e : Fin N → Fin n) (G : Matrix (Fin N) (Fin N) K) (b : Fin N) :
    MvPolynomial (Fin n) K :=
  MvPolynomial.C (β b) + ∑ l, MvPolynomial.C (G b l) * MvPolynomial.X (e l)

noncomputable def evalAffineSubst {n : ℕ} (ι : Kb →ₐ[k] K) (β : Fin N → K) (e : Fin N → Fin n)
    (G : Matrix (Fin N) (Fin N) K) : MvPolynomial (Fin N) Kb →+* MvPolynomial (Fin n) K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι.toRingHom) (affineSubstPoly β e G)

theorem expansion_evalAt (ι : Kb →ₐ[k] K) (β : Fin N → K) (p : LocalPresentation k K) (e : Fin N → Fin p.N)
    (G : Matrix (Fin N) (Fin N) K)
    (hι : ∀ x : Kb, p.τ (ι x) = MvPowerSeries.C (ι x))
    (hβ : ∀ b, p.τ (β b) = MvPowerSeries.C (β b) + ∑ l, MvPowerSeries.C (G b l) * MvPowerSeries.X (e l))
    (Q : MvPolynomial (Fin N) Kb) :
    p.τ (evalAt ι β Q) = ((evalAffineSubst ι β e G Q : MvPolynomial (Fin p.N) K) : MvPowerSeries (Fin p.N) K) := by
  have h : (p.τ.toRingHom.comp (evalAt ι β)) =
      (MvPolynomial.coeToMvPowerSeries.ringHom).comp (evalAffineSubst ι β e G) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAt, evalAffineSubst, hι]
    · intro b
      have hs : ((∑ l, MvPolynomial.C (G b l) * MvPolynomial.X (e l) : MvPolynomial (Fin p.N) K) :
          MvPowerSeries (Fin p.N) K) = ∑ l, MvPowerSeries.C (G b l) * MvPowerSeries.X (e l) := by
        rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
        simp
      simp [evalAt, evalAffineSubst, affineSubstPoly, hβ]
      exact hs.symm
  exact RingHom.congr_fun h Q

noncomputable def inverseAffineSubstPoly {n : ℕ} (β : Fin N → K) (e : Fin N → Fin n) (Gi : Matrix (Fin N) (Fin N) K) (j : Fin n) :
    MvPolynomial (Fin N) K :=
  ∑ l, if e l = j then ∑ b, MvPolynomial.C (Gi l b) * (MvPolynomial.X b - MvPolynomial.C (β b)) else 0

theorem inverseAffineSubstPoly_apply {n : ℕ} (β : Fin N → K) {e : Fin N → Fin n} (he : Function.Injective e)
    (Gi : Matrix (Fin N) (Fin N) K) (l : Fin N) :
    inverseAffineSubstPoly β e Gi (e l) = ∑ b, MvPolynomial.C (Gi l b) * (MvPolynomial.X b - MvPolynomial.C (β b)) := by
  unfold inverseAffineSubstPoly
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    simp [he.ne hl']
  · simp

theorem aeval_inverseAffineSubstPoly_affineSubstPoly {n : ℕ} (β : Fin N → K) {e : Fin N → Fin n} (he : Function.Injective e)
    (G Gi : Matrix (Fin N) (Fin N) K) (hG : G * Gi = 1) (b : Fin N) :
    MvPolynomial.aeval (inverseAffineSubstPoly β e Gi) (affineSubstPoly β e G b) = MvPolynomial.X b := by
  simp only [affineSubstPoly, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, inverseAffineSubstPoly_apply β he,
    MvPolynomial.algebraMap_eq]
  have h : ∑ l, MvPolynomial.C (G b l) * ∑ b', MvPolynomial.C (Gi l b') * (MvPolynomial.X b' - MvPolynomial.C (β b'))
      = ∑ b', MvPolynomial.C ((G * Gi) b b') * (MvPolynomial.X b' - MvPolynomial.C (β b') : MvPolynomial (Fin N) K) := by
    simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [h, hG]
  simp [Matrix.one_apply]

theorem aeval_inverseAffineSubstPoly_evalAffineSubst {n : ℕ} (ι : Kb →ₐ[k] K) (β : Fin N → K) {e : Fin N → Fin n} (he : Function.Injective e)
    (G Gi : Matrix (Fin N) (Fin N) K) (hG : G * Gi = 1) (Q : MvPolynomial (Fin N) Kb) :
    MvPolynomial.aeval (inverseAffineSubstPoly β e Gi) (evalAffineSubst ι β e G Q) = MvPolynomial.map ι.toRingHom Q := by
  have h : (MvPolynomial.aeval (inverseAffineSubstPoly β e Gi)).toRingHom.comp (evalAffineSubst ι β e G) = MvPolynomial.map ι.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAffineSubst]
    · intro b
      simp [evalAffineSubst]
      exact aeval_inverseAffineSubstPoly_affineSubstPoly β he G Gi hG b
  exact RingHom.congr_fun h Q

theorem coeff_mem_of_expansion_evalAt_coeff_mem (R : Subalgebra k K) (M : Submodule R K) (ι : Kb →ₐ[k] K) (β : Fin N → K) (p : LocalPresentation k K)
    {e : Fin N → Fin p.N} (he : Function.Injective e) (G Gi : Matrix (Fin N) (Fin N) K)
    (hι : ∀ x : Kb, p.τ (ι x) = MvPowerSeries.C (ι x))
    (hβ : ∀ b, p.τ (β b) = MvPowerSeries.C (β b) + ∑ l, MvPowerSeries.C (G b l) * MvPowerSeries.X (e l))
    (hG : G * Gi = 1) (hGi : ∀ l b, Gi l b ∈ R) (hβR : ∀ b, β b ∈ R) (Q : MvPolynomial (Fin N) Kb)
    (hQ : ∀ d, MvPowerSeries.coeff d (p.τ (evalAt ι β Q)) ∈ M) : ∀ d, ι (Q.coeff d) ∈ M := by
  intro d
  have h1 : ∀ d, (evalAffineSubst ι β e G Q).coeff d ∈ M := fun d => by
    have := hQ d
    rwa [expansion_evalAt ι β p e G hι hβ Q, MvPolynomial.coeff_coe] at this
  have hZ : ∀ j, inverseAffineSubstPoly β e Gi j ∈ coeffSubring R (Fin N) := by
    intro j
    unfold inverseAffineSubstPoly
    refine Subring.sum_mem _ fun l _ => ?_
    split_ifs
    · exact Subring.sum_mem _ fun b _ => Subring.mul_mem _ (C_mem_coeffSubring (hGi l b))
        (Subring.sub_mem _ (X_mem_coeffSubring R b) (C_mem_coeffSubring (hβR b)))
    · exact Subring.zero_mem _
  have h2 := coeff_aeval_mem (inverseAffineSubstPoly β e Gi) h1 hZ d
  rw [aeval_inverseAffineSubstPoly_evalAffineSubst ι β he G Gi hG, MvPolynomial.coeff_map] at h2
  exact h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction
