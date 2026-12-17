import Desingularization.FunctorialResolution.OrbitCongruences.PairPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.OrbitCongruences

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
variable {κ : Type u} [Field κ] [Algebra k κ]

theorem groupoid_point_mem_orbit : S.GroupoidRelatedPointsSameOrbit (κ := κ) := by
  intro P P' t ε hP hP' hε hsrc hf hc hj
  obtain ⟨hk, -, hPf, -, -⟩ := hP
  obtain ⟨hk', -, -, -, -⟩ := hP'
  have hspan : Ideal.span {t ^ m} ≤ Ideal.span {t ^ S.M} :=
    span_pow_antitone (by have := S.m_eq; omega)
  have hεk : ∀ c : k, ε (algebraMap k _ c) = algebraMap k (HahnRing κ) c := by
    intro c
    have h1 := congrArg (fun φ => φ (algebraMap k (↥(powerSubalgebra k Q.baseIdeal q)) c)) hsrc
    simp only [pointSource.eq_1, RingHom.comp_apply, sourceHom_algebraMap] at h1
    rw [h1]
    exact (pointAlgHom S P hk).commutes c
  let εA : FrameGroupoidRing k (↥(powerSubalgebra k Q.baseIdeal q)) S.jetData.rank →ₐ[k] HahnRing κ :=
    ⟨ε, hεk⟩
  let σ := pointAlgHom S P hk
  let σ' : ↥(powerSubalgebra k Q.baseIdeal q) →ₐ[k] HahnRing κ :=
    ⟨pointTarget ε, fun c => by
      show pointTarget ε (algebraMap k _ c) = _
      rw [pointTarget.eq_1, RingHom.comp_apply, targetHom_algebraMap]
      exact hεk c⟩
  set G := matrixGL ε with hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hinv, hmul, -⟩ := S.quotient
  obtain ⟨lam, hlam⟩ := hinv (HahnRing κ) σ σ' 1 G εA hPf hf hε hsrc rfl (by
      show pointMatrix ε = _
      rw [inv_one, mul_one, hG, coe_matrixGL])
  have hmul' := hmul (HahnRing κ) σ' 1 G⁻¹ hf
  rw [inv_inv, one_mul, hlam] at hmul'
  have hkP : S.kappaCoordinatesAt P = invariantEval S.κ S.N σ 1 :=
    firstCoordinates_eq_coordinateEval S P hk
  have hkP' : S.kappaCoordinatesAt P' = invariantEval S.κ S.N (pointAlgHom S P' hk') 1 :=
    firstCoordinates_eq_coordinateEval S P' hk'
  have hdiff := coordinateEval_sub_mem S.κ S.N (Ideal.span {t ^ m}) σ' (pointAlgHom S P' hk') hc 1
  have h1 : ∀ i, S.kappaCoordinatesAt P i -
      (representationEval S.ρ G⁻¹ 1 lam⁻¹).mulVec (S.kappaCoordinatesAt P') i ∈ Ideal.span {t ^ S.M} := by
    intro i
    apply hspan
    have hσi : invariantEval S.κ S.N σ 1 i =
        ↑lam⁻¹ * (representationEval S.ρ G⁻¹ 1 1).mulVec (invariantEval S.κ S.N σ' 1) i := by
      have hi : (lam : HahnRing κ) * invariantEval S.κ S.N σ 1 i =
          (representationEval S.ρ G⁻¹ 1 1).mulVec (invariantEval S.κ S.N σ' 1) i := congrFun hmul' i
      rw [← hi, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hkP, hkP', hσi, rep_eval_mulVec_split_v S G⁻¹ 1 lam⁻¹, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      ← Pi.sub_apply, ← Matrix.mulVec_sub]
    apply Ideal.mul_mem_left
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hdiff j)
  have h2 : ∀ j, S.jetVectorAt P j - Matrix.vecMul (S.jetVectorAt P') ↑(G⁻¹)⁻¹ j ∈
      Ideal.span {t ^ S.M} := by
    intro j
    rw [inv_inv, hG, coe_matrixGL]
    exact hspan (hj j)
  obtain ⟨t₁, ht₁⟩ := exists_eq_add_smul_of_sub_mem_span h1
  obtain ⟨tx, htx⟩ := exists_eq_add_smul_of_sub_mem_span h2
  refine ⟨G⁻¹, lam⁻¹, t₁, tx, ?_⟩
  rw [action_initialPoint, JetSetup.basePointCoordinates.eq_1, Units.val_one, one_mul, ← ht₁, ← htx]

end

end Desingularization.FunctorialResolution.OrbitCongruences
