import Desingularization.FunctorialResolution.TorusInvariantDescent.ChartCoaction
import Desingularization.FunctorialResolution.TorusInvariantDescent.GaussNorm
import Desingularization.FunctorialResolution.TorusRescaling.NormInvariance
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.TorusInvariantDescent

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds AddMonoidAlgebra

noncomputable section

private theorem hahnNorm_unit_eq_one_of_psi {κ : Type u} [Field κ] (w : (HahnRing κ)ˣ) :
    hahnNorm (w : HahnRing κ) = 1 := by
  have h1 : hahnNorm (w : HahnRing κ) * hahnNorm ((w⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) = 1 := by
    rw [← hahnNorm_mul, Units.mul_inv, hahnNorm_one]
  have h2 := hahnNorm_le_one (w : HahnRing κ)
  have h3 := hahnNorm_le_one ((w⁻¹ : (HahnRing κ)ˣ) : HahnRing κ)
  have h4 := hahnNorm_nonneg (w : HahnRing κ)
  have h5 := hahnNorm_nonneg ((w⁻¹ : (HahnRing κ)ˣ) : HahnRing κ)
  nlinarith

theorem psi_norm_torus_bound {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (hP : JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))
    {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R) (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ))
    (hγk : ∀ r : k, γ (algebraMap k R r) = single 0 (algebraMap k R r))
    (hγA : ∀ x : A, γ (toR (algebraMap A Q.bigradedAlgebra x)) = single 0 (toR (algebraMap A Q.bigradedAlgebra x)))
    (hγM : ∀ (μ : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece μ),
      γ (toR (Q.generator hx)) = single ((μ.1 : ℤ), (μ.2 : ℤ)) (toR (Q.generator hx)))
    (hγT : γ Tch = single (1, -1) Tch) (hU : IsUnit (toR (Q.generator hc * Q.generator hc')))
    (φ : R) (hφ : φ ∈ jetIdealSet S Ach J d toR Tch)
    (κ : Type u) [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (hG : S.IsGoodPoint P t)
    (η : R →ₐ[k] HahnRing κ) (hη : ∀ x, P.eval x = η (toR x)) (ht : η Tch = t)
    (i₀ : ι) (y₀ : Ach i₀ →ₐ[k] HahnRing κ) (hy₀ : ∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y₀ ⟨_, hv⟩ = S.basePointCoordinates P t v)
    (ν : ℤ × ℤ) :
    hahnNorm (η ((γ φ).coeff ν)) ≤ setNorm y₀ {z : Ach i₀ | (z : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d := by
  classical
  haveI : IsAlgClosed κ := hκ
  have hφ' := hφ
  simp only [jetIdealSet, Set.mem_ofPred_eq] at hφ'
  have hG0 := hG
  unfold JetSetup.IsGoodPoint at hG0
  obtain ⟨hk0, hpar, hunit, hpos, hlt⟩ := hG0
  unfold BigradedData.FibrePoint.HasParameter at hpar
  have key : ∀ a b : (HahnRing κ)ˣ, hahnNorm (twistedEvaluation γ (η : R →+* HahnRing κ) a b φ) ≤
      setNorm y₀ {z : Ach i₀ | (z : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d := by
    intro a b
    have hom : ∀ (z : R) (μ : ℤ × ℤ), γ z = single μ z →
        twistedEvaluation γ (η : R →+* HahnRing κ) a b z =
          η z * ((a ^ μ.1 : (HahnRing κ)ˣ) : HahnRing κ) * ((b ^ μ.2 : (HahnRing κ)ˣ) : HahnRing κ) := by
      intro z μ hz
      rw [twistedEvaluation_homogeneous γ (η : R →+* HahnRing κ) a b z μ hz]
      rfl
    have hA : ∀ x : A, twistedEvaluation γ (η : R →+* HahnRing κ) a b (toR (algebraMap A Q.bigradedAlgebra x)) =
        P.eval (algebraMap A Q.bigradedAlgebra x) := by
      intro x
      rw [hom _ 0 (hγA x), hη]
      simp
    have hM : ∀ (μ : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece μ),
        twistedEvaluation γ (η : R →+* HahnRing κ) a b (toR (Q.generator hx)) =
          (a : HahnRing κ) ^ μ.1 * (b : HahnRing κ) ^ μ.2 * P.eval (Q.generator hx) := by
      intro μ x hx
      rw [hom _ _ (hγM μ x hx), hη]
      simp only [zpow_natCast, Units.val_pow_eq_pow_val]
      ring
    let ηk : R →ₐ[k] HahnRing κ :=
      { twistedEvaluation γ (η : R →+* HahnRing κ) a b with
        commutes' := fun r => by
          show twistedEvaluation γ (η : R →+* HahnRing κ) a b (algebraMap k R r) = algebraMap k (HahnRing κ) r
          rw [hom _ 0 (hγk r)]
          simp }
    let P' : Q.FibrePoint (HahnRing κ) :=
      { eval := (twistedEvaluation γ (η : R →+* HahnRing κ) a b).comp toR
        eval_spec := by
          obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
          refine ⟨n, n', m₁, m₂, h₁, h₂, ?_⟩
          simp only [RingHom.comp_apply]
          rw [hM _ _ h₁, hM _ _ h₂]
          have e : (a : HahnRing κ) ^ (n + 1, 0).1 * (b : HahnRing κ) ^ (n + 1, 0).2 * P.eval (Q.generator h₁) *
              ((a : HahnRing κ) ^ (0, n' + 1).1 * (b : HahnRing κ) ^ (0, n' + 1).2 * P.eval (Q.generator h₂)) =
              ((a ^ (n + 1) * b ^ (n' + 1) : (HahnRing κ)ˣ) : HahnRing κ) *
                (P.eval (Q.generator h₁) * P.eval (Q.generator h₂)) := by
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, pow_zero]
            ring
          rw [e]
          exact (Units.isUnit _).mul hu }
    have hP'A : ∀ x : A, P'.eval (algebraMap A Q.bigradedAlgebra x) = P.eval (algebraMap A Q.bigradedAlgebra x) :=
      fun x => hA x
    have hP'M : ∀ (μ : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece μ),
        P'.eval (Q.generator hx) = (a : HahnRing κ) ^ μ.1 * (b : HahnRing κ) ^ μ.2 * P.eval (Q.generator hx) :=
      fun μ x hx => hM μ x hx
    have hT : ηk Tch = (a : HahnRing κ) * ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * t := by
      show twistedEvaluation γ (η : R →+* HahnRing κ) a b Tch = _
      rw [hom _ _ hγT, ht]
      simp only [zpow_one, zpow_neg, zpow_one]
      ring
    have hnT : hahnNorm ((a : HahnRing κ) * ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * t) = hahnNorm t := by
      rw [hahnNorm_mul, hahnNorm_mul, hahnNorm_unit_eq_one_of_psi, hahnNorm_unit_eq_one_of_psi, one_mul, one_mul]
    have hb : ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * (b : HahnRing κ) = 1 := Units.inv_mul b
    have hG' : S.IsGoodPoint P' ((a : HahnRing κ) * ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * t) := by
      unfold JetSetup.IsGoodPoint
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c
        rw [hP'A]
        exact hk0 c
      · intro n n' x hx
        rw [hP'M _ _ (Q.piece_step n n' hx), hP'M _ _ hx, hpar n n' x hx]
        simp only []
        linear_combination (-((a : HahnRing κ) ^ (n + 1) * (b : HahnRing κ) ^ n' * t * P.eval (Q.generator hx))) * hb
      · have hsec : S.sectionAt P' = S.sectionAt P := by
          unfold JetSetup.sectionAt
          refine RingHom.ext fun z => ?_
          simp only [RingHom.comp_apply]
          exact hP'A _
        rw [hsec]
        exact hunit
      · rw [hnT]; exact hpos
      · rw [hnT]; exact hlt
    have hinv := Desingularization.FunctorialResolution.TorusRescaling.norm_invariant_under_rescaling.{u}
    unfold PsiNormTorusInvariant at hinv
    obtain ⟨i₁, y', hy', hyn⟩ := hinv k A K Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d hP κ hκ P P' t a b hG hP'A hP'M hG' i₀ y₀ hy₀
    have hbound := hφ' κ hκ ηk (by rw [hT, hnT]; exact hpos) (by rw [hT, hnT]; exact hlt) P' (fun s => rfl) i₁ y'
      (by rw [hT]; exact hy')
    rw [hyn] at hbound
    exact hbound
  have hsub : (γ φ).coeff.support ⊆ insert ν (γ φ).coeff.support := Finset.subset_insert _ _
  refine gauss_norm_bound_two_variables (insert ν (γ φ).coeff.support) (fun g => η ((γ φ).coeff g)) _ ?_ ν
    (Finset.mem_insert_self _ _)
  intro a b
  have hk := key a b
  rw [twistedEvaluation_eq_sum] at hk
  rw [← Finset.sum_subset hsub ?_]
  · simpa using hk
  · intro g _ hg
    rw [Finsupp.notMem_support_iff] at hg
    simp [hg]

end

end Desingularization.FunctorialResolution.TorusInvariantDescent
