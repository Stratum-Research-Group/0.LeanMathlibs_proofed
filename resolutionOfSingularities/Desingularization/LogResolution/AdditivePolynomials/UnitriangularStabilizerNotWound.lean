import Desingularization.LogResolution.AdditivePolynomials.UnitriangularStabilizerDensity
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {κ : Type u} [Field κ]

lemma not_isWound_of_memUnitriangularStabilizer_of_infinite {m n : ℕ} [Infinite κ] (J : Set (MvPolynomial (Fin m) κ))
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) (hst : MemUnitriangularStabilizer C J f)
    (h0 : f.map (eval 0) = 1) (hne : f ≠ 1) : ¬ IsWound J := by
  classical
  obtain ⟨a, l, hal⟩ : ∃ a l, f a l ≠ (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l := by
    by_contra h; push_neg at h; exact hne (Matrix.ext h)
  obtain ⟨v, hv⟩ : ∃ v : Fin n → κ, eval v (f a l) ≠
      eval v ((1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l) := by
    by_contra h; push_neg at h; exact hal (MvPolynomial.funext h)
  set ι := algebraMap κ (SeparableClosure κ)
  let ρ : MvPolynomial (Fin n) κ →+* Polynomial (SeparableClosure κ) :=
    eval₂Hom (Polynomial.C.comp ι) (fun j => Polynomial.C (ι (v j)) * Polynomial.X)
  have hρC : ρ.comp C = Polynomial.C.comp ι := RingHom.ext fun r => by simp [ρ]
  have h0' : (Polynomial.constantCoeff).comp ρ = ι.comp (eval 0) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  have h1' : (Polynomial.evalRingHom 1).comp ρ = ι.comp (eval v) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  intro hw
  have hst' := memUnitriangularStabilizer_map C ρ J f hst
  rw [hρC] at hst'
  have hγ0 : (f.map ρ).map (fun q => q.coeff 0) = 1 := by
    ext a' l'
    have := congrArg (fun M => M a' l') h0
    simp only [Matrix.map_apply] at this ⊢
    rw [← Polynomial.constantCoeff_apply, ← RingHom.comp_apply, h0', RingHom.comp_apply, this]
    by_cases h : a' = l' <;> simp [Matrix.one_apply, h]
  have hγ := hw _ hst' hγ0
  have := congrArg (fun M => (M a l).eval 1) hγ
  simp only [Matrix.map_apply] at this
  rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply, h1', RingHom.comp_apply] at this
  apply hv
  apply ι.injective
  rw [this]
  by_cases h : a = l <;> simp [Matrix.one_apply, h]

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
