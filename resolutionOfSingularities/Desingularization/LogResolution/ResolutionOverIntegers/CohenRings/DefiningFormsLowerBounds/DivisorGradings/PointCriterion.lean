import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DerivativeLinearForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift MvPolynomial NNReal Matrix
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.CotangentGradient (untiltRingValuation untiltRingValuation_apply untiltRingValuation_le_one cotangentClass_congr cotangentClass_zero)
universe u

theorem pointCriterion_of_isLocalRing (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : PointwiseLinearPartLowerBound Λ p κ red s t φ := by
  intro hB D hDual O _ _ _ V n N m' c j hj Φ jΛ b J qE bT Tt qT F qF g qg ψ ccc hC hD hdim hjΛ hE hTay hT hF hvan hg hg0 hθ hcc
  classical
  have : IsDomain (UntiltRing V (MvPowerSeries.constantCoeff Φ)) := (hC (MvPowerSeries.constantCoeff Φ) hD).2.1
  have h0 : (MvPowerSeries.constantCoeff Φ) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.ne_zero_of_isDistinguished V hD
  set jT := teichmullerEval jΛ (fun i => b (Fin.natAdd (e + m) i)) with hjT
  have hx : ∀ i, jT (polynomialCoordinates s t N i) = WittVector.teichmuller p (b i) := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [hjT, teichmullerEvalHom, polynomialCoordinates, hjΛ]
    · simp [hjT, teichmullerEvalHom, polynomialCoordinates]
  have hE' : ∀ i, MvPowerSeries.constantCoeff (J (polynomialCoordinates s t N i)) = jT (polynomialCoordinates s t N i) + qE i * MvPowerSeries.constantCoeff Φ :=
    fun i => by rw [hx, hE]
  let I : Ideal (MvPowerSeries (Fin n) (WittVector p O)) :=
    (Ideal.span {MvPowerSeries.constantCoeff Φ}).comap MvPowerSeries.constantCoeff
  have hε : ∀ i : Fin (e + m), J (polynomialCoordinates s t N (Fin.castAdd N i)) - MvPowerSeries.C (jΛ (Fin.append s t i)) ∈ I := fun i => by
    rw [Ideal.mem_comap, map_sub, hE, MvPowerSeries.constantCoeff_C, hjΛ, add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hag : (Ideal.Quotient.mk (Ideal.span {MvPowerSeries.constantCoeff Φ})).comp (MvPowerSeries.constantCoeff.comp J) =
      (Ideal.Quotient.mk (Ideal.span {MvPowerSeries.constantCoeff Φ})).comp jT := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have hle : Ideal.span {MvPowerSeries.C (MvPowerSeries.constantCoeff Φ)} ⊔ Ideal.span (Set.range fun i : Fin (e + m) =>
          J (polynomialCoordinates s t N (Fin.castAdd N i)) - MvPowerSeries.C (jΛ (Fin.append s t i))) ^ 2 ≤ I :=
        sup_le ((Ideal.span_singleton_le_iff_mem _).2 (by
          rw [Ideal.mem_comap, MvPowerSeries.constantCoeff_C]; exact Ideal.mem_span_singleton_self _))
        ((Ideal.pow_le_self two_ne_zero).trans (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hε i)))
      have h1 := hle (hTay a)
      have h2 := I.add_mem h1 (I.sum_mem fun i (_ : i ∈ Finset.univ) => I.mul_mem_left (MvPowerSeries.C (jΛ (D i a))) (hε i))
      rw [sub_add_cancel, Ideal.mem_comap, map_sub, MvPowerSeries.constantCoeff_C] at h2
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq]
      simpa [hjT, teichmullerEvalHom] using h2
    · intro i
      have h1 := hE' (Fin.natAdd (e + m) i)
      rw [polynomialCoordinates, Fin.append_right] at h1
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq, h1, add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hdv : ∀ G, MvPowerSeries.constantCoeff Φ ∣ MvPowerSeries.constantCoeff (J G) - jT G := fun G =>
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (RingHom.congr_fun hag G))
  choose r hr hrθ using fun k : Fin c =>
    DerivationLinearForm.exists_constantCoeff_eq_mul_class_eq_mulVec V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasisPair_append_of_frobeniusLiftBase hB) hDual Φ hD jT J qE Tt qT hE' hdv (F k) (qF k) (hF k)
  let pad : Fin c → Fin (e + m + N + 1 + m') → UntiltRing V (MvPowerSeries.constantCoeff Φ) := fun k => Fin.append (gradientVector V (MvPowerSeries.constantCoeff Φ) jT D (F k) (qF k)) 0
  let Vm : Matrix (Fin (e + m + N + 1 + m')) (Fin j) (UntiltRing V (MvPowerSeries.constantCoeff Φ)) := Matrix.of fun a k' => pad (Fin.castLE hj.le k') a
  let w := pad ⟨j, hj⟩
  have hθV : (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentMatrix V Φ (fun i => J (polynomialCoordinates s t N i)) qE Tt qT) * Vm = 0 := by
    ext a k'
    have h2 := cotangentClass_congr V Φ _ 0 (r (Fin.castLE hj.le k')) 0 h0 (hr _) (by simp)
      (by rw [sub_zero]; exact hvan _ (by simp))
    rw [cotangentClass_zero, hrθ] at h2
    have h3 := congrFun h2 a
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Vm, pad] using h3
  have hw : (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentMatrix V Φ (fun i => J (polynomialCoordinates s t N i)) qE Tt qT) *ᵥ w = Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentClass V Φ g qg := by
    rw [← hrθ ⟨j, hj⟩]
    exact (cotangentClass_congr V Φ g _ qg _ h0 hg0 (hr _) hg).symm
  have hBw : ∀ k, untiltRingValuation V (MvPowerSeries.constantCoeff Φ) hC hD (((Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentMatrix V Φ (fun i => J (polynomialCoordinates s t N i)) qE Tt qT) *ᵥ w) k) ≤
      linearPartNorm V (MvPowerSeries.constantCoeff Φ) (g - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) qg * Φ) := by
    intro k
    rw [hw, untiltRingValuation_apply]
    unfold Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentClass
    rw [(hC (MvPowerSeries.constantCoeff Φ) hD).1]
    exact Finset.le_sup (f := fun i => untiltNorm V (MvPowerSeries.constantCoeff Φ) (MvPowerSeries.coeff (Finsupp.single i 1)
      (g - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) qg * Φ))) (Finset.mem_univ k)
  unfold wedgeNorm
  obtain ⟨σ, -, hs⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (j + 1) → Fin (e + m + N + 1)))
    Finset.univ_nonempty (fun σ : Fin (j + 1) → Fin (e + m + N + 1) => untiltRingNorm V (MvPowerSeries.constantCoeff Φ) (Matrix.det (Matrix.of fun x y =>
      gradientVector V (MvPowerSeries.constantCoeff Φ) jT D (F (Fin.castLE hj y)) (qF (Fin.castLE hj y)) (σ x))))
  rw [hs]
  have key := Desingularization.LogResolution.ExistenceOfResolution.AppendColumnDeterminant.valuation_mul_det_submatrix_appendColumn_le (untiltRingValuation V (MvPowerSeries.constantCoeff Φ) hC hD) (untiltRingValuation_le_one V (MvPowerSeries.constantCoeff Φ) hC hD) hdim (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentMatrix V Φ (fun i => J (polynomialCoordinates s t N i)) qE Tt qT) ψ ccc hcc hθ Vm hθV w
    _ 1 hBw (fun t => untiltRingValuation_le_one V (MvPowerSeries.constantCoeff Φ) hC hD _) (Fin.castAdd m' ∘ σ)
  have e1 : Fin.castLE hj (Fin.last j) = ⟨j, hj⟩ := Fin.ext (by simp)
  have e2 : ∀ k' : Fin j, Fin.castLE hj (Fin.castSucc k') = Fin.castLE hj.le k' := fun k' => Fin.ext (by simp)
  have hdet : (Matrix.of fun x y => gradientVector V (MvPowerSeries.constantCoeff Φ) jT D (F (Fin.castLE hj y)) (qF (Fin.castLE hj y)) (σ x)) =
      (Desingularization.LogResolution.ExistenceOfResolution.AppendColumnDeterminant.appendColumn Vm w).submatrix (Fin.castAdd m' ∘ σ) id := by
    ext x y
    induction y using Fin.lastCases with
    | last => simp [Desingularization.LogResolution.ExistenceOfResolution.AppendColumnDeterminant.appendColumn, e1, w, pad]
    | cast k' => simp [Desingularization.LogResolution.ExistenceOfResolution.AppendColumnDeterminant.appendColumn, e2, Vm, pad]
  rw [hdet, mul_one] at *
  exact key

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
