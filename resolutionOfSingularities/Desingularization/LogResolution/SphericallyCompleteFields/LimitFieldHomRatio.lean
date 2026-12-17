import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.SphericallyCompleteFields.AdditivePolynomialPoints
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
  {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {KP : Type u} [NormedField KP] [IsUltrametricDist KP] {RP : Subring (∀ n, H n)}
  {πP : RP →+* KP} {m : ℕ}

lemma limitFieldHom_residueFieldHom_id (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) (hcP : ScaledUltralimitData H t U KP RP πP)
    (ι : ∀ n, M →+* H n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖) (k : Desingularization.NonarchimedeanAnalysis.NormResidueField M) :
    limitFieldHom hcM hcP ι hι (residueFieldHom hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k) = residueFieldHom hcP ι hι k := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective k
  rw [residueFieldHom_residue, residueFieldHom_residue, limitFieldHom_apply_proj]
  rfl

lemma map_inv_eq_inv_map {E F : Type u} [Field E] [Field F] (f : E →+* F) (X : Matrix (Fin m) (Fin m) E)
    (hX : X.det ≠ 0) : X⁻¹.map f = (X.map f)⁻¹ :=
  (Matrix.inv_eq_right_inv (map_mul_map_inv_eq_one f X (isUnit_iff_ne_zero.2 hX))).symm

theorem memUnitriangularStabilizer_frameReduction_ratio (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (hcP : ScaledUltralimitData H t U KP RP πP) (ι₁ ι₂ : ∀ n, M →+* H n)
    (hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖) (hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x) (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx)
    (hMd : ∀ a, Mx a a ≠ 0) (hMK : ∀ a, Mx a a ∈ K1) (I : Set (MvPolynomial (Fin m) M))
    (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : TotalDegreeBounded I) (τs : Matrix (Fin m) (Fin m) RP)
    (hτ : ∀ n, τs.map (evalRingHom RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹) :
    MemUnitriangularStabilizer (residueFieldHom hcP ι₁ hι₁) (frameReduction Mx I) (τs.map πP) := by
  have hfd := finiteDimensional_comap_linearSubst_span Mx hMt hMd I hIb
  obtain ⟨d, G, β, hGV, hGc, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ hfd le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGc s)
  have hGV' : ∀ s, linearSubst Mx (G s) ∈ Submodule.span M I := fun s => hGV s
  have hGsp' : ∀ Q, linearSubst Mx Q ∈ Submodule.span M I → Q = ∑ s, coeff (β s) Q • G s :=
    fun Q hQ => hGsp Q hQ
  have hI : ∀ n, ∀ P ∈ I, ∀ α, ι₁ n (P.coeff α) = ι₂ n (P.coeff α) := fun n P hP α =>
    hag n _ (hIK P hP α)
  have hφ : residueFieldHom hcP ι₂ hι₂ = residueFieldHom hcP ι₁ hι₁ :=
    RingHom.ext fun k => (residueFieldHom_eq_of_eqOn_subfield hcP K1 himm ι₁ ι₂ hι₁ hι₂ hag k).symm
  have hext := spanMap_frameReduction_eq_span (residueFieldHom hcP ι₁ hι₁) Mx I G Gt β hGt hGV' hGsp'
  have htr := fun s => linearSubst_map_residueFieldHom_mem_span hcP ι₁ ι₂ hι₁ hι₂ I hI Mx hMt hMd G Gt β hGt hGV' hGp hGsp' τs hτ s
  rw [hφ] at htr
  have hdiag : ∀ n a, ι₁ n (Mx a a) = ι₂ n (Mx a a) := fun n a => hag n _ (hMK a)
  have hm := fun n => isLowerUnitriangular_mul_inv_and_mul_eq_one hMt hMd (ι₁ n) (ι₂ n) (hdiag n)
  refine ⟨⟨fun a => ?_, fun a l hal => ?_⟩, ?_⟩
  · have : τs a a = 1 := ext_evalRingHom fun n => by
      have := congrFun (congrFun (hτ n) a) a
      rw [Matrix.map_apply] at this
      rw [this, (hm n).1.1 a, map_one]
    simp [Matrix.map_apply, this]
  · have : τs a l = 0 := ext_evalRingHom fun n => by
      have := congrFun (congrFun (hτ n) a) l
      rw [Matrix.map_apply] at this
      rw [this, (hm n).1.2 a l hal, map_zero]
    simp [Matrix.map_apply, this]
  · intro Q hQ
    rw [hext] at hQ ⊢
    have hle : Submodule.span KP (Set.range fun s =>
          map (residueFieldHom hcP ι₁ hι₁) (map (IsLocalRing.residue (normValuationSubring M)) (Gt s))) ≤
        (Submodule.span KP (Set.range fun s =>
          map (residueFieldHom hcP ι₁ hι₁) (map (IsLocalRing.residue (normValuationSubring M)) (Gt s)))).comap
          (linearSubst (τs.map πP)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      exact htr s
    exact hle hQ

theorem map_limitFieldHom_eq_ratio_mul (hcM : ScaledUltralimitData (fun _ => M) t U KM RM πM) (hcP : ScaledUltralimitData H t U KP RP πP)
    (ι₁ ι₂ : ∀ n, M →+* H n)
    (hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖) (hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖)
    (hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x) (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx)
    (hMd : ∀ a, Mx a a ≠ 0) (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    (τs : Matrix (Fin m) (Fin m) RP)
    (hτ : ∀ n, τs.map (evalRingHom RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹) :
    (A.map πM).map (limitFieldHom hcM hcP ι₁ hι₁) =
      τs.map πP * (A.map πM).map (limitFieldHom hcM hcP ι₂ hι₂) := by
  have hJ : ∀ (ι : ∀ n, M →+* H n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖),
      (A.map πM).map (limitFieldHom hcM hcP ι hι) = (A.map (componentwiseSeqHom hcM hcP ι hι)).map πP := by
    intro ι hι; ext a l; simp [Matrix.map_apply, limitFieldHom_apply_proj]
  have hR : A.map (componentwiseSeqHom hcM hcP ι₁ hι₁) = τs * A.map (componentwiseSeqHom hcM hcP ι₂ hι₂) := by
    refine matrix_ext_of_map_evalRingHom fun n => ?_
    have hc : ∀ (ι : ∀ n, M →+* H n) (hι : ∀ n x, ‖ι n x‖ = ‖x‖),
        (A.map (componentwiseSeqHom hcM hcP ι hι)).map (evalRingHom RP n) = (Mx * (Ms n)⁻¹).map (ι n) := by
      intro ι hι; rw [← hA n]; ext a l; rfl
    have hdM : Mx.det ≠ 0 := det_ne_zero_of_isLowerTriangular hMt hMd
    have hd2 : (Mx.map (ι₂ n)).det ≠ 0 := by
      have : (Mx.map (ι₂ n)).det = ι₂ n Mx.det := (RingHom.map_det _ _).symm
      rw [this]; exact (map_ne_zero _).2 hdM
    have hMs : (Ms n).map (ι₁ n) = (Ms n).map (ι₂ n) := by
      ext a l; exact hag n _ (hMsK n a l)
    have hinv : (Ms n)⁻¹.map (ι₁ n) = (Ms n)⁻¹.map (ι₂ n) := by
      rw [map_inv_eq_inv_map _ _ (hMsd n), map_inv_eq_inv_map _ _ (hMsd n), hMs]
    rw [Matrix.map_mul, hc, hτ, hc, Matrix.map_mul, Matrix.map_mul, hinv, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Mx.map (ι₁ n)), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd2),
      Matrix.mul_one]
  rw [hJ, hJ, hR, Matrix.map_mul]

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
