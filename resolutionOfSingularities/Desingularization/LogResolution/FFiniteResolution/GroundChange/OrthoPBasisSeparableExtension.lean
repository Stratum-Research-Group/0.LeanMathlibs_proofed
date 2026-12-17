import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def IsAlgClosedBaseField : Prop := ∀ κ, ForallDescentLevel k p κ fun _ _ Y => IsAlgClosed Y.T.P₀

theorem isAlgClosedBaseField : IsAlgClosedBaseField k p := by
  intro κ K P _ _ _ _ _ v G η n t s e' j hj _ _ _ Y
  have : IsAlgClosed Y.P₀ := Y.big₀.ac
  let f : Y.P₀ →+* P := (Y.i₀ : Y.P₀ →+* P)
  let g : Y.P₀ →+* Y.T.P₀ := f.codRestrict Y.T.P₀ (fun x => (Y.P₀_eq _).2 ⟨x, rfl⟩)
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => f.injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (Y.P₀_eq y).1 y.2
    exact ⟨x, Subtype.ext hx⟩
  exact IsAlgClosed.of_ringEquiv Y.P₀ Y.T.P₀ (RingEquiv.ofBijective g hg)

def GaussSectionAndNormFormula : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η n t j hj} s e' Y => e' = 0 → j = s → j < n →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
    ∀ (π : Multiplicative ℝ →* Pˣ), (∀ a, ((π a : Pˣ) : P) ∈ Y.T.P₀ ∧ ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a)) →
    ∀ (B K₂ : Subfield Y.T.K') (θ : Y.T.K') (tK : Fin j → Y.T.K') (aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K')
      (mmK : Matrix (Fin F.M) (Fin F.M) Y.T.K'),
      (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) → (∀ r l, (aK r l : P) = F.a r l) →
      (∀ a l, (mmK a l : P) = (F.A a a)⁻¹ * F.A a l) →
      (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
      IsClosed (K₂ : Set Y.T.K') → IsSeparable B θ → K₂ = B ⊔ Subfield.closure {θ} →
      (∀ x ∈ K₂, ∀ ε > 0, ∃ h : K, ‖(x : P) - η h‖ < ε) →
      (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) → (∀ a, tK a ∈ K₂) →
      ForallIsometricEmbeddingPairs K₂ (fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs tK aK (fun a => ‖F.A a a‖⁻¹) mmK i₁ i₂) →
      (∃ tK2 : Fin j → K₂, (∀ a, ((tK2 a : Y.T.K') : P) = η (t (Fin.castLE hj a))) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK2 ∧
        ∀ (c : (Fin j → Fin p) → K₂) (J : Fin j → Fin p),
          ‖monomial p (fun i => ((tK2 i : Y.T.K') : P)) J‖ * ‖((c J : Y.T.K') : P)‖ ^ p ≤
            ‖∑ I, monomial p (fun i => ((tK2 i : Y.T.K') : P)) I * ((c I : Y.T.K') : P) ^ p‖) →
      IsGaussSection (K₂.map Y.T.K'.subtype) π ∧
      (∀ (nn : ℕ) (w : Fin nn → Fin F.M → K₂.map Y.T.K'.subtype) (γ : Fin nn → ℝ), Function.Injective γ →
        ‖∑ i, ((π (Multiplicative.ofAdd (γ i)) : Pˣ) : P) * ∑ l, (w i l : P) * η (F.h l)‖ =
          ⨆ i, Real.exp (γ i) * ‖∑ l, (w i l : P) * η (F.h l)‖)

theorem isFrameDistLE_of_isFrameDistLE_diagonal_mul {E : Type u} [NormedField E] {m : ℕ} (A A'' : Matrix (Fin m) (Fin m) E) (d : Fin m → E)
    (hd : ∀ a, ‖d a‖ = 1) (h : IsFrameDistLE A'' (Matrix.diagonal d * A) 1) : IsFrameDistLE A'' A 1 := by
  have hd0 : ∀ a, d a ≠ 0 := fun a h0 => by
    have h1 := hd a
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hED : Matrix.diagonal (fun a => (d a)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a => inv_mul_cancel₀ (hd0 a))
  have hDinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun a => (d a)⁻¹) := Matrix.inv_eq_left_inv hED
  intro a l
  refine ⟨?_, ?_⟩
  · have e1 : A'' * A⁻¹ = (A'' * (Matrix.diagonal d * A)⁻¹) * Matrix.diagonal d := by
      rw [Matrix.mul_inv_rev, hDinv, Matrix.mul_assoc, Matrix.mul_assoc, hED, Matrix.mul_one]
    rw [e1, Matrix.mul_diagonal, norm_mul, hd, mul_one]
    exact (h a l).1
  · have e2 : A * A''⁻¹ = Matrix.diagonal (fun a => (d a)⁻¹) * ((Matrix.diagonal d * A) * A''⁻¹) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hED, Matrix.one_mul]
    rw [e2, Matrix.diagonal_mul, norm_mul, norm_inv, hd, inv_one, one_mul]
    exact (h a l).2

def IsOrthoPBasisBaseGenerators : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ η _ t j hj} s e' Y => e' = 0 → j = s →
  ∀ tK : Fin j → Y.T.K', (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) →
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK ∧ ∀ (c : (Fin j → Fin p) → Y.T.K') (J : Fin j → Fin p),
      ‖monomial p tK J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p tK I * c I ^ p‖

def SeparableExtensionHasOrthoPBasisOfGroundMem : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ G η _ t j hj} s e' Y => e' = 0 → j = s →
  ∀ (B K₂ : Subfield Y.T.K') (θ : Y.T.K') (tK : Fin j → Y.T.K'),
    (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) →
    (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
      {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
    IsClosed (K₂ : Set Y.T.K') → IsSeparable B θ → K₂ = B ⊔ Subfield.closure {θ} →
    (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) → (∀ a, tK a ∈ K₂) →
    (∃ tK2 : Fin j → K₂, (∀ a, ((tK2 a : Y.T.K') : P) = η (t (Fin.castLE hj a))) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK2 ∧
        ∀ (c : (Fin j → Fin p) → K₂) (J : Fin j → Fin p),
          ‖monomial p (fun i => ((tK2 i : Y.T.K') : P)) J‖ * ‖((c J : Y.T.K') : P)‖ ^ p ≤
            ‖∑ I, monomial p (fun i => ((tK2 i : Y.T.K') : P)) I * ((c I : Y.T.K') : P) ^ p‖)

def ExistsTriangularApproxInClosureSup : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η n t j hj} s e' Y => e' = 0 → j = s → j < n →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
    ∀ (π : Multiplicative ℝ →* Pˣ), (∀ a, ((π a : Pˣ) : P) ∈ Y.T.P₀ ∧ ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a)) →
    ∀ (B K₂ : Subfield Y.T.K') (θ : Y.T.K') (tK : Fin j → Y.T.K') (aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K')
      (mmK : Matrix (Fin F.M) (Fin F.M) Y.T.K'),
      (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) → (∀ r l, (aK r l : P) = F.a r l) →
      (∀ a l, (mmK a l : P) = (F.A a a)⁻¹ * F.A a l) →
      (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
      IsClosed (K₂ : Set Y.T.K') → IsSeparable B θ → K₂ = B ⊔ Subfield.closure {θ} →
      (∀ x ∈ K₂, ∀ ε > 0, ∃ h : K, ‖(x : P) - η h‖ < ε) →
      (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) → (∀ a, tK a ∈ K₂) →
      ForallIsometricEmbeddingPairs K₂ (fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs tK aK (fun a => ‖F.A a a‖⁻¹) mmK i₁ i₂) →
      (∃ tK2 : Fin j → K₂, (∀ a, ((tK2 a : Y.T.K') : P) = η (t (Fin.castLE hj a))) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK2 ∧
        ∀ (c : (Fin j → Fin p) → K₂) (J : Fin j → Fin p),
          ‖monomial p (fun i => ((tK2 i : Y.T.K') : P)) J‖ * ‖((c J : Y.T.K') : P)‖ ^ p ≤
            ‖∑ I, monomial p (fun i => ((tK2 i : Y.T.K') : P)) I * ((c I : Y.T.K') : P) ^ p‖) →
      IsGaussSection (K₂.map Y.T.K'.subtype) π →
      ∃ A'' : Matrix (Fin F.M) (Fin F.M) P,
        (∀ a l, A'' a l ∈ closure (((K₂.map Y.T.K'.subtype ⊔ Subfield.closure (Set.range fun a => ((π a : Pˣ) : P)) : Subfield P)) : Set P)) ∧
        (∀ a l, a < l → A'' a l = 0) ∧
        (∀ a, A'' a a = ((π (Multiplicative.ofAdd (Real.log ‖F.A a a‖)) : Pˣ) : P)) ∧
        IsFrameDistLE A'' (Matrix.diagonal (fun a => ((π (Multiplicative.ofAdd (Real.log ‖F.A a a‖)) : Pˣ) : P) * (F.A a a)⁻¹) * F.A) 1

theorem notWoundOfNoRemoved_of_existsTriangularApproxInClosureSup (hPi : ExistsSectionOfIsAlgClosed.{u}) (hK2 : ExistsSeparableSubfieldPairCondition k p) (hPB : SeparableExtensionHasOrthoPBasisOfGroundMem k p) (hT : GaussSectionAndNormFormula k p)
    (hD : ExistsTriangularApproxInClosureSup k p) (hS3 : NoLowerTriangularFrameNearOfGaussCompositumClosure k p) : NotWoundOfNoRemoved k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW
  obtain ⟨π, hπ⟩ := hPi P Y.T.P₀ (isAlgClosedBaseField k p .top K P v G η n t s e' j hj hη hF hsj Y) Y.T.P₀_onto
  have htK : ∀ a : Fin j, η (t (Fin.castLE hj a)) ∈ Y.T.K' := fun a =>
    Y.T.B₀_le _ (by rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj a, a.2, rfl⟩)
  let tK : Fin j → Y.T.K' := fun a => ⟨_, htK a⟩
  let aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K' := Matrix.of fun r l => ⟨F.a r l, F.a_mem r l⟩
  let mmK : Matrix (Fin F.M) (Fin F.M) Y.T.K' := Matrix.of fun a l =>
    ⟨(F.A a a)⁻¹ * F.A a l, Y.T.K'.mul_mem (Y.T.K'.inv_mem (F.A_mem a a)) (F.A_mem a l)⟩
  let S : Set Y.T.K' := {y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
    {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}
  let B : Subfield Y.T.K' := (Subfield.closure S).topologicalClosure
  have hB : (B : Set Y.T.K') = closure ((Subfield.closure S : Subfield Y.T.K') : Set Y.T.K') := rfl
  have h1 := hK2 K P v G η n t s e' j hj hη hF hsj Y he hjs hDk F Δ hO hW B tK aK mmK (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) hB
  obtain ⟨K₂, θ, hcl, hsep, hK₂, happ, hkap, htK2, hZC⟩ := h1
  have h5 := hPB K P v G η n t s e' j hj hη hF hsj Y he hjs B K₂ θ tK (fun _ => rfl) hB hcl hsep hK₂ hkap htK2
  have hT' := hT K P v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW π hπ B K₂ θ tK aK mmK
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hB hcl hsep hK₂ happ hkap htK2 hZC h5
  obtain ⟨A'', hA1, hA2, hA3, hA4⟩ := hD K P v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW π hπ
    B K₂ θ tK aK mmK (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hB hcl hsep hK₂ happ hkap htK2 hZC h5 hT'.1
  have hd : ∀ a, ‖((π (Multiplicative.ofAdd (Real.log ‖F.A a a‖)) : Pˣ) : P) * (F.A a a)⁻¹‖ = 1 := by
    intro a
    have h0 : 0 < ‖F.A a a‖ := norm_pos_iff.2 (F.diag a).2
    rw [norm_mul, (hπ _).2, toAdd_ofAdd, Real.exp_log h0, norm_inv, mul_inv_cancel₀ h0.ne']
  refine hS3 K P v G η n t s e' j hj hη hF hsj Y he hjs hjn F hO (K₂.map Y.T.K'.subtype) π A'' ?_ ?_ hπ hT'.1
    hT'.2 hA1 (fun a => by rw [hA3 a]; exact Units.ne_zero _) hA2 (isFrameDistLE_of_isFrameDistLE_diagonal_mul F.A A'' _ hd hA4)
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rintro _ ⟨x, hx, rfl⟩
    exact happ x hx

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
