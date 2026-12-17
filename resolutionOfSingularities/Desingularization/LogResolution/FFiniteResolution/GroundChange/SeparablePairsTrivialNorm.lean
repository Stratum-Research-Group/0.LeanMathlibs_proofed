import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairsOfRestrictedPairs
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationCoeffTensor
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationGap
import Desingularization.LogResolution.IsometricExtensions.ClosedFieldRange
import Desingularization.LogResolution.FFiniteResolution.GroundChange.DenseAdjoin
open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

namespace RelationCoeffsAgreement

variable {N : Type u} [NormedField N] {j m M1 : ℕ}

theorem matrix_map_inv {R S : Type u} [Field R] [Field S] (f : R →+* S)
    (M : Matrix (Fin m) (Fin m) R) : (M.map f)⁻¹ = M⁻¹.map f := by
  by_cases h : IsUnit M.det
  · apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ h, Matrix.map_one _ (map_zero f) (map_one f)]
  · have h2 : ¬ IsUnit (M.map f).det := by
      have : (M.map f).det = f M.det := (RingHom.map_det f M).symm
      rw [this, isUnit_iff_ne_zero, map_ne_zero]
      rw [isUnit_iff_ne_zero] at h; exact h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h2]
    ext a b; simp

theorem pairAgreesWithRelationCoeffs_isometry_comp_iff {Ω Ω' : Type u} [NormedField Ω] [NormedField Ω'] (t : Fin j → N)
    (a : Matrix (Fin M1) (Fin m) N) (c : Fin m → ℝ) (mm : Matrix (Fin m) (Fin m) N) (i₁ i₂ : N →+* Ω)
    (g : Ω →+* Ω') (hg : ∀ x, ‖g x‖ = ‖x‖) :
    PairAgreesWithRelationCoeffs t a c mm (g.comp i₁) (g.comp i₂) ↔ PairAgreesWithRelationCoeffs t a c mm i₁ i₂ := by
  have key : ∀ (k₁ k₂ : N →+* Ω) (x y : Fin m),
      ‖(mm.map (g.comp k₁) * (mm.map (g.comp k₂))⁻¹) x y‖ = ‖(mm.map k₁ * (mm.map k₂)⁻¹) x y‖ := by
    intro k₁ k₂ x y
    have e : mm.map (g.comp k₁) * (mm.map (g.comp k₂))⁻¹ = (mm.map k₁ * (mm.map k₂)⁻¹).map g := by
      have e1 : ∀ k : N →+* Ω, mm.map (g.comp k) = (mm.map k).map g := fun k => by ext; rfl
      rw [e1, e1, matrix_map_inv, ← Matrix.map_mul]
    rw [e, Matrix.map_apply, hg]
  simp only [PairAgreesWithRelationCoeffs, PairAgreesWithWeightedTransition, RingHom.comp_apply, key, g.injective.eq_iff]

theorem pairAgreesWithRelationCoeffs_symm {Ω : Type u} [NormedField Ω] {t : Fin j → N} {a : Matrix (Fin M1) (Fin m) N}
    {c : Fin m → ℝ} {mm : Matrix (Fin m) (Fin m) N} {i₁ i₂ : N →+* Ω} (h : PairAgreesWithRelationCoeffs t a c mm i₁ i₂) :
    PairAgreesWithRelationCoeffs t a c mm i₂ i₁ :=
  ⟨⟨fun x => (h.1.1 x).symm, h.1.2.2, h.1.2.1⟩, fun r l => (h.2 r l).symm⟩

theorem norm_mul_apply_le_div {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (c : Fin m → ℝ)
    (hc : ∀ a, 0 ≤ c a) (X Y : Matrix (Fin m) (Fin m) Ω) (hX : ∀ a b, ‖X a b‖ ≤ c a / c b)
    (hY : ∀ a b, ‖Y a b‖ ≤ c a / c b) (a l : Fin m) : ‖(X * Y) a l‖ ≤ c a / c l := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg (hc a) (hc l)) fun b _ => ?_
  rw [norm_mul]
  calc ‖X a b‖ * ‖Y b l‖ ≤ (c a / c b) * (c b / c l) :=
        mul_le_mul (hX a b) (hY b l) (norm_nonneg _) (div_nonneg (hc a) (hc b))
    _ ≤ c a / c l := by
      rcases eq_or_ne (c b) 0 with h | h
      · rw [h, div_zero, zero_mul]; exact div_nonneg (hc a) (hc l)
      · exact le_of_eq (by field_simp)

theorem pairAgreesWithRelationCoeffs_trans {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {t : Fin j → N}
    {a : Matrix (Fin M1) (Fin m) N} {c : Fin m → ℝ} (hc : ∀ x, 0 ≤ c x) {mm : Matrix (Fin m) (Fin m) N}
    {i₁ i₂ i₃ : N →+* Ω} (h₁ : PairAgreesWithRelationCoeffs t a c mm i₁ i₂) (h₂ : PairAgreesWithRelationCoeffs t a c mm i₂ i₃) : PairAgreesWithRelationCoeffs t a c mm i₁ i₃ := by
  have hdet : ∀ i : N →+* Ω, (mm.map i).det = i mm.det := fun i => (RingHom.map_det i mm).symm
  have fac : ∀ k₁ k₂ k₃ : N →+* Ω, mm.map k₁ * (mm.map k₃)⁻¹ = (mm.map k₁ * (mm.map k₂)⁻¹) * (mm.map k₂ * (mm.map k₃)⁻¹) ∨
      mm.map k₁ * (mm.map k₃)⁻¹ = 0 := by
    intro k₁ k₂ k₃
    by_cases hm : mm.det = 0
    · right
      rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet, hm, map_zero]; exact not_isUnit_zero), Matrix.mul_zero]
    · left
      have hu : IsUnit (mm.map k₂).det := by rw [hdet, isUnit_iff_ne_zero, map_ne_zero]; exact hm
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mm.map k₂)⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  refine ⟨⟨fun x => (h₁.1.1 x).trans (h₂.1.1 x), fun x y => ?_, fun x y => ?_⟩, fun r l => (h₁.2 r l).trans (h₂.2 r l)⟩
  · rcases fac i₁ i₂ i₃ with e | e
    · rw [e]; exact norm_mul_apply_le_div c hc _ _ h₁.1.2.1 h₂.1.2.1 x y
    · rw [e]; simpa using div_nonneg (hc x) (hc y)
  · rcases fac i₃ i₂ i₁ with e | e
    · rw [e]; exact norm_mul_apply_le_div c hc _ _ h₂.1.2.2 h₁.1.2.2 x y
    · rw [e]; simpa using div_nonneg (hc x) (hc y)

theorem pairAgreesWithRelationCoeffs_ringEquiv_trans_comp {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {t : Fin j → N}
    {a : Matrix (Fin M1) (Fin m) N} {c : Fin m → ℝ} (hc : ∀ x, 0 ≤ c x) {mm : Matrix (Fin m) (Fin m) N}
    (ψ : N →+* Ω) (h₁ h₂ : Ω ≃+* Ω) (hi₁ : ∀ y, ‖h₁ y‖ = ‖y‖) (hZ₁ : PairAgreesWithRelationCoeffs t a c mm ψ ((h₁ : Ω →+* Ω).comp ψ))
    (hZ₂ : PairAgreesWithRelationCoeffs t a c mm ψ ((h₂ : Ω →+* Ω).comp ψ)) : PairAgreesWithRelationCoeffs t a c mm ψ (((h₂.trans h₁ : Ω ≃+* Ω) : Ω →+* Ω).comp ψ) := by
  have h3 := (pairAgreesWithRelationCoeffs_isometry_comp_iff t a c mm ψ ((h₂ : Ω →+* Ω).comp ψ) (h₁ : Ω →+* Ω) hi₁).2 hZ₂
  exact pairAgreesWithRelationCoeffs_trans hc hZ₁ h3

theorem pairAgreesWithRelationCoeffs_symm_comp {Ω : Type u} [NormedField Ω] {t : Fin j → N}
    {a : Matrix (Fin M1) (Fin m) N} {c : Fin m → ℝ} {mm : Matrix (Fin m) (Fin m) N}
    (ψ : N →+* Ω) (h : Ω ≃+* Ω) (hs : ∀ y, ‖h.symm y‖ = ‖y‖) (hZ : PairAgreesWithRelationCoeffs t a c mm ψ ((h : Ω →+* Ω).comp ψ)) :
    PairAgreesWithRelationCoeffs t a c mm ψ ((h.symm : Ω →+* Ω).comp ψ) := by
  have h3 := (pairAgreesWithRelationCoeffs_isometry_comp_iff t a c mm ψ ((h : Ω →+* Ω).comp ψ) (h.symm : Ω →+* Ω) hs).2 hZ
  have e : ((h.symm : Ω →+* Ω).comp ((h : Ω →+* Ω).comp ψ)) = ψ := by
    ext y; simp
  rw [e] at h3
  exact pairAgreesWithRelationCoeffs_symm h3

theorem pairAgreesWithRelationCoeffs_of_eq_on_coeffs {Ω : Type u} [NormedField Ω] {t : Fin j → N} {a : Matrix (Fin M1) (Fin m) N}
    {c : Fin m → ℝ} (hc : ∀ x, 0 < c x) {mm : Matrix (Fin m) (Fin m) N} (i₁ i₂ : N →+* Ω)
    (ht : ∀ x, i₁ (t x) = i₂ (t x)) (ha : ∀ r l, i₁ (a r l) = i₂ (a r l)) (hm : ∀ x y, i₁ (mm x y) = i₂ (mm x y)) :
    PairAgreesWithRelationCoeffs t a c mm i₁ i₂ := by
  have e : mm.map i₁ = mm.map i₂ := by ext x y; exact hm x y
  have key : ∀ x y, ‖(mm.map i₂ * (mm.map i₂)⁻¹) x y‖ ≤ c x / c y := by
    intro x y
    by_cases hu : IsUnit (mm.map i₂).det
    · rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
      split_ifs with hxy
      · subst hxy; rw [norm_one, div_self (hc x).ne']
      · rw [norm_zero]; exact div_nonneg (hc x).le (hc y).le
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.mul_zero, Matrix.zero_apply, norm_zero]
      exact div_nonneg (hc x).le (hc y).le
  exact ⟨⟨ht, fun x y => by rw [e]; exact key x y, fun x y => by rw [e]; exact key x y⟩, ha⟩

theorem pairAgreesWithRelationCoeffs_comp_iff_map {N' Ω : Type u} [NormedField N'] [NormedField Ω] (f : N →+* N') (t : Fin j → N)
    (a : Matrix (Fin M1) (Fin m) N) (c : Fin m → ℝ) (mm : Matrix (Fin m) (Fin m) N) (i₁ i₂ : N' →+* Ω) :
    PairAgreesWithRelationCoeffs t a c mm (i₁.comp f) (i₂.comp f) ↔ PairAgreesWithRelationCoeffs (fun x => f (t x)) (a.map f) c (mm.map f) i₁ i₂ := Iff.rfl

theorem pairAgreesWithRelationCoeffs_cast_iff {Ω : Type u} [NormedField Ω] {j' m' M1' : ℕ} (hj : j' = j) (hm : m' = m) (hM : M1' = M1)
    (t : Fin j → N) (t' : Fin j' → N) (ht : ∀ x, t' x = t (Fin.cast hj x))
    (a : Matrix (Fin M1) (Fin m) N) (a' : Matrix (Fin M1') (Fin m') N)
    (ha : ∀ r l, a' r l = a (Fin.cast hM r) (Fin.cast hm l)) (c : Fin m → ℝ) (c' : Fin m' → ℝ)
    (hc : ∀ x, c' x = c (Fin.cast hm x)) (mm : Matrix (Fin m) (Fin m) N) (mm' : Matrix (Fin m') (Fin m') N)
    (hmm : ∀ x y, mm' x y = mm (Fin.cast hm x) (Fin.cast hm y)) (i₁ i₂ : N →+* Ω) :
    PairAgreesWithRelationCoeffs t' a' c' mm' i₁ i₂ ↔ PairAgreesWithRelationCoeffs t a c mm i₁ i₂ := by
  subst hj hm hM
  have e1 : t' = t := funext fun x => by rw [ht]; rfl
  have e2 : a' = a := by ext r l; rw [ha]; rfl
  have e3 : c' = c := funext fun x => by rw [hc]; rfl
  have e4 : mm' = mm := by ext x y; rw [hmm]; rfl
  subst e1 e2 e3 e4
  exact Iff.rfl

end RelationCoeffsAgreement

namespace RelationCoeffsAgreement

theorem adjoin_toSubfield_eq_sup_closure {N : Type u} [Field N] (B : Subfield N) (θ : N) :
    (IntermediateField.adjoin B {θ}).toSubfield = B ⊔ Subfield.closure {θ} := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
  congr 1
  have : Set.range (algebraMap B N) = (B : Set N) := by
    ext x; exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [this, Subfield.closure_eq]

theorem exists_isSeparable_eq_sup_closure_of_le {N : Type u} [Field N] (B K₂ : Subfield N) (θ₁ : N) (hs : IsSeparable B θ₁)
    (hBK : B ≤ K₂) (hK : K₂ ≤ B ⊔ Subfield.closure {θ₁}) :
    ∃ θ : N, IsSeparable B θ ∧ K₂ = B ⊔ Subfield.closure {θ} := by
  let I₁ : IntermediateField B N := IntermediateField.adjoin B {θ₁}
  let I₂ : IntermediateField B N := K₂.toIntermediateField fun b => hBK b.2
  have : FiniteDimensional B I₁ := IntermediateField.adjoin.finiteDimensional hs.isIntegral
  have : Algebra.IsSeparable B I₁ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable B N).2 hs
  have hle : I₂ ≤ I₁ := by
    intro x hx
    have : x ∈ (I₁.toSubfield) := by
      show x ∈ (IntermediateField.adjoin B {θ₁}).toSubfield
      rw [adjoin_toSubfield_eq_sup_closure]; exact hK hx
    exact this
  let ι : I₂ →ₐ[B] I₁ := IntermediateField.inclusion hle
  have : FiniteDimensional B I₂ :=
    Module.Finite.of_injective ι.toLinearMap (IntermediateField.inclusion_injective hle)
  have : Algebra.IsSeparable B I₂ := Algebra.IsSeparable.of_algHom B I₁ ι
  obtain ⟨α, hα⟩ := Field.exists_primitive_element B I₂
  refine ⟨(α : N), ?_, ?_⟩
  · have h1 : IsSeparable B α := Algebra.IsSeparable.isSeparable B α
    have h2 : minpoly B (I₂.val α) = minpoly B α := minpoly.algHom_eq I₂.val Subtype.val_injective α
    unfold IsSeparable at h1 ⊢
    rw [show (α : N) = I₂.val α from rfl, h2]; exact h1
  · have h3 : IntermediateField.adjoin B {(α : N)} = I₂ := by
      have := IntermediateField.adjoin_map B {α} I₂.val
      rw [hα, Set.image_singleton] at this
      change IntermediateField.adjoin B {I₂.val α} = I₂
      rw [← this]
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
    rw [← adjoin_toSubfield_eq_sup_closure, h3]
    rfl

theorem isClosed_sup_closure_of_isIntegral {Kb : Type u} [NormedField Kb] [CompleteSpace Kb] (Kc : Subfield Kb)
    (hc : IsClosed (Kc : Set Kb)) (h : ∃ x ∈ Kc, 1 < ‖x‖) {θ : Kb} (hθ : IsIntegral Kc θ) :
    IsClosed ((Kc ⊔ Subfield.closure {θ} : Subfield Kb) : Set Kb) := by
  rw [← adjoin_toSubfield_eq_sup_closure]
  exact Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz.isClosed_adjoin_of_isIntegral Kc hc h hθ

end RelationCoeffsAgreement

namespace RelationCoeffsAgreement

set_option maxHeartbeats 800000 in
theorem pairAgreesWithRelationCoeffs_of_eq_on_inf {N : Type u} [NormedField N] [IsUltrametricDist N] [CompleteSpace N] {j m M1 : ℕ}
    (t : Fin j → N) (a : Matrix (Fin M1) (Fin m) N) (c : Fin m → ℝ) (hc : ∀ x, 0 ≤ c x)
    (mm : Matrix (Fin m) (Fin m) N) (B : Subfield N) (θ₁ : N) (hsep : IsSeparable B θ₁)
    (hcl : IsClosed ((B ⊔ Subfield.closure {θ₁} : Subfield N) : Set N))
    (hAP : ForallIsometricEmbeddingPairs (B ⊔ Subfield.closure {θ₁}) fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs t a c mm i₁ i₂)
    (L : Subfield N) (hLcl : IsClosed (L : Set N)) (hBL : B ≤ L)
    (hPairsAgreeCoeffs : ForallIsometricEmbeddingPairs L fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs t a c mm i₁ i₂) (hGaloisExtendsIsometric : GaloisAutomorphismExtendsIsometrically.{u})
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (hQ : Desingularization.LogResolution.FiberSystems.IsMaximalValuedField Q)
    (ψ₁ ψ₂ : N →+* Q) (hiso : ∀ x, ‖ψ₁ x‖ = ‖x‖ ∧ ‖ψ₂ x‖ = ‖x‖)
    (hag : ∀ x ∈ (B ⊔ Subfield.closure {θ₁}) ⊓ L, ψ₁ x = ψ₂ x) :
    PairAgreesWithRelationCoeffs t a c mm ψ₁ ψ₂ := by
  classical
  have := hQ.ac
  set K₁ : Subfield N := B ⊔ Subfield.closure {θ₁} with hK₁
  letI : Algebra B Q := (ψ₁.comp B.subtype).toAlgebra
  have hψ₂B : ∀ b : B, ψ₂ b = ψ₁ b := fun b =>
    (hag b ⟨(le_sup_left : B ≤ K₁) b.2, hBL b.2⟩).symm
  let f₁ : N →ₐ[B] Q := { ψ₁ with commutes' := fun b => rfl }
  let f₂ : N →ₐ[B] Q := { ψ₂ with commutes' := fun b => hψ₂B b }
  have hint : IsIntegral B θ₁ := hsep.isIntegral
  have hpol0 : minpoly B θ₁ ≠ 0 := minpoly.ne_zero hint
  have hmp : ∀ f : N →ₐ[B] Q, minpoly B (f θ₁) = minpoly B θ₁ := fun f =>
    minpoly.algHom_eq f f.toRingHom.injective θ₁
  have hroot : ∀ f : N →ₐ[B] Q, f θ₁ ∈ (minpoly B θ₁).rootSet Q := fun f => by
    rw [Polynomial.mem_rootSet']
    exact ⟨Polynomial.map_ne_zero hpol0, by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  let E : IntermediateField B Q := IntermediateField.adjoin B ((minpoly B θ₁).rootSet Q)
  haveI : Polynomial.IsSplittingField B E (minpoly B θ₁) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional B E := Polynomial.IsSplittingField.finiteDimensional E (minpoly B θ₁)
  haveI : IsGalois B E := IsGalois.of_separable_splitting_field (p := minpoly B θ₁) hsep
  let xθ : E := ⟨f₁ θ₁, IntermediateField.subset_adjoin B _ (hroot f₁)⟩
  let yθ : E := ⟨f₂ θ₁, IntermediateField.subset_adjoin B _ (hroot f₂)⟩
  have hmpE : ∀ z : E, minpoly B z = minpoly B (z : Q) := fun z =>
    (minpoly.algHom_eq E.val Subtype.val_injective z).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : E ≃ₐ[B] E, σ xθ = yθ := by
    have h : minpoly B yθ = minpoly B xθ := by
      rw [hmpE, hmpE]; exact (hmp f₂).trans (hmp f₁).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit E).1 h
    exact ⟨σ, hσ⟩
  have hK₁adj : ∀ y : N, y ∈ K₁ ↔ y ∈ IntermediateField.adjoin B {θ₁} := by
    intro y
    change y ∈ K₁ ↔ y ∈ (IntermediateField.adjoin B {θ₁}).toSubfield
    rw [adjoin_toSubfield_eq_sup_closure]
  have hσa : ∀ q : Polynomial B, σ (Polynomial.aeval xθ q) = Polynomial.aeval yθ q := fun q => by
    rw [← hσ]; exact (Polynomial.aeval_algHom_apply σ.toAlgHom xθ q).symm
  have hrs : ∀ r s : Polynomial B,
      ((Polynomial.aeval xθ r / Polynomial.aeval xθ s : E) : Q) =
        ψ₁ (Polynomial.aeval θ₁ r / Polynomial.aeval θ₁ s) ∧
      ((σ (Polynomial.aeval xθ r / Polynomial.aeval xθ s) : E) : Q) =
        ψ₂ (Polynomial.aeval θ₁ r / Polynomial.aeval θ₁ s) := by
    intro r s
    constructor
    · change E.val (Polynomial.aeval xθ r / Polynomial.aeval xθ s) =
        f₁ (Polynomial.aeval θ₁ r / Polynomial.aeval θ₁ s)
      rw [map_div₀, map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
        ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
      rfl
    · change E.val (σ (Polynomial.aeval xθ r / Polynomial.aeval xθ s)) =
        f₂ (Polynomial.aeval θ₁ r / Polynomial.aeval θ₁ s)
      rw [map_div₀, map_div₀, map_div₀, hσa, hσa,
        ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
        ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
      rfl
  have P1 : ∀ y ∈ K₁, ∃ z : E, z ∈ IntermediateField.adjoin B {xθ} ∧ (z : Q) = ψ₁ y ∧
      ((σ z : E) : Q) = ψ₂ y := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff B y).1 ((hK₁adj y).1 hy)
    exact ⟨_, (IntermediateField.mem_adjoin_simple_iff B _).2 ⟨r, s, rfl⟩, hrs r s⟩
  have P2 : ∀ z ∈ IntermediateField.adjoin B {xθ}, ∃ y ∈ K₁, (z : Q) = ψ₁ y ∧ ((σ z : E) : Q) = ψ₂ y := by
    intro z hz
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff B z).1 hz
    exact ⟨_, (hK₁adj _).2 ((IntermediateField.mem_adjoin_simple_iff B _).2 ⟨r, s, rfl⟩), hrs r s⟩
  have hψiso : Isometry ψ₁ := AddMonoidHomClass.isometry_of_norm ψ₁ fun x => (hiso x).1
  let LQ : Subfield Q := L.map ψ₁
  have hLQcl : IsClosed (LQ : Set Q) := by
    rw [Subfield.coe_map]
    exact ((isComplete_image_iff hψiso.isUniformInducing).2 hLcl.isComplete).isClosed
  have hLQ : ∀ y : N, ψ₁ y ∈ LQ ↔ y ∈ L := by
    intro y
    constructor
    · rintro ⟨y', hy', he⟩
      rw [ψ₁.injective he] at hy'; exact hy'
    · intro hy; exact ⟨y, hy, rfl⟩
  have hBQ : ∀ b : B, algebraMap B Q b ∈ LQ := fun b => (hLQ b).2 (hBL b.2)
  let EL : IntermediateField B E :=
    (LQ.comap (E.val : E →+* Q)).toIntermediateField fun b => hBQ b
  let K1E : IntermediateField B E := IntermediateField.adjoin B {xθ}
  have hσfix : σ ∈ (K1E ⊓ EL).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    obtain ⟨y, hy, hzy, hσy⟩ := P2 z hz.1
    have hyL : y ∈ L := (hLQ y).1 (hzy ▸ hz.2)
    apply Subtype.ext
    rw [hσy, hzy]
    exact (hag y ⟨hy, hyL⟩).symm
  have hsup : (K1E ⊓ EL).fixingSubgroup = K1E.fixingSubgroup ⊔ EL.fixingSubgroup := by
    have := (IsGalois.intermediateFieldEquivSubgroup (F := B) (E := E)).map_inf K1E EL
    rw [IsGalois.intermediateFieldEquivSubgroup_apply, IsGalois.intermediateFieldEquivSubgroup_apply,
      IsGalois.intermediateFieldEquivSubgroup_apply, ← toDual_sup] at this
    exact OrderDual.toDual.injective this
  have hσmem : σ ∈ Subgroup.closure ((K1E.fixingSubgroup : Set (E ≃ₐ[B] E)) ∪ EL.fixingSubgroup) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, ← hsup]; exact hσfix
  have hL₁cl : IsClosed ((K₁.map ψ₁ : Subfield Q) : Set Q) := by
    rw [Subfield.coe_map]
    exact ((isComplete_image_iff hψiso.isUniformInducing).2 hcl.isComplete).isClosed
  have hgood : ∀ g ∈ Subgroup.closure ((K1E.fixingSubgroup : Set (E ≃ₐ[B] E)) ∪ EL.fixingSubgroup),
      ∃ h : Q ≃+* Q, (∀ y, ‖h y‖ = ‖y‖) ∧ (∀ x : E, h x = ((g x : E) : Q)) ∧
        PairAgreesWithRelationCoeffs t a c mm ψ₁ ((h : Q →+* Q).comp ψ₁) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with hg | hg
      · rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg
        obtain ⟨h, hiso', hE, hL⟩ := hGaloisExtendsIsometric Q hQ B (K₁.map ψ₁) E
          (by rintro _ ⟨b, rfl⟩; exact ⟨(b : N), (le_sup_left : B ≤ K₁) b.2, rfl⟩) hL₁cl
          inferInstance inferInstance g (by
            rintro x ⟨y, hy, hxy⟩
            obtain ⟨z, hz, hzy, -⟩ := P1 y hy
            have : x = z := Subtype.ext (by rw [hzy]; exact hxy.symm)
            rw [this]; exact hg z hz)
        refine ⟨h, hiso', hE, hAP Q ψ₁ ((h : Q →+* Q).comp ψ₁) (fun x => ⟨(hiso x).1,
          (hiso' _).trans (hiso x).1⟩) fun y hy => (hL _ ⟨y, hy, rfl⟩).symm⟩
      · rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg
        obtain ⟨h, hiso', hE, hL⟩ := hGaloisExtendsIsometric Q hQ B LQ E (by rintro _ ⟨b, rfl⟩; exact hBQ b)
          hLQcl inferInstance inferInstance g (fun x hx => hg x hx)
        refine ⟨h, hiso', hE, hPairsAgreeCoeffs Q ψ₁ ((h : Q →+* Q).comp ψ₁) (fun x => ⟨(hiso x).1,
          (hiso' _).trans (hiso x).1⟩) fun y hy => (hL _ ⟨y, hy, rfl⟩).symm⟩
    | one =>
      exact ⟨RingEquiv.refl Q, fun y => rfl, fun x => rfl, hAP Q ψ₁ (((RingEquiv.refl Q) : Q →+* Q).comp ψ₁)
        (fun x => ⟨(hiso x).1, (hiso x).1⟩) fun y _ => rfl⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨h₁, hi₁, hE₁, hZ₁⟩ := ih₁
      obtain ⟨h₂, hi₂, hE₂, hZ₂⟩ := ih₂
      refine ⟨h₂.trans h₁, fun y => (hi₁ (h₂ y)).trans (hi₂ y), fun x => ?_, ?_⟩
      · show h₁ (h₂ x) = _
        rw [hE₂, hE₁, AlgEquiv.mul_apply]
      · exact pairAgreesWithRelationCoeffs_ringEquiv_trans_comp hc ψ₁ h₁ h₂ hi₁ hZ₁ hZ₂
    | inv g _ ih =>
      obtain ⟨h, hi, hE, hZ⟩ := ih
      have hs : ∀ y, ‖h.symm y‖ = ‖y‖ := fun y => by rw [← hi, RingEquiv.apply_symm_apply]
      refine ⟨h.symm, hs, fun x => ?_, ?_⟩
      · rw [RingEquiv.symm_apply_eq, hE]
        show (x : Q) = ((g (g.symm x) : E) : Q)
        rw [AlgEquiv.apply_symm_apply]
      · exact pairAgreesWithRelationCoeffs_symm_comp ψ₁ h hs hZ
  obtain ⟨h, hi, hE, hZ⟩ := hgood σ hσmem
  have hZ2 : PairAgreesWithRelationCoeffs t a c mm ((h : Q →+* Q).comp ψ₁) ψ₂ := by
    refine hAP Q ((h : Q →+* Q).comp ψ₁) ψ₂ (fun x => ⟨(hi _).trans (hiso x).1, (hiso x).2⟩) fun y hy => ?_
    obtain ⟨z, -, hzy, hσy⟩ := P1 y hy
    rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, ← hzy, hE, hσy]
  exact pairAgreesWithRelationCoeffs_trans hc hZ hZ2

end RelationCoeffsAgreement

namespace RelationCoeffsAgreement

theorem isSeparable_map_iff {L L' : Type u} [Field L] [Field L'] (f : L →+* L') (E : Subfield L) (θ : L) :
    IsSeparable E θ ↔ IsSeparable (E.map f) (f θ) := by
  classical
  let e : E ≃+* E.map f := E.equivMapOfInjective f f.injective
  have he : ∀ b : E, ((e b : E.map f) : L') = f b := fun b => rfl
  have hr : ((E.map f).subtype.comp (e : E →+* E.map f)) = f.comp E.subtype := by
    ext b; exact he b
  constructor
  · intro h
    let g : Polynomial (E.map f) := (minpoly E θ).map (e : E →+* E.map f)
    have hg : g.Separable := Polynomial.Separable.map (show (minpoly E θ).Separable from h)
    have hgr : Polynomial.aeval (f θ) g = 0 := by
      change Polynomial.eval₂ (algebraMap (E.map f) L') (f θ) g = 0
      rw [Polynomial.eval₂_map]
      change Polynomial.eval₂ ((E.map f).subtype.comp (e : E →+* E.map f)) (f θ) (minpoly E θ) = 0
      rw [hr, ← Polynomial.hom_eval₂]
      change f (Polynomial.aeval θ (minpoly E θ)) = 0
      rw [minpoly.aeval, map_zero]
    exact Polynomial.Separable.of_dvd hg (minpoly.dvd _ _ hgr)
  · intro h
    let g : Polynomial E := (minpoly (E.map f) (f θ)).map (e.symm : E.map f →+* E)
    have hg : g.Separable := Polynomial.Separable.map (show (minpoly (E.map f) (f θ)).Separable from h)
    have hr' : (f.comp (algebraMap E L)).comp (e.symm : E.map f →+* E) = algebraMap (E.map f) L' := by
      ext x
      obtain ⟨b, rfl⟩ := e.surjective x
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
      exact (he b).symm
    have hgr : Polynomial.aeval θ g = 0 := by
      apply f.injective
      change f (Polynomial.eval₂ (algebraMap E L) θ g) = f 0
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero, hr']
      exact minpoly.aeval _ _
    exact Polynomial.Separable.of_dvd hg (minpoly.dvd _ _ hgr)

theorem isOrthonormalPBasis_map_of_isometry {p : ℕ} {E E' : Type u} [NormedField E] [NormedField E'] {σ : Type} [Fintype σ]
    [DecidableEq σ] (f : E →+* E') (hs : Function.Surjective f) (hn : ∀ x, ‖f x‖ = ‖x‖) (u : σ → E)
    (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => f (u i)) := by
  classical
  refine ⟨fun x' => ?_, fun a' J => ?_⟩
  · obtain ⟨x, rfl⟩ := hs x'
    obtain ⟨a, ha⟩ := h.1 x
    refine ⟨fun I => f (a I), ?_⟩
    rw [ha, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod, map_pow]
    simp only [map_pow]
  · let a : (σ → Fin p) → E := fun I => (hs (a' I)).choose
    have ha : ∀ I, f (a I) = a' I := fun I => (hs (a' I)).choose_spec
    have hsum : ∑ I, (∏ m, f (u m) ^ (I m : ℕ)) * a' I ^ p = f (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_prod, map_pow, ha]
      simp only [map_pow]
    obtain ⟨h1, h2⟩ := h.2 a J
    refine ⟨?_, fun m => by rw [hn]; exact h2 m⟩
    rw [hsum, hn, ← ha J, hn]; exact h1

theorem isPBasis_map_ringEquiv {p : ℕ} {R R' : Type u} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : R ≃+* R') (t : ι → R) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => f (t i)) := by
  classical
  have key : ∀ a : (ι → Fin p) → R, f (∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p) =
      ∑ I, (∏ i, f (t i) ^ (I i : ℕ)) * (f (a I)) ^ p := by
    intro a
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod, map_pow]
    simp only [map_pow]
  intro x'
  obtain ⟨a, ha, hu⟩ := h (f.symm x')
  refine ⟨fun I => f (a I), ?_, fun b hb => ?_⟩
  · show x' = _
    rw [← key, ← ha, RingEquiv.apply_symm_apply]
  · funext I
    have : (fun I => f.symm (b I)) = a := by
      apply hu
      apply f.injective
      rw [RingEquiv.apply_symm_apply, key]
      simp only [RingEquiv.apply_symm_apply]
      exact hb
    rw [← this]; simp

theorem norm_eq_one_of_isIntegral {E : Type u} [NormedField E] [IsUltrametricDist E] (B : Subfield E)
    (hB : ∀ b ∈ B, b ≠ 0 → ‖b‖ = 1) : ∀ x : E, IsIntegral B x → x ≠ 0 → ‖x‖ = 1 := by
  have hle : ∀ x : E, IsIntegral B x → ‖x‖ ≤ 1 := by
    intro x hx
    by_contra hlt
    push Not at hlt
    set f := minpoly B x with hf
    have hmon : f.Monic := minpoly.monic hx
    have hn : 0 < f.natDegree := minpoly.natDegree_pos hx
    have h0 := minpoly.aeval B x
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_smul] at h0
    have hcb : ∀ i, ‖(f.coeff i : E)‖ ≤ 1 := by
      intro i
      by_cases h : (f.coeff i : E) = 0
      · rw [h, norm_zero]; exact zero_le_one
      · exact (hB _ (f.coeff i).2 h).le
    have hrest : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i • x ^ i‖ ≤ ‖x‖ ^ (f.natDegree - 1) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      rw [Algebra.smul_def, norm_mul, norm_pow]
      have hi' : i ≤ f.natDegree - 1 := by rw [Finset.mem_range] at hi; omega
      calc ‖(algebraMap B E) (f.coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (f.natDegree - 1) :=
            mul_le_mul (hcb i) (pow_le_pow_right₀ hlt.le hi') (by positivity) zero_le_one
        _ = ‖x‖ ^ (f.natDegree - 1) := one_mul _
    have hlt2 : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i • x ^ i‖ < ‖x ^ f.natDegree‖ := by
      rw [norm_pow]
      exact lt_of_le_of_lt hrest (pow_lt_pow_right₀ hlt (by omega))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt2.ne
    rw [h0, norm_zero] at this
    have hpos : 0 < ‖x ^ f.natDegree‖ := lt_of_le_of_lt (norm_nonneg _) hlt2
    rw [max_eq_right hlt2.le] at this
    linarith
  intro x hx h0
  refine le_antisymm (hle x hx) ?_
  have hinv : ‖x⁻¹‖ ≤ 1 := hle _ hx.isAlgebraic.inv.isIntegral
  rw [norm_inv] at hinv
  have hp : 0 < ‖x‖ := norm_pos_iff.2 h0
  by_contra hc
  push Not at hc
  have := one_lt_inv₀ hp |>.2 hc
  linarith

theorem isClosed_of_norm_eq_one {E : Type u} [NormedField E] [IsUltrametricDist E] (S : Subfield E)
    (hS : ∀ x ∈ S, x ≠ 0 → ‖x‖ = 1) : IsClosed (S : Set E) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have hsmall : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ < 1 → a = b := by
    intro a ha b hb hab
    by_contra hne
    have := hS (a - b) (S.sub_mem ha hb) (sub_ne_zero.2 hne)
    linarith
  obtain ⟨s₀, hs₀, hd₀⟩ := Metric.mem_closure_iff.1 hy (1 / 2) (by norm_num)
  by_contra hy'
  have hne : y ≠ s₀ := fun h => hy' (h ▸ hs₀)
  have hε : 0 < min ‖y - s₀‖ (1 / 2) := lt_min (norm_pos_iff.2 (sub_ne_zero.2 hne)) (by norm_num)
  obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.1 hy _ hε
  rw [dist_eq_norm] at hd₀ hd
  have hss : s = s₀ := hsmall s hs s₀ hs₀ (by
    calc ‖s - s₀‖ = ‖(y - s₀) + (s - y)‖ := by congr 1; ring
      _ ≤ max ‖y - s₀‖ ‖s - y‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt (by linarith) (by rw [norm_sub_rev]; linarith [min_le_right ‖y - s₀‖ (1 / 2)]))
  rw [hss] at hd
  linarith [min_le_left ‖y - s₀‖ (1 / 2)]

end RelationCoeffsAgreement

section

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsScaledOrthonormalPBasis : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ η _ _ j _} s _ Y => j = s →
  ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), ∃ z t lam : Fin Δ.Fr.j → Y.T.K', Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z ∧
    (∀ a, (t a : P) = η (Y.T.tb (Fin.cast Y.T.l_eqj.symm <| Fin.cast Δ.ej a))) ∧ (∀ a, lam a ∈ Δ.Fr.P ∧ lam a ≠ 0 ∧ t a = lam a * z a) ∧
    ∀ i, ∃ a, Δ.Fr.a (Δ.Fr.tIdx i) ⟨0, Δ.Fr.m_pos⟩ = t a

def FrameValsAndKernelEqIdeal : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ j _} s _ Y => j = s →
  ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall →
    IsFrameValues p Δ.Fr Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) ∧
    IsPIndependentOverRestrictedValues p Δ.Fr Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) ∧
    (∀ i, evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (Δ.Fr.relationsAtZero i) = 0) ∧
    ∀ G : MvPowerSeries (Fin Δ.Fr.m) Y.T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted G →
      (evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) G = 0 ↔ Δ.Fr.MemIdealRelationsAtZeroWithUnit G)

def ExistsSeparablePairsOfTrivialNorm : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η _ t j hj} s e' Y => e' = 0 → j = s →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
    ∀ (B : Subfield Y.T.K') (tK : Fin j → Y.T.K') (aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K')
      (mmK : Matrix (Fin F.M) (Fin F.M) Y.T.K'),
      (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) → (∀ r l, (aK r l : P) = F.a r l) →
      (∀ a l, (mmK a l : P) = (F.A a a)⁻¹ * F.A a l) →
      (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
      (∀ x ∈ B, x ≠ 0 → ‖x‖ = 1) →
    ∃ θ₁ : Y.T.K', IsSeparable B θ₁ ∧ IsClosed ((B ⊔ Subfield.closure {θ₁} : Subfield Y.T.K') : Set Y.T.K') ∧
      ForallIsometricEmbeddingPairs (B ⊔ Subfield.closure {θ₁}) fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs tK aK (fun a => ‖F.A a a‖⁻¹) mmK i₁ i₂

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement in
theorem existsClosedSeparableSimpleExtensionPairs_of_pairAgreement (hCh : CharPBigField k p) (hOrthoScaling : ExistsScaledOrthonormalPBasis k p) (hFrameValsKernelEq : FrameValsAndKernelEqIdeal k p) (hKap : KappaImageSubsetCoeffField k p)
    (hTr : ExistsSeparablePairsOfTrivialNorm k p) (hEP : SeparablePairAgreementDiagonalNormalized.{u} p) (hRG : AnchorsEqOfClosePIndepValues.{u} p) (hOS : OrthonormalXZeroEqOneOfIsometry.{u} p)
    (hGaloisExtendsIsometric : GaloisAutomorphismExtendsIsometrically.{u}) : ExistsClosedSeparableSimpleExtensionPairs k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hDk F Δ hO hW B tK aK mmK htK haK hmmK hB
  by_cases hnt : ∃ x ∈ B, x ≠ 0 ∧ ‖x‖ ≠ 1
  swap
  · push Not at hnt
    exact hTr K P v G η n t s e' j hj hη hF hsj Y he hjs hDk F Δ hO hW B tK aK mmK htK haK hmmK hB hnt
  have : CharP P p := hCh K P v G η n t s e' j hj hη hF hsj Y
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hKc : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  have hKcl : IsClosed (Y.T.K' : Set P) := (completeSpace_coe_iff_isComplete.mp hKc).isClosed
  have hsphT := sphericallyComplete_top Y.T.sph
  obtain ⟨z, tt, lam, hz, htt, hlam, htI⟩ := hOrthoScaling K P v G η n t s e' j hj hη hF hsj Y hjs F Δ
  obtain ⟨hFV, hInd, hF0, hnorm⟩ := hFrameValsKernelEq K P v G η n t s e' j hj hη hF hsj Y hjs F Δ hO
  have hRel : EmbeddingPairsAgreeOnRelationCoeffs p Δ.Fr :=
    embeddingPairsAgreeOnRelationCoeffs_of_anchorsEq p hRG Δ.Fr Y.T.K'.subtype _ hsphT (fun _ => rfl) hFV hInd hF0 hnorm
  let F' : FrobeniusFiniteFrame p Y.T.K' Y.T.an.kst := { Δ.Fr with u := z, opb := hz }
  have hBcl : IsClosed (B : Set Y.T.K') := by rw [hB]; exact isClosed_closure
  let Ep : Subfield P := B.map Y.T.K'.subtype
  have hEpK : Ep ≤ Y.T.K' := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hEpcl : IsClosed (Ep : Set P) := by
    rw [Subfield.coe_map]; exact hKcl.isClosedEmbedding_subtypeVal.isClosedMap _ hBcl
  let S : Set Y.T.K' := {y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
    {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}
  have hSB : ∀ y ∈ S, y ∈ B := fun y hy => by
    rw [← SetLike.mem_coe, hB]; exact subset_closure (Subfield.subset_closure hy)
  have htB : ∀ (y : Y.T.K') (a : Fin j), (y : P) = η (t (Fin.castLE hj a)) → y ∈ B := by
    intro y a hy
    apply hSB
    by_cases ha : G.e ≤ (a : ℕ)
    · exact Or.inr ⟨a, ha, hjs ▸ a.2, hy⟩
    · obtain ⟨e0, d0, r, he0, -, -, hGs, -⟩ := hF.lay
      have ha0 : (a : ℕ) < e0 := by omega
      have hGi := hGs ⟨a, by omega⟩
      rw [if_pos ha0] at hGi
      refine Or.inl ⟨_, (G.s ⟨a, by omega⟩).2, ?_⟩
      rw [hy, hGi]
      simp only [extendByZero]
      rw [dif_pos (show (a : ℕ) < n by omega)]
      rfl
  have htE : ∀ a, ((tt a : Y.T.K') : P) ∈ Ep := fun a =>
    ⟨tt a, htB _ (Fin.cast Δ.ej a) (by rw [htt, Y.tb_eq]), rfl⟩
  let alp : Y.T.an.kst →+* P := (η : K →+* P).comp Y.T.an.kst.subtype
  have hKap' := hKap K P v G η n t s e' j hj hη hF hsj Y he hjs
  have halE : ∀ x, alp x ∈ Ep := fun x =>
    ⟨⟨η x, hKap' x ((by have h := Y.T.an.kst_le_kap x.2; rwa [Y.T.kapG] at h))⟩, hSB _ (Or.inl ⟨x, (by have h := Y.T.an.kst_le_kap x.2; rwa [Y.T.kapG] at h), rfl⟩), rfl⟩
  have hals0 : ∀ i, alp (F'.s0 i) = ((F'.al (F'.s0 i) : Y.T.K') : P) := by
    intro i
    have h := Δ.s0_eq (Fin.cast Δ.e0_eq i)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at h
    show η ((Δ.Fr.s0 i : Y.T.an.kst) : K) = ((Δ.Fr.al (Δ.Fr.s0 i) : Y.T.K') : P)
    rw [Δ.al_eq, h]
    exact (Y.T.an.al_s0 _).symm
  have halc : ∀ x, ‖alp x - ((F'.al x : Y.T.K') : P)‖ ≤ Y.T.an.ρ0 := by
    intro x
    show ‖η (x : K) - ((Δ.Fr.al x : Y.T.K') : P)‖ ≤ Y.T.an.ρ0
    rw [Δ.al_eq]
    exact Y.T.an.al_lnk x
  have hEnt : ∃ x ∈ Ep, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    obtain ⟨x, hx, h0, h1⟩ := hnt
    exact ⟨(x : P), ⟨x, hx, rfl⟩, fun h => h0 (Subtype.ext h), h1⟩
  obtain ⟨θ, hθ, hpairs⟩ := hEP P Y.T.an.kst Y.T.K' F' tt lam alp Y.T.an.ρ0 Ep hKcl
    Δ.Ibar_eq hW hRel (fun H _ _ _ T hT => hOS Y.T.K' Y.T.an.kst F' hsphT H T hT) hlam htI Y.T.an.ρ0_lt
    hals0 halc hEpcl htE halE hEnt
  have hbig : ∃ x ∈ Ep, 1 < ‖x‖ := by
    obtain ⟨x, hx, h0, h1⟩ := hEnt
    rcases lt_or_gt_of_ne h1 with hl | hl
    · refine ⟨x⁻¹, Ep.inv_mem hx, ?_⟩
      rw [norm_inv]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h0, hl⟩
    · exact ⟨x, hx, hl⟩
  have hcl : IsClosed ((Ep ⊔ Subfield.closure {θ} : Subfield P) : Set P) :=
    isClosed_sup_closure_of_isIntegral Ep hEpcl hbig hθ.isIntegral
  obtain ⟨θ', hθ', hK1P⟩ := exists_isSeparable_eq_sup_closure_of_le Ep ((Ep ⊔ Subfield.closure {θ}) ⊓ Y.T.K') θ hθ
    (le_inf le_sup_left hEpK) inf_le_left
  have hθ'K : θ' ∈ Y.T.K' := by
    have h : θ' ∈ Ep ⊔ Subfield.closure {θ'} := (le_sup_right : Subfield.closure {θ'} ≤ _)
      (Subfield.subset_closure rfl)
    rw [← hK1P] at h; exact h.2
  let θ₁ : Y.T.K' := ⟨θ', hθ'K⟩
  have hmap_le : ∀ y ∈ B ⊔ Subfield.closure {θ₁}, (y : P) ∈ Ep ⊔ Subfield.closure {θ'} := by
    intro y hy
    have : B ⊔ Subfield.closure {θ₁} ≤ (Ep ⊔ Subfield.closure {θ'}).comap Y.T.K'.subtype := by
      apply sup_le
      · intro b hb; exact (le_sup_left : Ep ≤ _) ⟨b, hb, rfl⟩
      · rw [Subfield.closure_le]; rintro _ rfl
        exact (le_sup_right : Subfield.closure {θ'} ≤ _) (Subfield.subset_closure rfl)
    exact this hy
  have hle_map : ∀ x ∈ Ep ⊔ Subfield.closure {θ'}, ∃ y ∈ B ⊔ Subfield.closure {θ₁}, (y : P) = x := by
    intro x hx
    have : Ep ⊔ Subfield.closure {θ'} ≤ (B ⊔ Subfield.closure {θ₁}).map Y.T.K'.subtype := by
      apply sup_le
      · rintro _ ⟨b, hb, rfl⟩; exact ⟨b, (le_sup_left : B ≤ _) hb, rfl⟩
      · rw [Subfield.closure_le]; rintro _ rfl
        exact ⟨θ₁, (le_sup_right : Subfield.closure {θ₁} ≤ _) (Subfield.subset_closure rfl), rfl⟩
    obtain ⟨y, hy, he⟩ := this hx
    exact ⟨y, hy, he⟩
  have hsep₁ : IsSeparable B θ₁ := by
    classical
    let eB : B ≃+* Ep := B.equivMapOfInjective Y.T.K'.subtype Subtype.val_injective
    have heB : ∀ b : B, ((eB b : Ep) : P) = ((b : Y.T.K') : P) := fun b => rfl
    let g : Polynomial B := (minpoly Ep θ').map (eB.symm : Ep →+* B)
    have hgsep : g.Separable := Polynomial.Separable.map (show (minpoly Ep θ').Separable from hθ')
    have hg0 : g ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hθ'.isIntegral)
    have hgr : Polynomial.aeval θ₁ g = 0 := by
      apply Subtype.val_injective
      change Y.T.K'.subtype (Polynomial.eval₂ (algebraMap B Y.T.K') θ₁ g) = Y.T.K'.subtype 0
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
      have hr : ((Y.T.K'.subtype.comp (algebraMap B Y.T.K')).comp (eB.symm : Ep →+* B)) = algebraMap Ep P := by
        ext x
        obtain ⟨b, rfl⟩ := eB.surjective x
        simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
        exact (heB b).symm
      rw [hr]
      exact minpoly.aeval Ep θ'
    exact Polynomial.Separable.of_dvd hgsep (minpoly.dvd B θ₁ hgr)
  have hcl₁ : IsClosed ((B ⊔ Subfield.closure {θ₁} : Subfield Y.T.K') : Set Y.T.K') := by
    have e : ((B ⊔ Subfield.closure {θ₁} : Subfield Y.T.K') : Set Y.T.K') =
        Subtype.val ⁻¹' ((((Ep ⊔ Subfield.closure {θ}) ⊓ Y.T.K' : Subfield P)) : Set P) := by
      ext y
      constructor
      · intro hy
        show (y : P) ∈ (Ep ⊔ Subfield.closure {θ}) ⊓ Y.T.K'
        rw [hK1P]; exact hmap_le y hy
      · intro hy
        have hy' : (y : P) ∈ Ep ⊔ Subfield.closure {θ'} := by
          have : (y : P) ∈ (Ep ⊔ Subfield.closure {θ}) ⊓ Y.T.K' := hy
          rwa [hK1P] at this
        obtain ⟨y', hy'', he⟩ := hle_map _ hy'
        rw [← Subtype.ext he]; exact hy''
    rw [e]
    have hc2 : IsClosed ((((Ep ⊔ Subfield.closure {θ}) ⊓ Y.T.K' : Subfield P)) : Set P) := by
      rw [Subfield.coe_inf]; exact hcl.inter hKcl
    exact hc2.preimage continuous_subtype_val
  refine ⟨θ₁, hsep₁, hcl₁, ?_⟩
  intro Ω _ _ ι₁ ι₂ hiso hag
  let kK : k →+* Y.T.K' := (algebraMap k P).codRestrict Y.T.K' fun c => Y.T.le₁ (Y.T.P₀_k c)
  letI : Algebra k Ω := (ι₁.comp kK).toAlgebra
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c hc => by
    rw [show algebraMap k Ω c = ι₁ (kK c) from rfl, (hiso _).1]
    exact Y.T.big.triv c hc
  obtain ⟨Q, _, _, _, jj, hBig, hjiso, hcard⟩ :=
    Desingularization.LogResolution.FiberSystems.existsBigIsometricExtension_of_smallExtensionEmbeds (Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed) Ω htriv (max Cardinal.aleph0 (#P))
  have hQ : Desingularization.LogResolution.FiberSystems.IsMaximalValuedField Q := ⟨hBig.ac, hBig.sph, hBig.onto⟩
  let jr : Ω →+* Q := jj.toRingHom
  have hjr : ∀ x, ‖jr x‖ = ‖x‖ := hjiso
  have hc1 : Cardinal.aleph0 < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := lt_of_le_of_lt (le_max_left _ _) hcard
  have hc2 : #P < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := lt_of_le_of_lt (le_max_right _ _) hcard
  obtain ⟨φ₁, hφ₁, hφ₁e⟩ := (Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed) Q hQ Y.T.K' P (jr.comp ι₁) Y.T.K'.subtype
    (fun x => (hjr _).trans (hiso x).1) (fun x => rfl) hc1 hc2
  obtain ⟨φ₂, hφ₂, hφ₂e⟩ := (Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed) Q hQ Y.T.K' P (jr.comp ι₂) Y.T.K'.subtype
    (fun x => (hjr _).trans (hiso x).2) (fun x => rfl) hc1 hc2
  have hcpos : ∀ a, 0 < ‖((Δ.Fr.M a a : Y.T.K') : P)‖⁻¹ := fun a =>
    inv_pos.2 (norm_pos_iff.2 fun h => (Δ.Fr.diag a).2 (Subtype.ext h))
  have hPairsAgreeCoeffs : ForallIsometricEmbeddingPairs Y.T.K' fun _ _ i₁ i₂ =>
      PairAgreesWithRelationCoeffs (fun a => ((tt a : Y.T.K') : P)) (F'.a.map Y.T.K'.subtype) (fun a => ‖((F'.M a a : Y.T.K') : P)‖⁻¹)
        ((Matrix.of fun a l => ((F'.M a a)⁻¹ * F'.M a l : Y.T.K')).map Y.T.K'.subtype) i₁ i₂ := by
    intro Ω' _ _ i₁ i₂ _ hK
    exact pairAgreesWithRelationCoeffs_of_eq_on_coeffs hcpos i₁ i₂ (fun x => hK _ (tt x).2) (fun r l => hK _ (Δ.Fr.a r l).2)
      (fun x y => hK _ (((Δ.Fr.M x x)⁻¹ * Δ.Fr.M x y : Y.T.K')).2)
  have hZ := pairAgreesWithRelationCoeffs_of_eq_on_inf _ _ _ (fun a => (hcpos a).le) _ Ep θ hθ hcl hpairs Y.T.K' hKcl hEpK hPairsAgreeCoeffs hGaloisExtendsIsometric Q hQ φ₁ φ₂
    (fun x => ⟨hφ₁ x, hφ₂ x⟩) (by
      intro x hx
      rw [hK1P] at hx
      obtain ⟨y, hy, rfl⟩ := hle_map x hx
      change φ₁ (Y.T.K'.subtype y) = φ₂ (Y.T.K'.subtype y)
      rw [hφ₁e, hφ₂e, RingHom.comp_apply, RingHom.comp_apply, hag y hy])
  rw [← pairAgreesWithRelationCoeffs_isometry_comp_iff tK aK _ mmK ι₁ ι₂ jr hjr]
  have e1 : jr.comp ι₁ = φ₁.comp Y.T.K'.subtype := RingHom.ext fun x => (hφ₁e x).symm
  have e2 : jr.comp ι₂ = φ₂.comp Y.T.K'.subtype := RingHom.ext fun x => (hφ₂e x).symm
  rw [e1, e2, pairAgreesWithRelationCoeffs_comp_iff_map]
  refine (pairAgreesWithRelationCoeffs_cast_iff Δ.ej Δ.em Δ.M1_eq _ _ (fun x => ?_) _ _ (fun r l => ?_) _ _ (fun x => ?_) _ _
    (fun x y => ?_) φ₁ φ₂).1 hZ
  · show ((tt x : Y.T.K') : P) = ((tK (Fin.cast Δ.ej x) : Y.T.K') : P)
    rw [htt, htK, Y.tb_eq]
  · show ((Δ.Fr.a r l : Y.T.K') : P) = ((aK (Fin.cast Δ.M1_eq r) (Fin.cast Δ.em l) : Y.T.K') : P)
    rw [Δ.a_eq, haK]
  · show ‖((Δ.Fr.M x x : Y.T.K') : P)‖⁻¹ = ‖F.A (Fin.cast Δ.em x) (Fin.cast Δ.em x)‖⁻¹
    rw [Δ.M_eq]
  · show (((Δ.Fr.M x x)⁻¹ * Δ.Fr.M x y : Y.T.K') : P) = ((mmK (Fin.cast Δ.em x) (Fin.cast Δ.em y) : Y.T.K') : P)
    rw [hmmK, Subfield.coe_mul, Subfield.coe_inv, Δ.M_eq, Δ.M_eq]

end

section

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsGaussVariable : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ _ _ _ _ _} _ _ Y =>
  ∃ T : P, 0 < ‖T‖ ∧ ‖T‖ < 1 ∧ ∀ (m : ℕ) (g : Fin m → Y.T.K'),
    ‖∑ i, (g i : P) * T ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ‖T‖ ^ (i : ℕ)

def TriviallyNormedHasOrthonormalPBasis : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η _ t j hj} s e' Y => e' = 0 → j = s →
  ∀ B : Subfield Y.T.K', (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
      {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
    (∀ x ∈ B, x ≠ 0 → ‖x‖ = 1) →
    ∃ (es : ℕ) (tB : Fin es → B), Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tB ∧ Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (tB i : Y.T.K'))

def IsometricEmbeddingPairExtendsGauss : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] (K' : Subfield P) (T : P), 0 < ‖T‖ → ‖T‖ < 1 →
    (∀ (m : ℕ) (g : Fin m → K'), ‖∑ i, (g i : P) * T ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ‖T‖ ^ (i : ℕ)) →
    ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (ι₁ ι₂ : K' →+* Ω), (∀ x, ‖ι₁ x‖ = ‖x‖ ∧ ‖ι₂ x‖ = ‖x‖) →
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (jr : Ω →+* Q) (φ₁ φ₂ : P →+* Q),
      Desingularization.LogResolution.FiberSystems.IsMaximalValuedField Q ∧ (∀ x, ‖jr x‖ = ‖x‖) ∧ (∀ x, ‖φ₁ x‖ = ‖x‖ ∧ ‖φ₂ x‖ = ‖x‖) ∧
      (∀ x : K', φ₁ x = jr (ι₁ x) ∧ φ₂ x = jr (ι₂ x)) ∧ φ₁ T = φ₂ T

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement in
set_option maxHeartbeats 1600000 in
theorem existsSeparablePairsOfTrivialNorm_of_separablePairAgreement (hCh : CharPBigField k p) (hOrthoScaling : ExistsScaledOrthonormalPBasis k p) (hFrameValsKernelEq : FrameValsAndKernelEqIdeal k p) (hKap : KappaImageSubsetCoeffField k p)
    (hGV : ExistsGaussVariable k p) (hPB : TriviallyNormedHasOrthonormalPBasis k p) (hPE : IsometricEmbeddingPairExtendsGauss.{u}) (hEP : SeparablePairAgreementDiagonalNormalized.{u} p)
    (hRG : AnchorsEqOfClosePIndepValues.{u} p) (hOS : OrthonormalXZeroEqOneOfIsometry.{u} p) (hGaloisExtendsIsometric : GaloisAutomorphismExtendsIsometrically.{u}) : ExistsSeparablePairsOfTrivialNorm k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hDk F Δ hO hW B tK aK mmK htK haK hmmK hB hBt
  have : CharP P p := hCh K P v G η n t s e' j hj hη hF hsj Y
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hKc : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  have hKcl : IsClosed (Y.T.K' : Set P) := (completeSpace_coe_iff_isComplete.mp hKc).isClosed
  have hsphT := sphericallyComplete_top Y.T.sph
  obtain ⟨z, tt, lam, hz, htt, hlam, htI⟩ := hOrthoScaling K P v G η n t s e' j hj hη hF hsj Y hjs F Δ
  obtain ⟨hFV, hInd, hF0, hnorm⟩ := hFrameValsKernelEq K P v G η n t s e' j hj hη hF hsj Y hjs F Δ hO
  have hRel : EmbeddingPairsAgreeOnRelationCoeffs p Δ.Fr :=
    embeddingPairsAgreeOnRelationCoeffs_of_anchorsEq p hRG Δ.Fr Y.T.K'.subtype _ hsphT (fun _ => rfl) hFV hInd hF0 hnorm
  let F' : FrobeniusFiniteFrame p Y.T.K' Y.T.an.kst := { Δ.Fr with u := z, opb := hz }
  let Ep : Subfield P := B.map Y.T.K'.subtype
  have hEpK : Ep ≤ Y.T.K' := by rintro _ ⟨y, -, rfl⟩; exact y.2
  let S : Set Y.T.K' := {y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
    {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}
  have hSB : ∀ y ∈ S, y ∈ B := fun y hy => by
    rw [← SetLike.mem_coe, hB]; exact subset_closure (Subfield.subset_closure hy)
  have htB : ∀ (y : Y.T.K') (a : Fin j), (y : P) = η (t (Fin.castLE hj a)) → y ∈ B := by
    intro y a hy
    apply hSB
    by_cases ha : G.e ≤ (a : ℕ)
    · exact Or.inr ⟨a, ha, hjs ▸ a.2, hy⟩
    · obtain ⟨e0, d0, r, he0, -, -, hGs, -⟩ := hF.lay
      have ha0 : (a : ℕ) < e0 := by omega
      have hGi := hGs ⟨a, by omega⟩
      rw [if_pos ha0] at hGi
      refine Or.inl ⟨_, (G.s ⟨a, by omega⟩).2, ?_⟩
      rw [hy, hGi]
      simp only [extendByZero]
      rw [dif_pos (show (a : ℕ) < n by omega)]
      rfl
  have htE : ∀ a, ((tt a : Y.T.K') : P) ∈ Ep := fun a =>
    ⟨tt a, htB _ (Fin.cast Δ.ej a) (by rw [htt, Y.tb_eq]), rfl⟩
  let alp : Y.T.an.kst →+* P := (η : K →+* P).comp Y.T.an.kst.subtype
  have hKap' := hKap K P v G η n t s e' j hj hη hF hsj Y he hjs
  have halE : ∀ x, alp x ∈ Ep := fun x =>
    ⟨⟨η x, hKap' x ((by have h := Y.T.an.kst_le_kap x.2; rwa [Y.T.kapG] at h))⟩, hSB _ (Or.inl ⟨x, (by have h := Y.T.an.kst_le_kap x.2; rwa [Y.T.kapG] at h), rfl⟩), rfl⟩
  have hals0 : ∀ i, alp (F'.s0 i) = ((F'.al (F'.s0 i) : Y.T.K') : P) := by
    intro i
    have h := Δ.s0_eq (Fin.cast Δ.e0_eq i)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at h
    show η ((Δ.Fr.s0 i : Y.T.an.kst) : K) = ((Δ.Fr.al (Δ.Fr.s0 i) : Y.T.K') : P)
    rw [Δ.al_eq, h]
    exact (Y.T.an.al_s0 _).symm
  have halc : ∀ x, ‖alp x - ((F'.al x : Y.T.K') : P)‖ ≤ Y.T.an.ρ0 := by
    intro x
    show ‖η (x : K) - ((Δ.Fr.al x : Y.T.K') : P)‖ ≤ Y.T.an.ρ0
    rw [Δ.al_eq]
    exact Y.T.an.al_lnk x
  obtain ⟨T, hT0, hT1, hGs⟩ := hGV K P v G η n t s e' j hj hη hF hsj Y
  let Nc : Subfield P := (Subfield.closure ((Y.T.K' : Set P) ∪ {T})).topologicalClosure
  have hNccl : IsClosed (Nc : Set P) := Subfield.isClosed_topologicalClosure _
  have hKNc : Y.T.K' ≤ Nc := fun x hx =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))
  have hTNc : T ∈ Nc := Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr rfl))
  let Eplus : Subfield P := (Subfield.closure ((Ep : Set P) ∪ {T})).topologicalClosure
  have hEpEplus : Ep ≤ Eplus := fun x hx =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))
  have hTMemEplus : T ∈ Eplus := Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr rfl))
  have hEplusNc : Eplus ≤ Nc := Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2
    (Set.union_subset (fun x hx => hKNc (hEpK hx)) (Set.singleton_subset_iff.2 hTNc))) hNccl
  have hEpluscl : IsClosed (Eplus : Set P) := Subfield.isClosed_topologicalClosure _
  have hTne : T ≠ 0 := norm_pos_iff.1 hT0
  have hEnt : ∃ x ∈ Eplus, x ≠ 0 ∧ ‖x‖ ≠ 1 := ⟨T, hTMemEplus, hTne, hT1.ne⟩
  obtain ⟨θ, hθ, hpairs⟩ := hEP P Y.T.an.kst Y.T.K' F' tt lam alp Y.T.an.ρ0 Eplus hKcl
    Δ.Ibar_eq hW hRel (fun H _ _ _ T hT => hOS Y.T.K' Y.T.an.kst F' hsphT H T hT) hlam htI Y.T.an.ρ0_lt
    hals0 halc hEpluscl (fun a => hEpEplus (htE a)) (fun x => hEpEplus (halE x)) hEnt
  have hbig : ∃ x ∈ Eplus, 1 < ‖x‖ :=
    ⟨T⁻¹, Eplus.inv_mem hTMemEplus, by rw [norm_inv]; exact one_lt_inv_iff₀.2 ⟨hT0, hT1⟩⟩
  have hcl : IsClosed ((Eplus ⊔ Subfield.closure {θ} : Subfield P) : Set P) :=
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.isClosed_sup_closure_of_isIntegral Eplus hEpluscl hbig hθ.isIntegral
  obtain ⟨θ', hθ', hK1P⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.exists_isSeparable_eq_sup_closure_of_le Eplus ((Eplus ⊔ Subfield.closure {θ}) ⊓ Nc) θ hθ
    (le_inf le_sup_left hEplusNc) inf_le_left
  have hθ'Nc : θ' ∈ Nc := by
    have h : θ' ∈ Eplus ⊔ Subfield.closure {θ'} := (le_sup_right : Subfield.closure {θ'} ≤ _)
      (Subfield.subset_closure rfl)
    rw [← hK1P] at h; exact h.2
  have hK1Pcl : IsClosed (((Eplus ⊔ Subfield.closure {θ}) ⊓ Nc : Subfield P) : Set P) := by
    rw [Subfield.coe_inf]; exact hcl.inter hNccl
  haveI : CompleteSpace Nc := completeSpace_coe_iff_isComplete.2 hNccl.isComplete
  let K'N : Subfield Nc := Y.T.K'.comap Nc.subtype
  let CN : Subfield Nc := Ep.comap Nc.subtype
  let TN : Nc := ⟨T, hTNc⟩
  let θN : Nc := ⟨θ', hθ'Nc⟩
  let EN : Subfield Nc := (Subfield.closure ((CN : Set Nc) ∪ {TN})).topologicalClosure
  have himg : ∀ A : Subfield P, A ≤ Nc → ∀ (y : P) (hy : y ∈ Nc), y ∈ Nc →
      (Nc.subtype '' ((A.comap Nc.subtype : Set Nc) ∪ {(⟨y, hy⟩ : Nc)})) = (A : Set P) ∪ {y} := by
    intro A hA y hy _
    ext w; constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl hx
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact Or.inr rfl
    · rintro (hw | hw)
      · exact ⟨⟨w, hA hw⟩, Or.inl hw, rfl⟩
      · rw [Set.mem_singleton_iff] at hw; subst hw; exact ⟨⟨_, hy⟩, Or.inr rfl, rfl⟩
  have hENmem : ∀ x : Nc, x ∈ EN ↔ (x : P) ∈ Eplus := by
    intro x
    have h1 := (Topology.IsInducing.subtypeVal (t := (Nc : Set P))).closure_eq_preimage_closure_image
      ((Subfield.closure ((CN : Set Nc) ∪ {TN}) : Subfield Nc) : Set Nc)
    have h2 : (Subtype.val '' ((Subfield.closure ((CN : Set Nc) ∪ {TN}) : Subfield Nc) : Set Nc)) =
        ((Subfield.closure ((Ep : Set P) ∪ {T}) : Subfield P) : Set P) := by
      have := RingHom.map_field_closure Nc.subtype ((CN : Set Nc) ∪ {TN})
      rw [himg Ep (fun x hx => hKNc (hEpK hx)) T hTNc hTNc] at this
      rw [← this, Subfield.coe_map]; rfl
    show x ∈ closure (((Subfield.closure ((CN : Set Nc) ∪ {TN}) : Subfield Nc) : Set Nc)) ↔
      (x : P) ∈ closure (((Subfield.closure ((Ep : Set P) ∪ {T}) : Subfield P) : Set P))
    rw [h1]
    erw [h2]
    rfl
  have hENmap : EN.map Nc.subtype = Eplus := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact (hENmem x).1 hx
    · intro hy; exact ⟨⟨y, hEplusNc hy⟩, (hENmem _).2 hy, rfl⟩
  have hsepN : IsSeparable EN θN := (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.isSeparable_map_iff Nc.subtype EN θN).2 (by rw [hENmap]; exact hθ')
  let K1N : IntermediateField EN Nc := IntermediateField.adjoin EN {θN}
  haveI hfd : FiniteDimensional EN K1N := IntermediateField.adjoin.finiteDimensional hsepN.isIntegral
  haveI hsepK : Algebra.IsSeparable EN K1N :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable EN Nc).2 hsepN
  have hK1Nmem : ∀ x : Nc, x ∈ K1N ↔ (x : P) ∈ (Eplus ⊔ Subfield.closure {θ}) ⊓ Nc := by
    intro x
    have e : x ∈ K1N ↔ x ∈ EN ⊔ Subfield.closure {θN} := by
      change x ∈ (IntermediateField.adjoin EN {θN}).toSubfield ↔ _
      rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.adjoin_toSubfield_eq_sup_closure]
    rw [e, hK1P]
    constructor
    · intro hx
      have : EN ⊔ Subfield.closure {θN} ≤ (Eplus ⊔ Subfield.closure {θ'}).comap Nc.subtype := by
        apply sup_le
        · intro y hy; exact (le_sup_left : Eplus ≤ _) ((hENmem y).1 hy)
        · rw [Subfield.closure_le]; rintro _ rfl
          exact (le_sup_right : Subfield.closure {θ'} ≤ _) (Subfield.subset_closure rfl)
      exact this hx
    · intro hx
      have : Eplus ⊔ Subfield.closure {θ'} ≤ (EN ⊔ Subfield.closure {θN}).map Nc.subtype := by
        apply sup_le
        · intro y hy; exact ⟨⟨y, hEplusNc hy⟩, (le_sup_left : EN ≤ _) ((hENmem _).2 hy), rfl⟩
        · rw [Subfield.closure_le]; rintro _ rfl
          exact ⟨θN, (le_sup_right : Subfield.closure {θN} ≤ _) (Subfield.subset_closure rfl), rfl⟩
      obtain ⟨y, hy, he⟩ := this hx
      rw [← Subtype.ext he]; exact hy
  have hK1Ncl : IsClosed (K1N : Set Nc) := by
    have e : (K1N : Set Nc) = Subtype.val ⁻¹' (((Eplus ⊔ Subfield.closure {θ}) ⊓ Nc : Subfield P) : Set P) := by
      ext x; exact hK1Nmem x
    rw [e]; exact hK1Pcl.preimage continuous_subtype_val
  obtain ⟨es, tB, hpbB, hopbB⟩ := hPB K P v G η n t s e' j hj hη hF hsj Y he hjs B hB hBt
  let fK : Y.T.K' →+* K'N := (Y.T.K'.subtype.codRestrict Nc fun x => hKNc x.2).codRestrict K'N fun x => x.2
  have hfKs : Function.Surjective fK := fun y => ⟨⟨((y : Nc) : P), y.2⟩, rfl⟩
  have hfKn : ∀ x, ‖fK x‖ = ‖x‖ := fun x => rfl
  let fB : B →+* CN := ((Y.T.K'.subtype.comp B.subtype).codRestrict Nc fun x => hKNc x.1.2).codRestrict CN
    fun x => ⟨x, x.2, rfl⟩
  have hfBb : Function.Bijective fB := by
    refine ⟨fB.injective, fun y => ?_⟩
    obtain ⟨b, hb, he⟩ := y.2
    exact ⟨⟨b, hb⟩, Subtype.ext (Subtype.ext he)⟩
  have hopbN := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.isOrthonormalPBasis_map_of_isometry fK hfKs hfKn (fun i => (tB i : Y.T.K')) hopbB
  have hpbN := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.isPBasis_map_ringEquiv (RingEquiv.ofBijective fB hfBb) tB hpbB
  have hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K'N, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
    exact ⟨⟨x, hKNc (Y.T.le₁ hx)⟩, Y.T.le₁ hx, hxr⟩
  have hCtriv : ∀ x ∈ CN, x ≠ 0 → ‖x‖ = 1 := by
    rintro x ⟨b, hb, hbx⟩ h0
    have hbx' : ((x : Nc) : P) = ((b : Y.T.K') : P) := hbx.symm
    have hb0 : b ≠ 0 := fun h => h0 (Subtype.ext (by rw [hbx', h]; rfl))
    change ‖((x : Nc) : P)‖ = 1
    rw [hbx']; exact hBt b hb hb0
  have hGN : ∀ (m : ℕ) (g : Fin m → K'N), ‖∑ i, (g i : Nc) * TN ^ (i : ℕ)‖ = ⨆ i, ‖(g i : Nc)‖ * ‖TN‖ ^ (i : ℕ) := by
    intro m g
    have h := hGs m fun i => ⟨((g i : Nc) : P), (g i).2⟩
    have e : ((∑ i, (g i : Nc) * TN ^ (i : ℕ) : Nc) : P) = ∑ i, ((g i : Nc) : P) * T ^ (i : ℕ) := by
      push_cast; rfl
    change ‖((∑ i, (g i : Nc) * TN ^ (i : ℕ) : Nc) : P)‖ = ⨆ i, ‖((g i : Nc) : P)‖ * ‖T‖ ^ (i : ℕ)
    rw [e]; exact h
  have hD : ∀ y : Nc, ∀ ε > 0, ∃ w ∈ Subfield.closure ((K'N : Set Nc) ∪ {TN}), ‖y - w‖ < ε := by
    intro y ε hε
    obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.1 y.2 ε hε
    have hm := RingHom.map_field_closure Nc.subtype ((K'N : Set Nc) ∪ {TN})
    rw [himg Y.T.K' hKNc T hTNc hTNc] at hm
    rw [← hm] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    exact ⟨w, hw, by rw [← dist_eq_norm]; exact hd⟩
  obtain ⟨C1, hC1K, hC1fd, hC1sep, hC1eq⟩ := LaurentLeadingTerm.separableExtOfLaurentClosureIsLaurentOfNormSurjective p Nc K'N CN TN es (fun i => RingEquiv.ofBijective fB hfBb (tB i))
    (fun i => fK (tB i)) (hKcl.preimage continuous_subtype_val) hval (fun x hx => hEpK hx) hCtriv hpbN
    (fun i => rfl) hopbN hT0 hT1 hGN hD EN rfl K1N hK1Ncl hfd hsepK
  obtain ⟨α, hα⟩ := Field.exists_primitive_element CN C1
  have hαC1 : IntermediateField.adjoin CN {(α : Nc)} = C1 := by
    have := IntermediateField.adjoin_map CN {α} C1.val
    rw [hα, Set.image_singleton] at this
    change IntermediateField.adjoin CN {C1.val α} = C1
    rw [← this]
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hαK : ((α : Nc) : P) ∈ Y.T.K' := hC1K α.2
  let θ₁ : Y.T.K' := ⟨((α : Nc) : P), hαK⟩
  have hsepα : IsSeparable CN (α : Nc) := by
    have h1 : IsSeparable CN α := Algebra.IsSeparable.isSeparable CN α
    have h2 : minpoly CN (C1.val α) = minpoly CN α := minpoly.algHom_eq C1.val Subtype.val_injective α
    unfold IsSeparable at h1 ⊢
    rw [show (α : Nc) = C1.val α from rfl, h2]; exact h1
  have hCNmap : CN.map Nc.subtype = Ep := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨⟨y, hKNc (hEpK hy)⟩, hy, rfl⟩
  have hsep₁ : IsSeparable B θ₁ := by
    rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.isSeparable_map_iff Y.T.K'.subtype B θ₁]
    have := (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.isSeparable_map_iff Nc.subtype CN (α : Nc)).1 hsepα
    rw [hCNmap] at this; exact this
  have hK1triv : ∀ y ∈ B ⊔ Subfield.closure {θ₁}, y ≠ 0 → ‖y‖ = 1 := by
    intro y hy h0
    have hfin : FiniteDimensional B (IntermediateField.adjoin B {θ₁}) :=
      IntermediateField.adjoin.finiteDimensional hsep₁.isIntegral
    have hy' : y ∈ IntermediateField.adjoin B {θ₁} := by
      change y ∈ (IntermediateField.adjoin B {θ₁}).toSubfield
      rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.adjoin_toSubfield_eq_sup_closure]; exact hy
    have hint : IsIntegral B y :=
      IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral (⟨y, hy'⟩ : IntermediateField.adjoin B {θ₁}))
    exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.norm_eq_one_of_isIntegral B hBt y hint h0
  have hcl₁ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.isClosed_of_norm_eq_one (B ⊔ Subfield.closure {θ₁}) hK1triv
  refine ⟨θ₁, hsep₁, hcl₁, ?_⟩
  intro Ω _ _ ι₁ ι₂ hiso hag
  obtain ⟨Q, _, _, jr, φ₁, φ₂, hQ, hjr, hφ, hφe, hφT⟩ := hPE P Y.T.K' T hT0 hT1 hGs Ω ι₁ ι₂ hiso
  have hagK : ∀ y : Y.T.K', y ∈ B ⊔ Subfield.closure {θ₁} → φ₁ y = φ₂ y := fun y hy => by
    rw [(hφe y).1, (hφe y).2, hag y hy]
  let eqL : Subfield Nc := (φ₁.comp Nc.subtype).eqLocusField (φ₂.comp Nc.subtype)
  have hC1L : Subfield.closure ((C1 : Set Nc) ∪ {TN}) ≤ eqL := by
    rw [Subfield.closure_le]
    refine Set.union_subset (fun x hx => ?_) (Set.singleton_subset_iff.2 hφT)
    have hx' : x ∈ CN ⊔ Subfield.closure {(α : Nc)} := by
      rw [← Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.adjoin_toSubfield_eq_sup_closure, hαC1]; exact hx
    have : CN ⊔ Subfield.closure {(α : Nc)} ≤ eqL := by
      apply sup_le
      · rintro c ⟨b, hb, hbc⟩
        have hbc' : ((c : Nc) : P) = ((b : Y.T.K') : P) := hbc.symm
        change φ₁ (c : P) = φ₂ (c : P)
        rw [hbc']; exact hagK b ((le_sup_left : B ≤ _) hb)
      · rw [Subfield.closure_le]; rintro _ rfl
        exact hagK θ₁ ((le_sup_right : Subfield.closure {θ₁} ≤ _) (Subfield.subset_closure rfl))
    exact this hx'
  have hφc : ∀ φ : P →+* Q, (∀ x, ‖φ x‖ = ‖x‖) → Continuous (φ.comp Nc.subtype) := fun φ h =>
    (AddMonoidHomClass.isometry_of_norm φ h).continuous.comp continuous_subtype_val
  have heqLcl : IsClosed (eqL : Set Nc) :=
    isClosed_eq (hφc φ₁ fun x => (hφ x).1) (hφc φ₂ fun x => (hφ x).2)
  have hK1L : ∀ x : Nc, x ∈ K1N → φ₁ x = φ₂ x := by
    intro x hx
    rw [← SetLike.mem_coe, hC1eq] at hx
    exact closure_minimal hC1L heqLcl hx
  have hcpos : ∀ a, 0 < ‖((Δ.Fr.M a a : Y.T.K') : P)‖⁻¹ := fun a =>
    inv_pos.2 (norm_pos_iff.2 fun h => (Δ.Fr.diag a).2 (Subtype.ext h))
  have hPairsAgreeCoeffs : ForallIsometricEmbeddingPairs Nc fun _ _ i₁ i₂ =>
      PairAgreesWithRelationCoeffs (fun a => ((tt a : Y.T.K') : P)) (F'.a.map Y.T.K'.subtype) (fun a => ‖((F'.M a a : Y.T.K') : P)‖⁻¹)
        ((Matrix.of fun a l => ((F'.M a a)⁻¹ * F'.M a l : Y.T.K')).map Y.T.K'.subtype) i₁ i₂ := by
    intro Ω' _ _ i₁ i₂ _ hN
    exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.pairAgreesWithRelationCoeffs_of_eq_on_coeffs hcpos i₁ i₂ (fun x => hN _ (hKNc (tt x).2)) (fun r l => hN _ (hKNc (Δ.Fr.a r l).2))
      (fun x y => hN _ (hKNc (((Δ.Fr.M x x)⁻¹ * Δ.Fr.M x y : Y.T.K')).2))
  have hZ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.pairAgreesWithRelationCoeffs_of_eq_on_inf _ _ _ (fun a => (hcpos a).le) _ Eplus θ hθ hcl hpairs Nc hNccl hEplusNc hPairsAgreeCoeffs hGaloisExtendsIsometric Q hQ φ₁ φ₂
    hφ (fun x hx => hK1L ⟨x, hx.2⟩ ((hK1Nmem ⟨x, hx.2⟩).2 hx))
  rw [← Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.pairAgreesWithRelationCoeffs_isometry_comp_iff tK aK _ mmK ι₁ ι₂ jr hjr]
  have e1 : jr.comp ι₁ = φ₁.comp Y.T.K'.subtype := RingHom.ext fun x => ((hφe x).1).symm
  have e2 : jr.comp ι₂ = φ₂.comp Y.T.K'.subtype := RingHom.ext fun x => ((hφe x).2).symm
  rw [e1, e2, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.pairAgreesWithRelationCoeffs_comp_iff_map]
  refine (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RelationCoeffsAgreement.pairAgreesWithRelationCoeffs_cast_iff Δ.ej Δ.em Δ.M1_eq _ _ (fun x => ?_) _ _ (fun r l => ?_) _ _ (fun x => ?_) _ _
    (fun x y => ?_) φ₁ φ₂).1 hZ
  · show ((tt x : Y.T.K') : P) = ((tK (Fin.cast Δ.ej x) : Y.T.K') : P)
    rw [htt, htK, Y.tb_eq]
  · show ((Δ.Fr.a r l : Y.T.K') : P) = ((aK (Fin.cast Δ.M1_eq r) (Fin.cast Δ.em l) : Y.T.K') : P)
    rw [Δ.a_eq, haK]
  · show ‖((Δ.Fr.M x x : Y.T.K') : P)‖⁻¹ = ‖F.A (Fin.cast Δ.em x) (Fin.cast Δ.em x)‖⁻¹
    rw [Δ.M_eq]
  · show (((Δ.Fr.M x x)⁻¹ * Δ.Fr.M x y : Y.T.K') : P) = ((mmK (Fin.cast Δ.em x) (Fin.cast Δ.em y) : Y.T.K') : P)
    rw [hmmK, Subfield.coe_mul, Subfield.coe_inv, Δ.M_eq, Δ.M_eq]

end

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem existsClosedSeparableSimpleExtensionPairs_of_gaussVariable (hCh : CharPBigField k p) (hOrthoScaling : ExistsScaledOrthonormalPBasis k p) (hFrameValsKernelEq : FrameValsAndKernelEqIdeal k p) (hKap : KappaImageSubsetCoeffField k p)
    (hGV : ExistsGaussVariable k p) (hPB : TriviallyNormedHasOrthonormalPBasis k p) (hPE : IsometricEmbeddingPairExtendsGauss.{u}) (hWP : MovingWindowOfIsWoundCompleteTargets.{u} p)
    (hCl : Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.ClopenNbhdDiagonalFiniteNontrivialBase.{u} p) (hRG : AnchorsEqOfClosePIndepValues.{u} p) (hOS : OrthonormalXZeroEqOneOfIsometry.{u} p) (hGaloisExtendsIsometric : GaloisAutomorphismExtendsIsometrically.{u}) :
    ExistsClosedSeparableSimpleExtensionPairs k p :=
  existsClosedSeparableSimpleExtensionPairs_of_pairAgreement k p hCh hOrthoScaling hFrameValsKernelEq hKap
    (existsSeparablePairsOfTrivialNorm_of_separablePairAgreement k p hCh hOrthoScaling hFrameValsKernelEq hKap hGV hPB hPE (separablePairAgreementDiagonalNormalized_of_algClosed p existsIsometricCompleteAlgClosed hWP hCl) hRG hOS hGaloisExtendsIsometric)
    (separablePairAgreementDiagonalNormalized_of_algClosed p existsIsometricCompleteAlgClosed hWP hCl) hRG hOS hGaloisExtendsIsometric

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
