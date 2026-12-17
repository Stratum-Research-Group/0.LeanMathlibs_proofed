import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.BigIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section

private lemma matrix_map_inv {R S : Type u} [Field R] [Field S] {m : ℕ} (f : R →+* S)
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

variable {N : Type u} [NormedField N] {j m M1 : ℕ}

private lemma pairAgreesWithRelationCoeffs_comp_iff {Ω Ω' : Type u} [NormedField Ω] [NormedField Ω'] (t : Fin j → N)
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

private lemma pairAgreesWithRelationCoeffs_symm {Ω : Type u} [NormedField Ω] {t : Fin j → N} {a : Matrix (Fin M1) (Fin m) N}
    {c : Fin m → ℝ} {mm : Matrix (Fin m) (Fin m) N} {i₁ i₂ : N →+* Ω} (h : PairAgreesWithRelationCoeffs t a c mm i₁ i₂) :
    PairAgreesWithRelationCoeffs t a c mm i₂ i₁ :=
  ⟨⟨fun x => (h.1.1 x).symm, h.1.2.2, h.1.2.1⟩, fun r l => (h.2 r l).symm⟩

private lemma norm_mul_apply_le_div_of_norm_le_div {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (c : Fin m → ℝ)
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

private lemma pairAgreesWithRelationCoeffs_trans {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {t : Fin j → N}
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
    · rw [e]; exact norm_mul_apply_le_div_of_norm_le_div c hc _ _ h₁.1.2.1 h₂.1.2.1 x y
    · rw [e]; simpa using div_nonneg (hc x) (hc y)
  · rcases fac i₃ i₂ i₁ with e | e
    · rw [e]; exact norm_mul_apply_le_div_of_norm_le_div c hc _ _ h₂.1.2.2 h₁.1.2.2 x y
    · rw [e]; simpa using div_nonneg (hc x) (hc y)

private lemma pairAgreesWithRelationCoeffs_comp_trans {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {t : Fin j → N}
    {a : Matrix (Fin M1) (Fin m) N} {c : Fin m → ℝ} (hc : ∀ x, 0 ≤ c x) {mm : Matrix (Fin m) (Fin m) N}
    (ψ : N →+* Ω) (h₁ h₂ : Ω ≃+* Ω) (hi₁ : ∀ y, ‖h₁ y‖ = ‖y‖) (hZ₁ : PairAgreesWithRelationCoeffs t a c mm ψ ((h₁ : Ω →+* Ω).comp ψ))
    (hZ₂ : PairAgreesWithRelationCoeffs t a c mm ψ ((h₂ : Ω →+* Ω).comp ψ)) : PairAgreesWithRelationCoeffs t a c mm ψ (((h₂.trans h₁ : Ω ≃+* Ω) : Ω →+* Ω).comp ψ) := by
  have h3 := (pairAgreesWithRelationCoeffs_comp_iff t a c mm ψ ((h₂ : Ω →+* Ω).comp ψ) (h₁ : Ω →+* Ω) hi₁).2 hZ₂
  exact pairAgreesWithRelationCoeffs_trans hc hZ₁ h3

private lemma pairAgreesWithRelationCoeffs_comp_ringEquiv_symm {Ω : Type u} [NormedField Ω] {t : Fin j → N}
    {a : Matrix (Fin M1) (Fin m) N} {c : Fin m → ℝ} {mm : Matrix (Fin m) (Fin m) N}
    (ψ : N →+* Ω) (h : Ω ≃+* Ω) (hs : ∀ y, ‖h.symm y‖ = ‖y‖) (hZ : PairAgreesWithRelationCoeffs t a c mm ψ ((h : Ω →+* Ω).comp ψ)) :
    PairAgreesWithRelationCoeffs t a c mm ψ ((h.symm : Ω →+* Ω).comp ψ) := by
  have h3 := (pairAgreesWithRelationCoeffs_comp_iff t a c mm ψ ((h : Ω →+* Ω).comp ψ) (h.symm : Ω →+* Ω) hs).2 hZ
  have e : ((h.symm : Ω →+* Ω).comp ((h : Ω →+* Ω).comp ψ)) = ψ := by
    ext y; simp
  rw [e] at h3
  exact pairAgreesWithRelationCoeffs_symm h3

end

section

def GaloisAutomorphismExtendsIsometrically : Prop :=
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q], Desingularization.LogResolution.FiberSystems.IsMaximalValuedField Q →
    ∀ (F₀ : Type u) [Field F₀] [Algebra F₀ Q] (L : Subfield Q) (E : IntermediateField F₀ Q),
      Set.range (algebraMap F₀ Q) ⊆ (L : Set Q) → IsClosed (L : Set Q) → FiniteDimensional F₀ E →
      IsGalois F₀ E → ∀ g : E ≃ₐ[F₀] E, (∀ x : E, (x : Q) ∈ L → g x = x) →
        ∃ h : Q ≃+* Q, (∀ y, ‖h y‖ = ‖y‖) ∧ (∀ x : E, h x = ((g x : E) : Q)) ∧ ∀ y ∈ L, h y = y

end

section

private lemma adjoin_toSubfield_eq_sup_closure {N : Type u} [Field N] (B : Subfield N) (θ : N) :
    (IntermediateField.adjoin B {θ}).toSubfield = B ⊔ Subfield.closure {θ} := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
  congr 1
  have : Set.range (algebraMap B N) = (B : Set N) := by
    ext x; exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [this, Subfield.closure_eq]

private lemma exists_isSeparable_eq_sup_closure_of_le_sup {N : Type u} [Field N] (B K₂ : Subfield N) (θ₁ : N) (hs : IsSeparable B θ₁)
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

end

section

set_option maxHeartbeats 800000 in
private theorem pairAgreesWithRelationCoeffs_of_eqOn_inf {P : Type u} [NormedField P] [IsUltrametricDist P] {K' KK : Subfield P}
    (hle : K' ≤ KK) (hK'c : CompleteSpace K') {X : Type u} [Field X] (ηX : X →+* KK)
    {j m M1 : ℕ} (tK : Fin j → K') (aK : Matrix (Fin M1) (Fin m) K') (c : Fin m → ℝ) (hc : ∀ a, 0 ≤ c a)
    (mmK : Matrix (Fin m) (Fin m) K') (B : Subfield K') (θ₁ : K') (hsep : IsSeparable B θ₁)
    (hcl : IsClosed ((B ⊔ Subfield.closure {θ₁} : Subfield K') : Set K'))
    (hAP : ForallIsometricEmbeddingPairs (B ⊔ Subfield.closure {θ₁}) fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs tK aK c mmK i₁ i₂)
    (hNu : ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (φ₁ φ₂ : KK →+* Ω),
      (∀ x, ‖φ₁ x‖ = ‖x‖ ∧ ‖φ₂ x‖ = ‖x‖) → (∀ h, φ₁ (ηX h) = φ₂ (ηX h)) →
      PairAgreesWithRelationCoeffs tK aK c mmK (φ₁.comp (Subfield.inclusion hle)) (φ₂.comp (Subfield.inclusion hle)))
    (Lh : Subfield K') (hLh : ∀ y : K', y ∈ Lh ↔ ∀ ε > 0, ∃ h, ‖Subfield.inclusion hle y - ηX h‖ < ε)
    (hBL : B ≤ Lh) (hGaloisExtendsIsometric : GaloisAutomorphismExtendsIsometrically.{u})
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (hQ : Desingularization.LogResolution.FiberSystems.IsMaximalValuedField Q)
    (hcard : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) ∧ #KK < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q))
    (ψ₁ ψ₂ : K' →+* Q) (hiso : ∀ x, ‖ψ₁ x‖ = ‖x‖ ∧ ‖ψ₂ x‖ = ‖x‖)
    (hag : ∀ x ∈ (B ⊔ Subfield.closure {θ₁}) ⊓ Lh, ψ₁ x = ψ₂ x) :
    PairAgreesWithRelationCoeffs tK aK c mmK ψ₁ ψ₂ := by
  classical
  have := hK'c
  have := hQ.ac
  set K₁ : Subfield K' := B ⊔ Subfield.closure {θ₁} with hK₁
  obtain ⟨φ, hφiso, hφ⟩ := (Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed) Q hQ K' KK ψ₁ (Subfield.inclusion hle)
    (fun x => (hiso x).1) (fun x => rfl) hcard.1 hcard.2
  have hφψ : φ.comp (Subfield.inclusion hle) = ψ₁ := RingHom.ext hφ
  letI : Algebra B Q := (ψ₁.comp B.subtype).toAlgebra
  have hψ₂B : ∀ b : B, ψ₂ b = ψ₁ b := fun b =>
    (hag b ⟨(le_sup_left : B ≤ K₁) b.2, hBL b.2⟩).symm
  let f₁ : K' →ₐ[B] Q := { ψ₁ with commutes' := fun b => rfl }
  let f₂ : K' →ₐ[B] Q := { ψ₂ with commutes' := fun b => hψ₂B b }
  have hint : IsIntegral B θ₁ := hsep.isIntegral
  have hpol0 : minpoly B θ₁ ≠ 0 := minpoly.ne_zero hint
  have hmp : ∀ f : K' →ₐ[B] Q, minpoly B (f θ₁) = minpoly B θ₁ := fun f =>
    minpoly.algHom_eq f f.toRingHom.injective θ₁
  have hroot : ∀ f : K' →ₐ[B] Q, f θ₁ ∈ (minpoly B θ₁).rootSet Q := fun f => by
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
  have hK₁adj : ∀ y : K', y ∈ K₁ ↔ y ∈ IntermediateField.adjoin B {θ₁} := by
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
  let ηQ : X →+* Q := φ.comp ηX
  let LQ : Subfield Q := ηQ.fieldRange.topologicalClosure
  have hdist : ∀ (y : K') (x : X), ‖ψ₁ y - ηQ x‖ = ‖Subfield.inclusion hle y - ηX x‖ := by
    intro y x
    rw [← hφ y, show ηQ x = φ (ηX x) from rfl, ← map_sub, hφiso]
  have hLQ : ∀ y : K', ψ₁ y ∈ LQ ↔ y ∈ Lh := by
    intro y
    rw [hLh]
    change ψ₁ y ∈ closure (ηQ.fieldRange : Set Q) ↔ _
    rw [RingHom.coe_fieldRange, Metric.mem_closure_iff]
    constructor
    · intro h ε hε
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h ε hε
      exact ⟨x, by rw [← hdist, ← dist_eq_norm]; exact hx⟩
    · intro h ε hε
      obtain ⟨x, hx⟩ := h ε hε
      exact ⟨ηQ x, ⟨x, rfl⟩, by rw [dist_eq_norm, hdist]; exact hx⟩
  have hηLQ : ∀ x : X, ηQ x ∈ LQ := fun x =>
    Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have hBQ : ∀ b : B, algebraMap B Q b ∈ LQ := fun b => (hLQ b).2 (hBL b.2)
  let EL : IntermediateField B E :=
    (LQ.comap (E.val : E →+* Q)).toIntermediateField fun b => hBQ b
  let K1E : IntermediateField B E := IntermediateField.adjoin B {xθ}
  have hσfix : σ ∈ (K1E ⊓ EL).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    obtain ⟨y, hy, hzy, hσy⟩ := P2 z hz.1
    have hyL : y ∈ Lh := (hLQ y).1 (hzy ▸ hz.2)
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
  have hψiso : Isometry ψ₁ := AddMonoidHomClass.isometry_of_norm ψ₁ fun x => (hiso x).1
  have hL₁cl : IsClosed ((K₁.map ψ₁ : Subfield Q) : Set Q) := by
    rw [Subfield.coe_map]
    exact ((isComplete_image_iff hψiso.isUniformInducing).2 hcl.isComplete).isClosed
  have hgood : ∀ g ∈ Subgroup.closure ((K1E.fixingSubgroup : Set (E ≃ₐ[B] E)) ∪ EL.fixingSubgroup),
      ∃ h : Q ≃+* Q, (∀ y, ‖h y‖ = ‖y‖) ∧ (∀ x : E, h x = ((g x : E) : Q)) ∧
        PairAgreesWithRelationCoeffs tK aK c mmK ψ₁ ((h : Q →+* Q).comp ψ₁) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with hg | hg
      · rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg
        obtain ⟨h, hiso', hE, hL⟩ := hGaloisExtendsIsometric Q hQ B (K₁.map ψ₁) E
          (by rintro _ ⟨b, rfl⟩; exact ⟨(b : K'), (le_sup_left : B ≤ K₁) b.2, rfl⟩) hL₁cl
          inferInstance inferInstance g (by
            rintro x ⟨y, hy, hxy⟩
            obtain ⟨z, hz, hzy, -⟩ := P1 y hy
            have : x = z := Subtype.ext (by rw [hzy]; exact hxy.symm)
            rw [this]; exact hg z hz)
        refine ⟨h, hiso', hE, hAP Q ψ₁ ((h : Q →+* Q).comp ψ₁) (fun x => ⟨(hiso x).1,
          (hiso' _).trans (hiso x).1⟩) fun y hy => (hL _ ⟨y, hy, rfl⟩).symm⟩
      · rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg
        obtain ⟨h, hiso', hE, hL⟩ := hGaloisExtendsIsometric Q hQ B LQ E (by rintro _ ⟨b, rfl⟩; exact hBQ b)
          (Subfield.isClosed_topologicalClosure _) inferInstance inferInstance g
          (fun x hx => hg x hx)
        refine ⟨h, hiso', hE, ?_⟩
        have := hNu Q φ ((h : Q →+* Q).comp φ) (fun x => ⟨hφiso x, (hiso' _).trans (hφiso x)⟩)
          (fun x => (hL _ (hηLQ x)).symm)
        rwa [RingHom.comp_assoc, hφψ] at this
    | one =>
      exact ⟨RingEquiv.refl Q, fun y => rfl, fun x => rfl, hAP Q ψ₁ (((RingEquiv.refl Q) : Q →+* Q).comp ψ₁)
        (fun x => ⟨(hiso x).1, (hiso x).1⟩) fun y _ => rfl⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨h₁, hi₁, hE₁, hZ₁⟩ := ih₁
      obtain ⟨h₂, hi₂, hE₂, hZ₂⟩ := ih₂
      refine ⟨h₂.trans h₁, fun y => (hi₁ (h₂ y)).trans (hi₂ y), fun x => ?_, ?_⟩
      · show h₁ (h₂ x) = _
        rw [hE₂, hE₁, AlgEquiv.mul_apply]
      · exact pairAgreesWithRelationCoeffs_comp_trans hc ψ₁ h₁ h₂ hi₁ hZ₁ hZ₂
    | inv g _ ih =>
      obtain ⟨h, hi, hE, hZ⟩ := ih
      have hs : ∀ y, ‖h.symm y‖ = ‖y‖ := fun y => by rw [← hi, RingEquiv.apply_symm_apply]
      refine ⟨h.symm, hs, fun x => ?_, ?_⟩
      · rw [RingEquiv.symm_apply_eq, hE]
        show (x : Q) = ((g (g.symm x) : E) : Q)
        rw [AlgEquiv.apply_symm_apply]
      · exact pairAgreesWithRelationCoeffs_comp_ringEquiv_symm ψ₁ h hs hZ
  obtain ⟨h, hi, hE, hZ⟩ := hgood σ hσmem
  have hZ2 : PairAgreesWithRelationCoeffs tK aK c mmK ((h : Q →+* Q).comp ψ₁) ψ₂ := by
    refine hAP Q ((h : Q →+* Q).comp ψ₁) ψ₂ (fun x => ⟨(hi _).trans (hiso x).1, (hiso x).2⟩) fun y hy => ?_
    obtain ⟨z, -, hzy, hσy⟩ := P1 y hy
    rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, ← hzy, hE, hσy]
  exact pairAgreesWithRelationCoeffs_trans hc hZ hZ2

end

section

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsClosedSeparableSimpleExtensionPairs : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η _ t j hj} s e' Y => e' = 0 → j = s →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
    ∀ (B : Subfield Y.T.K') (tK : Fin j → Y.T.K') (aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K')
      (mmK : Matrix (Fin F.M) (Fin F.M) Y.T.K'),
      (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) → (∀ r l, (aK r l : P) = F.a r l) →
      (∀ a l, (mmK a l : P) = (F.A a a)⁻¹ * F.A a l) →
      (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
    ∃ θ₁ : Y.T.K', IsSeparable B θ₁ ∧ IsClosed ((B ⊔ Subfield.closure {θ₁} : Subfield Y.T.K') : Set Y.T.K') ∧
      ForallIsometricEmbeddingPairs (B ⊔ Subfield.closure {θ₁}) fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs tK aK (fun a => ‖F.A a a‖⁻¹) mmK i₁ i₂

def RestrictedPairsOfAmbientFieldSatisfyCondition : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η _ t j hj} s e' Y => e' = 0 → j = s →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
    ∀ (tK : Fin j → Y.T.K') (aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K') (mmK : Matrix (Fin F.M) (Fin F.M) Y.T.K'),
      (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) → (∀ r l, (aK r l : P) = F.a r l) →
      (∀ a l, (mmK a l : P) = (F.A a a)⁻¹ * F.A a l) →
    ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (φ₁ φ₂ : Y.T.KK →+* Ω),
      (∀ x, ‖φ₁ x‖ = ‖x‖ ∧ ‖φ₂ x‖ = ‖x‖) → (∀ h : K, φ₁ ⟨η h, Y.T.L_le h⟩ = φ₂ ⟨η h, Y.T.L_le h⟩) →
      PairAgreesWithRelationCoeffs tK aK (fun a => ‖F.A a a‖⁻¹) mmK (φ₁.comp (Subfield.inclusion Y.T.le₂))
        (φ₂.comp (Subfield.inclusion Y.T.le₂))

def KappaImageSubsetCoeffField : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η _ t j hj} s e' Y => e' = 0 → j = s →
  ∀ x ∈ G.kap, η x ∈ Y.T.K'

theorem existsSeparableSubfieldPairCondition_of_restrictedPairs (hK1 : ExistsClosedSeparableSimpleExtensionPairs k p) (hNu : RestrictedPairsOfAmbientFieldSatisfyCondition k p) (hKap : KappaImageSubsetCoeffField k p) (hGaloisExtendsIsometric : GaloisAutomorphismExtendsIsometrically.{u}) :
    ExistsSeparableSubfieldPairCondition k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hDk F Δ hO hW B tK aK mmK htK haK hmmK hB
  obtain ⟨θ₁, hsep₁, hcl₁, hAP₁⟩ :=
    hK1 K P v G η n t s e' j hj hη hF hsj Y he hjs hDk F Δ hO hW B tK aK mmK htK haK hmmK hB
  have hNu' := hNu K P v G η n t s e' j hj hη hF hsj Y he hjs hDk F Δ hO hW tK aK mmK htK haK hmmK
  have hKap' := hKap K P v G η n t s e' j hj hη hF hsj Y he hjs
  let ηX : K →+* Y.T.KK := (η : K →+* P).codRestrict Y.T.KK Y.T.L_le
  let Lh : Subfield Y.T.K' := ((η : K →+* P).fieldRange.topologicalClosure).comap Y.T.K'.subtype
  have hLmem : ∀ y : Y.T.K', y ∈ Lh ↔ ∀ ε > 0, ∃ h : K, ‖(y : P) - η h‖ < ε := by
    intro y
    change (y : P) ∈ closure ((η : K →+* P).fieldRange : Set P) ↔ _
    rw [RingHom.coe_fieldRange, Metric.mem_closure_iff]
    constructor
    · intro h ε hε
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h ε hε
      exact ⟨x, by rw [← dist_eq_norm]; exact hx⟩
    · intro h ε hε
      obtain ⟨x, hx⟩ := h ε hε
      exact ⟨η x, ⟨x, rfl⟩, by rw [dist_eq_norm]; exact hx⟩
  have hLh : ∀ y : Y.T.K', y ∈ Lh ↔ ∀ ε > 0, ∃ h, ‖Subfield.inclusion Y.T.le₂ y - ηX h‖ < ε := fun y =>
    hLmem y
  have hLcl : IsClosed (Lh : Set Y.T.K') :=
    (Subfield.isClosed_topologicalClosure _).preimage continuous_subtype_val
  let S : Set Y.T.K' := {y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
    {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}
  have hSB : ∀ y ∈ S, y ∈ B := fun y hy => by
    rw [← SetLike.mem_coe, hB]; exact subset_closure (Subfield.subset_closure hy)
  have hSL : ∀ y ∈ S, y ∈ Lh := by
    rintro y (⟨x, -, hx⟩ | ⟨i, -, -, hx⟩)
    · exact Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.2 ⟨x, hx.symm⟩)
    · exact Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.2 ⟨_, hx.symm⟩)
  have hBL : B ≤ Lh := by
    intro x hx
    rw [← SetLike.mem_coe, hB] at hx
    refine (hLcl.closure_subset_iff.2 ?_) hx
    exact Subfield.closure_le.2 hSL
  obtain ⟨θ, hθ, hK₂⟩ := exists_isSeparable_eq_sup_closure_of_le_sup B ((B ⊔ Subfield.closure {θ₁}) ⊓ Lh) θ₁ hsep₁
    (le_inf le_sup_left hBL) inf_le_left
  have hBK₂ : B ≤ (B ⊔ Subfield.closure {θ₁}) ⊓ Lh := le_inf le_sup_left hBL
  refine ⟨(B ⊔ Subfield.closure {θ₁}) ⊓ Lh, θ, hcl₁.inter hLcl, hθ, hK₂, ?_, ?_, ?_, ?_⟩
  · intro x hx ε hε
    exact (hLmem x).1 hx.2 ε hε
  · intro x hx
    exact ⟨⟨η x, hKap' x hx⟩, hBK₂ (hSB _ (Or.inl ⟨x, hx, rfl⟩)), rfl⟩
  · intro a
    apply hBK₂; apply hSB
    by_cases ha : G.e ≤ (a : ℕ)
    · exact Or.inr ⟨a, ha, hjs ▸ a.2, htK a⟩
    · obtain ⟨e0, d0, r, he0, -, -, hGs, -⟩ := hF.lay
      have ha0 : (a : ℕ) < e0 := by omega
      have hGi := hGs ⟨a, by omega⟩
      rw [if_pos ha0] at hGi
      refine Or.inl ⟨_, (G.s ⟨a, by omega⟩).2, ?_⟩
      rw [htK a, hGi]
      simp only [extendByZero]
      rw [dif_pos (show (a : ℕ) < n by omega)]
      rfl
  · intro Ω _ _ ι₁ ι₂ hiso hag
    let kK : k →+* Y.T.K' := (algebraMap k P).codRestrict Y.T.K' fun c => Y.T.le₁ (Y.T.P₀_k c)
    letI : Algebra k Ω := (ι₁.comp kK).toAlgebra
    have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c hc => by
      rw [show algebraMap k Ω c = ι₁ (kK c) from rfl, (hiso _).1]
      exact Y.T.big.triv c hc
    obtain ⟨Q, _, _, _, jj, hBig, hjiso, hcard⟩ :=
      Desingularization.LogResolution.FiberSystems.existsBigIsometricExtension_of_smallExtensionEmbeds (Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed) Ω htriv (max Cardinal.aleph0 (#Y.T.KK))
    have hQ : Desingularization.LogResolution.FiberSystems.IsMaximalValuedField Q := ⟨hBig.ac, hBig.sph, hBig.onto⟩
    let jr : Ω →+* Q := jj.toRingHom
    have hjr : ∀ x, ‖jr x‖ = ‖x‖ := hjiso
    rw [← pairAgreesWithRelationCoeffs_comp_iff tK aK _ mmK ι₁ ι₂ jr hjr]
    exact pairAgreesWithRelationCoeffs_of_eqOn_inf Y.T.le₂ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph) ηX tK aK _
      (fun a => inv_nonneg.2 (norm_nonneg _)) mmK B θ₁ hsep₁ hcl₁ hAP₁ hNu' Lh hLh hBL hGaloisExtendsIsometric Q hQ
      ⟨lt_of_le_of_lt (le_max_left _ _) hcard, lt_of_le_of_lt (le_max_right _ _) hcard⟩
      (jr.comp ι₁) (jr.comp ι₂) (fun x => ⟨(hjr _).trans (hiso x).1, (hjr _).trans (hiso x).2⟩)
      fun x hx => by rw [RingHom.comp_apply, RingHom.comp_apply, hag x hx]

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
