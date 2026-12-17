import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.RangeOfExtensionField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.UntiltNormNeZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PointOfEval
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveUnitTwist
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.UnitTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t₀ : Fin m → k}

theorem isUnitIn_of_eval_ne_zero (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) {x : K'} (hx : x ∈ X.R) (h : X.η ⟨x, hx⟩ ≠ 0) : IsUnitIn X.R x :=
  not_not.1 (fun hn => h ((X.ker ⟨x, hx⟩).2 hn))

theorem isUnit_iff_isUnitIn (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (x : X.R) : IsUnit x ↔ IsUnitIn X.R (x : K') := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : X.R) : K') * (((u⁻¹ : X.Rˣ) : X.R) : K') = 1 := by
      rw [← Subalgebra.coe_mul, u.mul_inv, Subalgebra.coe_one]
    refine ⟨(u : X.R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]; exact ((u⁻¹ : X.Rˣ) : X.R).2
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : X.R) (Subtype.ext (mul_inv_cancel₀ h0))

theorem isLocalRing_support (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) : IsLocalRing X.R := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb hu
  have ha' : X.η a = 0 := (X.ker a).2 (fun h => ha ((isUnit_iff_isUnitIn X a).2 h))
  have hb' : X.η b = 0 := (X.ker b).2 (fun h => hb ((isUnit_iff_isUnitIn X b).2 h))
  exact (X.ker (a + b)).1 (by rw [map_add, ha', hb', add_zero]) ((isUnit_iff_isUnitIn X _).1 hu)

theorem seminorm_eq_of_isTiltAt (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) {x : K'} {c : O} (h : IsTiltAt X x c) : X.seminorm x = (V.v c : ℝ) := by
  obtain ⟨hx, he⟩ := h
  rw [ChartLiftSeminorm.seminorm_def X hx, he, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V X.ξ X.dist).2.2.2.2.2.1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V X.ξ X.dist).1,
    (ChartDistanceProperties.untiltNormIsValuation V X.ξ X.dist).1]

theorem eval_ne_zero_of_seminorm_ne_zero (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) {x : K'} (hx : x ∈ X.R) (h : X.seminorm x ≠ 0) : X.η ⟨x, hx⟩ ≠ 0 := by
  intro h0; apply h
  rw [ChartLiftSeminorm.seminorm_def X hx, h0, ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V X.ξ X.dist).2.2.2.2.1 0).2 rfl]; simp

theorem ne_zero_of_eval_ne_zero (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) {x : K'} (hx : x ∈ X.R) (h : X.η ⟨x, hx⟩ ≠ 0) : x ≠ 0 := by
  rintro rfl; apply h; rw [show (⟨0, hx⟩ : X.R) = 0 from rfl, map_zero]

theorem exists_unit_eq_mul_of_v_eq (V : PerfectCompleteValuation p O) {a b : O} (hb : V.v b ≠ 0) (h : V.v a = V.v b) : ∃ t : Oˣ, a = b * t := by
  obtain ⟨t, rfl⟩ := V.dvd_of_le a b h.le
  rw [map_mul] at h
  have ht : V.v t = 1 := mul_left_cancel₀ hb (h.trans (mul_one _).symm)
  obtain ⟨s, hs⟩ := V.dvd_of_le 1 t (by rw [ht, map_one])
  exact ⟨⟨t, s, hs.symm, by rw [mul_comm]; exact hs.symm⟩, rfl⟩

theorem exists_mem_support_eval_eq_of_mul_eq (X Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (hξ : Y.ξ = X.ξ) {a α β : K'} (hab : a * β = α)
    (hα : ∃ hX : α ∈ X.R, ∃ hY : α ∈ Y.R, ∃ z, X.η ⟨α, hX⟩ = algebraMap (UntiltRing V X.ξ) (UntiltField V X.ξ)
      (Ideal.Quotient.mk _ z) ∧ Y.η ⟨α, hY⟩ = algebraMap (UntiltRing V Y.ξ) (UntiltField V Y.ξ) (Ideal.Quotient.mk _ z))
    (hβ : ∃ hX : β ∈ X.R, ∃ hY : β ∈ Y.R, ∃ z, X.η ⟨β, hX⟩ = algebraMap (UntiltRing V X.ξ) (UntiltField V X.ξ)
      (Ideal.Quotient.mk _ z) ∧ Y.η ⟨β, hY⟩ = algebraMap (UntiltRing V Y.ξ) (UntiltField V Y.ξ) (Ideal.Quotient.mk _ z))
    (hβ0 : ∀ h : β ∈ X.R, X.η ⟨β, h⟩ ≠ 0) (ha : a ∈ X.R) {x : WittVector p O}
    (hx : X.η ⟨a, ha⟩ = algebraMap (UntiltRing V X.ξ) (UntiltField V X.ξ) (Ideal.Quotient.mk _ x)) :
    ∃ h' : a ∈ Y.R, Y.η ⟨a, h'⟩ = algebraMap (UntiltRing V Y.ξ) (UntiltField V Y.ξ) (Ideal.Quotient.mk _ x) := by
  rcases Y with ⟨ξ', d', R', η', k', a', b'⟩
  dsimp only at hξ hα hβ ⊢
  subst hξ
  haveI := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V X.ξ X.dist).2.1
  obtain ⟨hXα, hYα, zα, eXα, eYα⟩ := hα
  obtain ⟨hXβ, hYβ, zβ, eXβ, eYβ⟩ := hβ
  have hYβ0 : η' ⟨β, hYβ⟩ ≠ 0 := by rw [eYβ, ← eXβ]; exact hβ0 hXβ
  have hUβ := isUnitIn_of_eval_ne_zero ⟨X.ξ, d', R', η', k', a', b'⟩ hYβ hYβ0
  have hmem : a ∈ R' := by
    have : a = α * β⁻¹ := by rw [← hab, mul_inv_cancel_right₀ hUβ.2.1]
    rw [this]; exact mul_mem hYα hUβ.2.2
  refine ⟨hmem, ?_⟩
  have e1 : η' ⟨a, hmem⟩ * η' ⟨β, hYβ⟩ = η' ⟨α, hYα⟩ := by rw [← map_mul]; congr 1; exact Subtype.ext hab
  have e2 : X.η ⟨a, ha⟩ * X.η ⟨β, hXβ⟩ = X.η ⟨α, hXα⟩ := by rw [← map_mul]; congr 1; exact Subtype.ext hab
  rw [eYα, ← eXα, ← e2, hx, eXβ, ← eYβ] at e1
  exact mul_right_cancel₀ hYβ0 e1
end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t₀ : Fin m → k}

theorem exists_eq_div_of_isSeparatedSpace (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) {U : PointSpace k K'} (hU : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace U) (A : Subalgebra k K') (hle : A ≤ X.R)
    {f : K'} (hfA : f ∈ A) (hf : X.η ⟨f, hle hfA⟩ ≠ 0) (hsp : ∀ R ∈ spec A, IsUnitIn R f → R ∈ U) (hXU : X.R ∈ U)
    {x : K'} (hx : x ∈ X.R) :
    ∃ b₁ ∈ A, ∃ b₂ ∈ A, ∃ h : b₂ ∈ X.R, X.η ⟨b₂, h⟩ ≠ 0 ∧ x = b₁ / b₂ := by
  have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V X.ξ X.dist).2.1
  let g : A →+* UntiltField V X.ξ := X.η.comp (Subalgebra.inclusion hle).toRingHom
  let q := RingHom.ker g
  have hqp : q.IsPrime := RingHom.ker_isPrime _
  have hmq : ∀ b : A, b ∈ q ↔ X.η ⟨b, hle b.2⟩ = 0 := fun b => RingHom.mem_ker
  have hLX : localizationAt A q ≤ X.R := by
    show Algebra.adjoin k _ ≤ X.R
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact hle hy
    · exact (isUnitIn_of_eval_ne_zero X _ (fun h => hb ((hmq b).2 h))).2.2
  have hAL : A ≤ localizationAt A q := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hinvL : ∀ b : A, b ∉ q → ((b : K'))⁻¹ ∈ localizationAt A q := fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hfq : (⟨f, hfA⟩ : A) ∉ q := fun h => hf ((hmq _).1 h)
  have hLU : localizationAt A q ∈ U :=
    hsp _ ⟨q, hqp, rfl⟩ ⟨hAL hfA, ne_zero_of_eval_ne_zero X _ hf, hinvL _ hfq⟩
  have hdom : Dominates X.R (localizationAt A q) := by
    refine ⟨hLX, fun y ⟨hyL, hnu⟩ => ⟨hLX hyL, fun hu => hnu ?_⟩⟩
    obtain ⟨a, b, hb, hy⟩ := (AdjoinInverseChart.mem_localizationAt_iff hqp).1 hyL
    have hy0 : X.η ⟨y, hLX hyL⟩ ≠ 0 := fun h => ((X.ker _).1 h) hu
    have hbη : X.η ⟨b, hle b.2⟩ ≠ 0 := fun h => hb ((hmq b).2 h)
    have hb0 : (b : K') ≠ 0 := ne_zero_of_eval_ne_zero X _ hbη
    have ha : a ∉ q := by
      rw [hmq]; intro h0; apply hy0
      have e : (⟨y, hLX hyL⟩ : X.R) * ⟨b, hle b.2⟩ = ⟨a, hle a.2⟩ :=
        Subtype.ext (by show y * b = a; rw [hy, div_mul_cancel₀ _ hb0])
      have e' := congrArg X.η e
      rw [map_mul, h0] at e'
      exact (mul_eq_zero.1 e').resolve_right hbη
    refine ⟨hyL, hu.2.1, ?_⟩
    rw [hy, inv_div, div_eq_mul_inv]; exact mul_mem (hAL b.2) (hinvL a ha)
  have hdomX : Dominates X.R X.R := ⟨le_rfl, fun y hy => hy⟩
  haveI := isLocalRing_support X
  have heq : X.R = localizationAt A q := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.eq_of_isSeparatedSpace_of_dominates hU X.R hXU hLU hdomX hdom
  obtain ⟨a, b, hb, rfl⟩ := (AdjoinInverseChart.mem_localizationAt_iff hqp).1 (heq ▸ hx)
  exact ⟨a, a.2, b, b.2, hle b.2, fun h => hb ((hmq b).2 h), rfl⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t₀ : Fin m → k}

theorem exists_mul_eq_of_mul_mem_laurentSubalgebra (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K')
    (hv : AlgebraicIndependent K v) (hA : ∀ y : A, algebraMap K K' (y : K) ∈ X.R) (hvR : ∀ i, v i ∈ X.R)
    (hπ : X.η ⟨_, hA πB⟩ ≠ 0) (hvη : ∀ i, X.η ⟨_, hvR i⟩ ≠ 0) {b₁ b₂ : K'} (h₁ : b₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra A πB v)
    (h₂ : b₂ ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra A πB v) (hb₂ : b₂ ∈ X.R) (hη₂ : X.η ⟨b₂, hb₂⟩ ≠ 0) (a : K)
    (hab : algebraMap K K' a * b₂ = b₁) :
    ∃ α β : A, a * β = α ∧ X.η ⟨_, hA β⟩ ≠ 0 := by
  have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V X.ξ X.dist).2.1
  have hv0 : ∀ i, v i ≠ 0 := fun i => hv.ne_zero i
  have hπ0 : (πB : K) ≠ 0 := by
    intro h0; apply hπ
    have : (⟨algebraMap K K' (πB : K), hA πB⟩ : X.R) = 0 := Subtype.ext (by simp [h0])
    rw [this, map_zero]
  let cA : A →+* X.R := ((algebraMap K K').comp A.val.toRingHom).codRestrict X.R (fun y => hA y)
  let ιR : MvPolynomial (Fin l) A →+* X.R := MvPolynomial.eval₂Hom cA (fun i => ⟨v i, hvR i⟩)
  have hιR : X.R.val.toRingHom.comp ιR = Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField A v := by
    apply MvPolynomial.ringHom_ext
    · intro y; simp [ιR, cA, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField]
    · intro i; simp [ιR, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField]
  have hιR' : ∀ F, ((ιR F : X.R) : K') = Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField A v F := fun F => congrArg (fun φ => φ F) hιR
  obtain ⟨F₂, m₂, hF₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.exists_mul_pow_constMulProdX_eq_evalToField A πB v hπ0 hv0 b₂ h₂
  obtain ⟨F₁, m₁, hF₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.exists_mul_pow_constMulProdX_eq_evalToField A πB v hπ0 hv0 b₁ h₁
  set D := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.constMulProdX A πB l
  let G₂ := F₂ * D ^ m₁
  let G₁ := F₁ * D ^ m₂
  have hG : algebraMap K K' a * Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField A v G₂ = Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField A v G₁ := by
    simp only [G₂, G₁, map_mul, map_pow, ← hF₂, ← hF₁, ← hab]; ring
  have hD : X.η (ιR D) ≠ 0 := by
    simp only [D, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.constMulProdX, map_mul, map_prod, ιR, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    exact mul_ne_zero hπ (Finset.prod_ne_zero_iff.mpr fun i _ => hvη i)
  have hG₂ : X.η (ιR G₂) ≠ 0 := by
    have e : ιR G₂ = ⟨b₂, hb₂⟩ * ιR D ^ (m₂ + m₁) := by
      apply Subtype.ext
      rw [hιR', Subalgebra.coe_mul, Subalgebra.coe_pow, hιR']
      simp only [G₂, map_mul, map_pow, ← hF₂, pow_add]; ring
    rw [e, map_mul, map_pow]
    exact mul_ne_zero hη₂ (pow_ne_zero _ hD)
  have hC : ∀ y : A, X.η (ιR (MvPolynomial.C y)) = X.η ⟨_, hA y⟩ := fun y => by
    rw [show ιR (MvPolynomial.C y) = cA y from MvPolynomial.eval₂Hom_C _ _ _]; rfl
  obtain ⟨d, hd⟩ : ∃ d, X.η ⟨_, hA (G₂.coeff d)⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hG₂
    conv_lhs => rw [G₂.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [← mul_one (G₂.coeff d), ← MvPolynomial.C_mul_monomial, map_mul, map_mul, hC, hall d, zero_mul]
  have hinj := algebraicIndependent_iff_injective_aeval.mp hv
  have hK : MvPolynomial.C a * MvPolynomial.map A.val.toRingHom G₂ = MvPolynomial.map A.val.toRingHom G₁ := by
    apply hinj
    rw [map_mul, MvPolynomial.aeval_C]
    have e := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField_eq_aeval_comp_map A v
    have e₁ := congrArg (fun φ => φ G₁) e
    have e₂ := congrArg (fun φ => φ G₂) e
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e₁ e₂
    have h' := hG; rw [e₁, e₂] at h'; exact h'
  have hc := congrArg (MvPolynomial.coeff d) hK
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hc
  exact ⟨G₁.coeff d, G₂.coeff d, hc, hd⟩
end

theorem existsUnitTwistOfClosedMove {k : Type u} [CommRing k] [IsLocalRing k] (hS : TubePointsHaveSetup k) (hEv : ExistsEvalAtPolydiscPoint k) (hR : ChartRingLeLaurentSubalgebra k) (hM : ClosedMoveIsPolydiscPoint k)
    (hP : PolydiscPointIsClosedMove k) (hF : NormEqOneOnOpenPolydisc k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel.ExistsUnitTwistOfClosedMove k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb _hbig P hP' Q hQ w γ hw
  obtain ⟨S⟩ := hS K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP'
  obtain ⟨q, hqC, hqL⟩ := hM K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP' S Q hQ
  have hcy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V
  have hvw : ∀ i, V.v (w i) = V.v (S.vb i) ∧ V.v (S.vb i) ≠ 0 := by
    intro i
    obtain ⟨vb', c, h1, h2, hc⟩ := hQ.2.2.2 i
    have hc' : V.v c = 1 := by simpa using hc
    have e1 := seminorm_eq_of_isTiltAt Q (hw i)
    rw [seminorm_eq_of_isTiltAt Q h2, map_mul, hc', mul_one] at e1
    have e2 := seminorm_eq_of_isTiltAt P (S.tilt i)
    rw [seminorm_eq_of_isTiltAt P h1] at e2
    have e3 := S.vne i
    rw [seminorm_eq_of_isTiltAt P (S.tilt i)] at e3
    refine ⟨?_, fun h0 => e3 (by rw [h0, NNReal.coe_zero])⟩
    exact_mod_cast e1.symm.trans e2
  choose t ht using fun i => exists_unit_eq_mul_of_v_eq V (hvw i).2 (hvw i).1
  let q' : PolydiscPoint p O S.c.n l := (q.1, q.2.1, fun i => t i * γ i)
  have hqC' : InClosedPolydisc V S.ρ q' := hqC
  have hmem : q'.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {Q.ξ} := by
    rw [← hqL.1]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨e', he'⟩ := hEv K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP' S q' hqC.1 Q.ξ Q.dist hmem
  obtain ⟨Q', hξ', hmv', hL', -, -, -, -⟩ :=
    hP K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP' S q' hqC' Q.ξ Q.dist hqL.1 e' he'
  refine ⟨Q', hmv', fun i => ?_, hξ', ?_⟩
  · have h := hL'.2.2 i
    rwa [show S.vb i * ((q'.2.2 i : Oˣ) : O) = w i * γ i by
      simp only [q', Units.val_mul]; rw [ht i, mul_assoc]] at h
  intro a x ha hx
  have hAQ : ∀ y : S.c.A, algebraMap K K' (y : K) ∈ Q.R := fun y => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (S.c.fch.ι y); exact (hqL.2.1 y s hs).1
  have hvQ : ∀ i, X'.v i ∈ Q.R := fun i => (hw i).1
  have hvη : ∀ i, Q.η ⟨_, hvQ i⟩ ≠ 0 := fun i =>
    eval_ne_zero_of_seminorm_ne_zero Q _ (by rw [seminorm_eq_of_isTiltAt Q (hw i), (hvw i).1]; exact_mod_cast (hvw i).2)
  have hπη : Q.η ⟨algebraMap K K' ((boundaryMonomial S.c : S.c.A) : K), hAQ _⟩ ≠ 0 := by
    obtain ⟨h, e⟩ := hqL.2.1 (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    rw [show (⟨_, hAQ _⟩ : Q.R) = ⟨toExtensionField S.c (boundaryMonomial S.c), h⟩ from rfl, e]
    exact LaurentSubalgebra.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V Q.dist (LaurentSubalgebra.untiltNorm_eval_monomial_ne_zero V S.c.C S.j S.τ S.J S.lift.2.1 S.isFormalExpansionMap q.1 q.2.1 hqC.1 Q.dist)
  have hLQ : laurentSubalgebra (k := k) S.c X'.v ≤ Q.R := by
    unfold laurentSubalgebra; rw [Algebra.adjoin_le_iff]
    rintro y (((⟨a, rfl⟩ | hy) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hAQ a
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact (isUnitIn_of_eval_ne_zero Q _ hπη).2.2
    · exact hvQ i
    · exact (isUnitIn_of_eval_ne_zero Q _ (hvη i)).2.2
  let eQ : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V Q.ξ := Q.η.comp (Subalgebra.inclusion hLQ).toRingHom
  have heQ : IsEvalAt V S.c S.J S.vb X'.v q Q.ξ eQ :=
    ⟨fun a s hs _ => (hqL.2.1 a s hs).2, fun i _ => (hqL.2.2 i).2⟩
  have hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v := hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP' S
  have hRaQ : S.chartRing ≤ Q.R := hRaL.trans hLQ
  have hfn := hF K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hac hCy F₀ N l X' hb P hP' S q hqC.1 Q.ξ Q.dist hmem eQ heQ (hRaL S.fT)
  have hfη : Q.η ⟨S.f, hRaQ S.fT⟩ ≠ 0 := by
    intro h0
    change untiltFieldNorm V Q.ξ (Q.η ⟨S.f, hRaQ S.fT⟩) = 1 at hfn
    rw [h0, ((hcy Q.ξ Q.dist).2.2.2.2.1 0).2 rfl] at hfn
    exact zero_ne_one hfn
  obtain ⟨b₁, hb₁, b₂, hb₂A, hb₂, hη₂, hrep⟩ :=
    exists_eq_div_of_isSeparatedSpace Q X'.F.var.2 S.chartRing hRaQ S.fT hfη S.spec_le hQ.2.1.1 ha
  have hg : ∀ {b}, b ∈ S.chartRing → b ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v := fun hb => by
    rw [← LaurentSubalgebra.laurentSubalgebra_eq]; exact hRaL hb
  obtain ⟨α, β, hαβ, hβη⟩ := exists_mul_eq_of_mul_mem_laurentSubalgebra Q S.c.A (boundaryMonomial S.c) X'.v X'.indep hAQ hvQ hπη hvη (hg hb₁)
    (hg hb₂A) hb₂ hη₂ a (by rw [hrep, div_mul_cancel₀ _ (ne_zero_of_eval_ne_zero Q _ hη₂)])
  have agree : ∀ y : S.c.A, ∃ hX : algebraMap K K' (y : K) ∈ Q.R, ∃ hY : algebraMap K K' (y : K) ∈ Q'.R, ∃ z,
      Q.η ⟨_, hX⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ z) ∧
      Q'.η ⟨_, hY⟩ = algebraMap (UntiltRing V Q'.ξ) (UntiltField V Q'.ξ) (Ideal.Quotient.mk _ z) := by
    intro y; obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (S.c.fch.ι y)
    obtain ⟨h1, e1⟩ := hqL.2.1 y s hs
    obtain ⟨h2, e2⟩ := hL'.2.1 y s hs
    exact ⟨h1, h2, _, e1, e2⟩
  exact exists_mem_support_eval_eq_of_mul_eq Q Q' hξ' (by rw [← map_mul, hαβ]) (agree α) (agree β) (fun _ => hβη) ha hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.UnitTwist
