import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem algebraicIndependent_of_isSeparablyGenerated {σ : Type} [Fintype σ] (x : σ → K) (hs : IsSeparablyGenerated vk x)
    (ht : Algebra.trdeg k K = (Fintype.card σ : ℕ)) : AlgebraicIndependent k x := by
  classical
  have hint : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) K :=
    ⟨fun f => (hs f).isIntegral.isAlgebraic⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range x)) (IntermediateField.adjoin k (Set.range x)) K
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x (by rw [ht]; simp)
  exact hb.1

theorem exists_algHom_adjoin_constantCoeff {σ : Type} [Fintype σ] (x : σ → K) (hx : AlgebraicIndependent k x)
    (w : σ → MvPowerSeries σ K) (hw : ∀ i, constantCoeff (w i) = x i) :
    ∃ φ : IntermediateField.adjoin k (Set.range x) →ₐ[k] MvPowerSeries σ K,
      (∀ a, constantCoeff (φ a) = a) ∧
      ∀ i, φ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ = w i := by
  classical
  set ψ : MvPolynomial σ k →ₐ[k] MvPowerSeries σ K := MvPolynomial.aeval w
  have hc : ∀ p, constantCoeff (ψ p) = MvPolynomial.aeval x p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ, MvPowerSeries.algebraMap_apply]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [ψ, map_mul, hw] at hp ⊢; exact Or.inl rfl
  have hu : ∀ y : nonZeroDivisors (MvPolynomial σ k), IsUnit (ψ y) := by
    intro y
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hc]
    have hy : (y : MvPolynomial σ k) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    have := (algebraicIndependent_iff_injective_aeval.1 hx).ne hy
    simpa using this
  let L : FractionRing (MvPolynomial σ k) →ₐ[k] MvPowerSeries σ K :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial σ k)) (f := ψ) hu
  refine ⟨L.comp hx.reprField, ?_, ?_⟩
  · intro a
    have key : (constantCoeff : MvPowerSeries σ K →+* K).comp (L : FractionRing (MvPolynomial σ k) →+* MvPowerSeries σ K) =
        (IntermediateField.adjoin k (Set.range x)).val.toRingHom.comp hx.aevalEquivField.toAlgHom.toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial σ k))
      apply MvPolynomial.ringHom_ext
      · intro r; simp [L, ψ, MvPowerSeries.algebraMap_apply]
      · intro i; simp [L, ψ, hw]
    have := congrArg (fun F => F (hx.reprField a)) key
    simpa [AlgebraicIndependent.reprField] using this
  · intro i
    have : hx.reprField ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ =
        algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i) := by
      apply hx.aevalEquivField.injective
      simp [AlgebraicIndependent.reprField]
      ext; simp
    simp [this, L, ψ]

theorem aevalEquivField_algebraMap_X {σ : Type} (x : σ → K) (hx : AlgebraicIndependent k x) (i : σ) :
    hx.aevalEquivField (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)) =
      ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ := by
  ext; simp

theorem algHom_ext_adjoin {σ : Type} (x : σ → K) (hx : AlgebraicIndependent k x) {T : Type*} [CommRing T] [Algebra k T]
    (A B : IntermediateField.adjoin k (Set.range x) →ₐ[k] T)
    (h : ∀ i, A ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ = B ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩) :
    A = B := by
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := hx.aevalEquivField.surjective a
  have : A.comp (hx.aevalEquivField : FractionRing (MvPolynomial σ k) →ₐ[k] _) =
      B.comp (hx.aevalEquivField : FractionRing (MvPolynomial σ k) →ₐ[k] _) := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial σ k))
    apply MvPolynomial.algHom_ext
    intro i
    show A (hx.aevalEquivField (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i))) =
      B (hx.aevalEquivField (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)))
    rw [aevalEquivField_algebraMap_X]
    exact h i
  exact congrArg (fun T => T b) this

def PlainMvPowerSeries (σ : Type) (K : Type u) [Field K] : Type u := MvPowerSeries σ K
noncomputable instance instCommRingPlainMvPowerSeries {σ : Type} : CommRing (PlainMvPowerSeries σ K) := inferInstanceAs (CommRing (MvPowerSeries σ K))

theorem exists_isDeformationMap_eq {σ : Type} [Fintype σ] (x : σ → K) (hx : AlgebraicIndependent k x) (hs : IsSeparablyGenerated vk x)
    (w : σ → MvPowerSeries σ K) (hw : ∀ i, constantCoeff (w i) = x i)
    (hwI : ∀ i, w i - C (x i) ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K))) :
    ∃ q : PowerSeriesHom vk K σ, IsDeformationMap q ∧ ∀ i, q (x i) = w i := by
  classical
  set F := IntermediateField.adjoin k (Set.range x) with hF
  obtain ⟨φ, hφc, hφx⟩ := exists_algHom_adjoin_constantCoeff x hx w hw
  have : Algebra.IsSeparable F K := ⟨hs⟩
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let I : Ideal (PlainMvPowerSeries σ K) := Ideal.span (Set.range (X : σ → MvPowerSeries σ K))
  have : IsAdicComplete I (PlainMvPowerSeries σ K) :=
    inferInstanceAs (IsAdicComplete (Ideal.span (Set.range (X : σ → MvPowerSeries σ K))) (MvPowerSeries σ K))
  let _ : Algebra F (PlainMvPowerSeries σ K) := (φ : F →+* MvPowerSeries σ K).toAlgebra
  let mk : MvPowerSeries σ K →+* PlainMvPowerSeries σ K ⧸ I := Ideal.Quotient.mk I
  let Cₐ : K →ₐ[k] MvPowerSeries σ K := (Algebra.ofId K (MvPowerSeries σ K)).restrictScalars k
  let J : Ideal (MvPowerSeries σ K) := Ideal.span (Set.range (X : σ → MvPowerSeries σ K))
  have key : ∀ a : F, φ a - C (a : K) ∈ J := by
    intro a
    have : ((Ideal.Quotient.mkₐ k J).comp φ) = ((Ideal.Quotient.mkₐ k J).comp Cₐ).comp F.val := by
      apply algHom_ext_adjoin x hx
      intro i
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hφx]
      rw [Ideal.Quotient.eq]
      simpa [Cₐ, MvPowerSeries.algebraMap_apply] using hwI i
    have h2 := congrArg (fun T => T a) this
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
    have h3 := Ideal.Quotient.eq.1 h2
    simpa [Cₐ, MvPowerSeries.algebraMap_apply] using h3
  let f₀ : K →ₐ[F] PlainMvPowerSeries σ K ⧸ I :=
    { toRingHom := mk.comp (C : K →+* MvPowerSeries σ K)
      commutes' := by
        intro a
        show mk (C (a : K)) = Ideal.Quotient.mk I (φ a)
        exact (Ideal.Quotient.eq.2 (key a)).symm }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := F) (A := K) f₀
  have hIle : ∀ G : MvPowerSeries σ K, G ∈ J → constantCoeff G = 0 := by
    intro G hG
    have : J ≤ RingHom.ker (constantCoeff : MvPowerSeries σ K →+* K) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp
    exact this hG
  let q : PowerSeriesHom vk K σ :=
    { toRingHom := (g : K →+* PlainMvPowerSeries σ K)
      commutes' := by
        intro c
        have h1 : (g (algebraMap F K (algebraMap k F c)) : MvPowerSeries σ K) = φ (algebraMap k F c) :=
          g.commutes _
        have h2 : algebraMap F K (algebraMap k F c) = algebraMap k K c := rfl
        rw [h2, φ.commutes] at h1
        exact h1 }
  refine ⟨q, ?_, ?_⟩
  · intro f
    have h1 := congrArg (fun T => T f) hg
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
    have h2 : (show MvPowerSeries σ K from g f) - C f ∈ J := Ideal.Quotient.eq.1 h1
    have h3 := hIle _ h2
    rw [map_sub, sub_eq_zero] at h3
    rw [constantCoeff_C] at h3
    exact h3
  · intro i
    have : (x i : K) = algebraMap F K ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ := rfl
    show (g (x i) : MvPowerSeries σ K) = w i
    rw [this]
    exact (g.commutes _).trans (hφx i)

theorem exists_isTranslationBall {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool) (hs : IsSeparablyGenerated vk x)
    (ht : Algebra.trdeg k K = (Fintype.card σ : ℕ)) (hε : ∀ i, ε i = true → x i ≠ 0) :
    ∃ q : PowerSeriesHom vk K σ, IsTranslationBall vk q x ε := by
  classical
  have hx := algebraicIndependent_of_isSeparablyGenerated x hs ht
  let w : σ → MvPowerSeries σ K := fun i =>
    if ε i then C (x i) * (1 + C 1 * X i) else C (x i) + C 1 * X i
  have hX : ∀ i, (X i : MvPowerSeries σ K) ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) :=
    fun i => Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨q, hq, hqx⟩ := exists_isDeformationMap_eq x hx hs w (by intro i; by_cases h : ε i <;> simp [w, h]) (by
    intro i
    by_cases h : ε i
    · simp only [w, h, if_true, mul_add, mul_one, add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hX i))
    · simp only [w, h, if_false, Bool.false_eq_true, add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ (hX i))
  exact ⟨q, hq, hs, ht, hqx, hε⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
