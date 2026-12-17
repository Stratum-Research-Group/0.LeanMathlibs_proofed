import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.HenselizationAndUnitCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

theorem isSeparable_of_simple_root {F L : Type*} [Field F] [Field L] [Algebra F L] (x : L) (p : F[X]) (h0 : aeval x p = 0)
    (h1 : aeval x (derivative p) ≠ 0) : IsSeparable F x := by
  have hp : p ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral F x := (IsAlgebraic.isIntegral ⟨p, hp, h0⟩)
  obtain ⟨q, hq⟩ := minpoly.dvd F x h0
  have h2 : aeval x (derivative (minpoly F x)) ≠ 0 := by
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
    exact left_ne_zero_of_mul h1
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 (fun h => h2 (by rw [h, map_zero]))

theorem isSeparable_of_simple_root_over_separable {F L : Type*} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    [Algebra.IsSeparable F E] (y : L) (p : E[X]) (h0 : aeval y p = 0) (h1 : aeval y (derivative p) ≠ 0) :
    IsSeparable F y :=
  IsSeparable.of_algebra_isSeparable_of_isSeparable F (isSeparable_of_simple_root y p h0 h1)

section
variable {R₀ A : Type u} [CommRing R₀] [CommRing A] [IsDomain A] [Algebra R₀ A] (B : Subalgebra R₀ A)

theorem algebraMap_fractionRing_injective : Function.Injective (algebraMap B (FractionRing A)) := by
  have : (algebraMap B (FractionRing A)) = (algebraMap A (FractionRing A)).comp (algebraMap B A) := by
    ext b; exact IsScalarTower.algebraMap_apply B A (FractionRing A) b
  rw [this]; exact (IsFractionRing.injective A (FractionRing A)).comp Subtype.val_injective

instance instFaithfulSMulFractionRing : FaithfulSMul B (FractionRing A) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_fractionRing_injective B)

attribute [local instance] FractionRing.liftAlgebra

theorem exists_map_eq_of_coeff_mem (G : A[X]) (hG : ∀ i, G.coeff i ∈ B) : ∃ Gb : B[X], Gb.map (algebraMap B A) = G := by
  have : G ∈ lifts (algebraMap B A) := (lifts_iff_coeff_lifts G).2 (fun n => ⟨⟨_, hG n⟩, rfl⟩)
  exact (mem_lifts G).1 this

theorem aeval_algebraMap_map_fractionRing (Gb : B[X]) (x : A) :
    aeval (algebraMap A (FractionRing A) x) (Gb.map (algebraMap B (FractionRing B))) =
      algebraMap A (FractionRing A) ((Gb.map (algebraMap B A)).eval x) := by
  rw [aeval_map_algebraMap, aeval_algebraMap_apply, aeval_def, eval_map]

theorem algebraMap_mem_separableClosure_of_simple_root (θ : A) (G : A[X]) (hG : ∀ i, G.coeff i ∈ B) (h0 : G.eval θ = 0)
    (h1 : (derivative G).eval θ ≠ 0) :
    algebraMap A (FractionRing A) θ ∈ separableClosure (FractionRing B) (FractionRing A) := by
  obtain ⟨Gb, rfl⟩ := exists_map_eq_of_coeff_mem B G hG
  refine mem_separableClosure_iff.2 (isSeparable_of_simple_root _ (Gb.map (algebraMap B (FractionRing B))) ?_ ?_)
  · rw [aeval_algebraMap_map_fractionRing, h0, map_zero]
  · rw [derivative_map, aeval_algebraMap_map_fractionRing, ← derivative_map]
    exact fun h => h1 ((IsFractionRing.injective A (FractionRing A)) (by rw [h, map_zero]))

set_option synthInstance.maxHeartbeats 150000 in
theorem exists_simple_root_of_mem_separableClosure (x : A) (hx : algebraMap A (FractionRing A) x ∈ separableClosure (FractionRing B) (FractionRing A)) :
    ∃ G : A[X], (∀ i, G.coeff i ∈ B) ∧ G.eval x = 0 ∧ (derivative G).eval x ≠ 0 := by
  set y := algebraMap A (FractionRing A) x
  set m := minpoly (FractionRing B) y
  have hs : m.Separable := mem_separableClosure_iff.1 hx
  obtain ⟨b, hb, hN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) m
  set N := IsLocalization.integerNormalization (nonZeroDivisors B) m
  have hb0 : algebraMap B (FractionRing A) b ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero hb ((algebraMap_fractionRing_injective B) (by rw [h, map_zero]))
  have key : ∀ (P : B[X]) (q : (FractionRing B)[X]), P.map (algebraMap B (FractionRing B)) = (b • q : (FractionRing B)[X]) →
      algebraMap A (FractionRing A) ((P.map (algebraMap B A)).eval x) =
        algebraMap B (FractionRing A) b * Polynomial.aeval y q := by
    intro P q hP
    rw [← aeval_algebraMap_map_fractionRing, hP, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply, aeval_C,
      ← IsScalarTower.algebraMap_apply]
  have inj := IsFractionRing.injective A (FractionRing A)
  refine ⟨N.map (algebraMap B A), fun i => by rw [Polynomial.coeff_map]; exact (N.coeff i).2, ?_, ?_⟩
  · apply inj; rw [key N m hN, minpoly.aeval, mul_zero, map_zero]
  · rw [derivative_map]
    have h2 : (derivative N).map (algebraMap B (FractionRing B)) = b • derivative m := by
      rw [← derivative_map, hN, derivative_smul]
    intro h
    have := key _ _ h2
    rw [h, map_zero] at this
    exact mul_ne_zero hb0 (hs.aeval_derivative_ne_zero (minpoly.aeval _ _)) this.symm

theorem algebraMap_mem_separableClosure_of_mem (z : A) (hz : z ∈ B) :
    algebraMap A (FractionRing A) z ∈ separableClosure (FractionRing B) (FractionRing A) := by
  have e1 : algebraMap A (FractionRing A) z = algebraMap B (FractionRing A) ⟨z, hz⟩ :=
    (IsScalarTower.algebraMap_apply B A (FractionRing A) ⟨z, hz⟩).symm
  rw [e1, IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing A)]
  exact IntermediateField.algebraMap_mem _ _

theorem algebraMap_mem_separableClosure_of_simple_root_separable_coeffs (x : A) (H : A[X])
    (hH : ∀ i, algebraMap A (FractionRing A) (H.coeff i) ∈ separableClosure (FractionRing B) (FractionRing A))
    (h0 : H.eval x = 0) (h1 : (derivative H).eval x ≠ 0) :
    algebraMap A (FractionRing A) x ∈ separableClosure (FractionRing B) (FractionRing A) := by
  have inj := IsFractionRing.injective A (FractionRing A)
  have hl : H.map (algebraMap A (FractionRing A)) ∈
      lifts (algebraMap (separableClosure (FractionRing B) (FractionRing A)) (FractionRing A)) :=
    (lifts_iff_coeff_lifts _).2 (fun n => ⟨⟨_, hH n⟩, by rw [Polynomial.coeff_map]; rfl⟩)
  obtain ⟨p, hp⟩ := (mem_lifts _).1 hl
  have ev : ∀ q : A[X], ∀ r : (separableClosure (FractionRing B) (FractionRing A))[X],
      r.map (algebraMap _ (FractionRing A)) = q.map (algebraMap A (FractionRing A)) →
      Polynomial.aeval (algebraMap A (FractionRing A) x) r = algebraMap A (FractionRing A) (q.eval x) := by
    intro q r hr
    rw [aeval_def, ← eval_map, hr, eval_map]; exact Polynomial.eval₂_at_apply _ _
  refine mem_separableClosure_iff.2 (isSeparable_of_simple_root_over_separable _ _ p (by rw [ev H p hp, h0, map_zero]) ?_)
  rw [ev (derivative H) (derivative p) (by rw [← derivative_map, hp, derivative_map])]
  exact fun h => h1 (inj (by rw [h, map_zero]))
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

attribute [local instance] FractionRing.liftAlgebra

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

theorem ne_zero_of_hasUnitCoeff {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (h : HasUnitCoeff R F) : F ≠ 0 := by
  obtain ⟨d, hd⟩ := h; rintro rfl; exact hd.2.1 (by rw [map_zero])

theorem polynomialSubalgebra_mono {S S' : Subalgebra vk.integer K} (h : S ≤ S') : polynomialSubalgebra S σ ≤ polynomialSubalgebra S' σ := by
  unfold polynomialSubalgebra; exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono h))

theorem isSeparableAlgebraic_of_isInHenselization (τ : PowerSeriesHom vk K σ) {R S : Subalgebra vk.integer K} (hS : IsFractionSubalgebra S) (hM : IsDeformationMap τ)
    (hC : IsInHenselization R S τ) : IsSeparableAlgebraic vk τ := by
  obtain ⟨hSR, hK, θ, n₀, d₀, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hC
  set B := polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ
  set sep := separableClosure (FractionRing B) (FractionRing (MvPowerSeries σ K))
  have inj := IsFractionRing.injective (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K))
  have hB : ∀ z ∈ B, algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) z ∈ sep :=
    fun z hz => algebraMap_mem_separableClosure_of_mem B z hz
  let T₀ : Subalgebra vk.integer (MvPowerSeries σ K) :=
    { carrier := {z | algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) z ∈ sep}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *; exact IntermediateField.mul_mem _ ha hb
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *; exact IntermediateField.add_mem _ ha hb
      algebraMap_mem' := fun c => hB _ (Subalgebra.algebraMap_mem _ c) }
  have hmono : polynomialSubalgebra S σ ≤ B := polynomialSubalgebra_mono le_top
  have hθ : θ ∈ T₀ := algebraMap_mem_separableClosure_of_simple_root B θ G (fun i => hmono (h3 i)) h4 (ne_zero_of_hasUnitCoeff h5)
  have hT : polynomialSubalgebra S σ ⊔ Algebra.adjoin vk.integer {θ} ≤ T₀ :=
    sup_le (fun z hz => hB z (hmono hz)) (Algebra.adjoin_le (by rintro _ rfl; exact hθ))
  have hτS : ∀ s ∈ S, τ s ∈ T₀ := by
    intro s hs
    obtain ⟨P₁, hP₁, P₂, hP₂, hu, he⟩ := h10.1 s hs
    have hne : algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) P₂ ≠ 0 :=
      fun h => ne_zero_of_hasUnitCoeff hu (inj (by rw [h, map_zero]))
    show algebraMap _ _ (τ s) ∈ sep
    have e : algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) (τ s) =
        algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) P₁ /
          algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) P₂ :=
      eq_div_of_mul_eq hne (by rw [mul_comm, ← map_mul, he])
    rw [e]
    exact IntermediateField.div_mem _ (hT hP₁) (hT hP₂)
  intro f
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hS f
  have hτb : algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) (τ b) ≠ 0 := by
    intro h
    have h' : τ b = 0 := inj (by rw [h, map_zero])
    have := hM b; rw [h', map_zero] at this; exact hb0 this.symm
  have hmem : τ (a / b) ∈ T₀ := by
    show algebraMap _ _ (τ (a / b)) ∈ sep
    have e : algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) (τ (a / b)) =
        algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) (τ a) /
          algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) (τ b) :=
      eq_div_of_mul_eq hτb (by rw [← map_mul, ← map_mul, div_mul_cancel₀ a hb0])
    rw [e]
    exact IntermediateField.div_mem _ (hτS a ha) (hτS b hb)
  exact exists_simple_root_of_mem_separableClosure B _ hmem
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
