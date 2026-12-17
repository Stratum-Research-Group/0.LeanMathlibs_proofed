import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeSubalgebraFlat
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalWeightZero
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalGradedImages
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.traceBlowupChart_le_adjoin_monomialInverse (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (a : K) (μ : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ ≤ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ}) := by
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
  rintro _ ⟨x, -, rfl⟩
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl x.2)) (Algebra.subset_adjoin (Or.inr rfl))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.isHomogeneousIdeal_of_forall_eq_zero {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hG : ∀ x ∈ G, x = 0) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_eq_bot hG]
  intro f hf n h
  have h0 : (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0 := by rw [Ideal.mem_bot.1 hf]; rfl
  have e : (⟨_, h⟩ : R) = 0 := Subtype.ext (by simp [h0])
  rw [e]
  exact Ideal.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.le_weightZeroSubalgebra_of_weights {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) {D : Fin r}
    (hw : ∀ f ∈ X, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → f ≠ 0 → lam D = 0) : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
  intro x hx
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff]
  intro n hn
  refine hw _ (hX x hx n) n (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n x) ?_
  intro h0
  have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff n) h0
  simp only [coeff_single, Finsupp.single_eq_same] at this
  exact Finsupp.mem_support_iff.1 hn (by simpa using this)

end

section

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_comp_eq (φ : K →+* K') :
    (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ := funext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap φ)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.saturation_of_flat_baseChange {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {φ : K →+* K'} {B : Set K'} {a : K} {μ : Fin r → ℤ} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hf : single μ a ∈ X) (hGX : G ⊆ X) (ψ : X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)
    (hψ : ∀ x : X, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) (hfl : ψ.Flat) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X, ∀ N : ℕ, z * (single μ (φ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' G) → z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) := by
  intro z hz N h
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChange_preserves_saturation k K K' r X φ B a μ G hf hGX ψ hψ hfl z hz N (by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_comp_eq]; exact h)
  rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_comp_eq] at this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_span_inter_of_idealOfSet_eq {O V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} (hOV : O ≤ V) {T T' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} (hTO : T ⊆ O)
    (heq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O T = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O T') : ∀ w ∈ T, w ∈ V → w ∈ Submodule.span V {w | w ∈ T' ∧ w ∈ V} := by
  intro w hw _
  have h1 : (⟨w, hTO hw⟩ : O) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O T' := heq ▸ Ideal.subset_span hw
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_le_of_mem_span hOV (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span (le_refl O) T' _ h1)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.strictTransform_ideals_eq {R X R' X' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) (hRX' : R' ≤ X') (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X)
    (hX' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X') (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hR' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R')
    {φ₁ φ₂ : K →+* K'} {B : Set K'} {D : Fin r} {U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} {Q Q' : K'}
    (hS1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) U V Q) (hS2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') U V Q')
    (hXV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X ≤ V) (hX'V : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' ≤ V)
    {a a' : K} {μ μ' : Fin r → ℤ} (hf : single μ a ∈ X) (hf' : single μ' a' ∈ X') (ha : φ₁ a ≠ 0)
    (ha' : φ₂ a' ≠ 0) (hff : single μ' (φ₂ a') * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ a) μ ∈ V)
    (hff' : single μ (φ₁ a) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₂ a') μ' ∈ V)
    {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ R) (hG'R : G' ⊆ R') (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G))
    (hG' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R' G'))
    (hGG : ∀ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' G, w ∈ V → w ∈ Submodule.span V {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ∧ w ∈ V})
    (hGG' : ∀ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G', w ∈ V → w ∈ Submodule.span V {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' G ∧ w ∈ V})
    (hsat : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X, ∀ N : ℕ, z * (single μ (φ₁ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' G) →
        z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G))
    (hsat' : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X', ∀ N : ℕ, z * (single μ' (φ₂ a') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G') →
        z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G')) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G')) := by
  refine le_antisymm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem fun y hy hyT => ?_) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem fun y hy hyT => ?_)
  · obtain ⟨z, hz, rfl⟩ := hyT
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.strictTransform_transfer hRX' hX' hR' hS2 hXV hf hf' ha hff hG'R hG' hGG hsat' hz hy
  · obtain ⟨z, hz, rfl⟩ := hyT
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.strictTransform_transfer hRX hX hR hS1 hX'V hf' hf ha' hff' hGR hG hGG' hsat hz hy

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.boundary_ideals_eq {X X' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) (hX' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X')
    {φ₁ φ₂ : K →+* K'} {B : Set K'} {D : Fin r} {U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} {Q Q' : K'}
    (hS1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) U V Q) (hS2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') U V Q')
    (hXV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X ≤ V) (hX'V : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' ≤ V)
    {a a' : K} {μ μ' : Fin r → ℤ} (hf : single μ a ∈ X) (hf' : single μ' a' ∈ X') (ha : φ₁ a ≠ 0)
    (ha' : φ₂ a' ≠ 0) (hff : single μ' (φ₂ a') * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ a) μ ∈ V)
    (hff' : single μ (φ₁ a) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₂ a') μ' ∈ V) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X {single μ a}) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X' {single μ' a'}) := by
  refine le_antisymm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem fun y hy hyT => ?_) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem fun y hy hyT => ?_)
  · obtain ⟨z, hz, rfl⟩ := hyT
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.boundary_transfer hX' hS2 hXV hf hf' ha' hff' hz hy
  · obtain ⟨z, hz, rfl⟩ := hyT
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.boundary_transfer hX hS1 hX'V hf' hf ha hff hz hy

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalGradedImages
