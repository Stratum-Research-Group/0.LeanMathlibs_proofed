import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgebraicPolynomialSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem representsExtendedFamily_of_gaussExtensionProperties (hGaussExtensionProperties : GaussExtensionProperties vk) : RepresentsExtendedFamily vk := by
  intro K K' _ _ _ _ Ω _ _ _ _ s N η η' i v c R₀ S p τ' P P' L L' a e g g' hV hG hc hP hL hP' hL' hPi hEmb
    hBig hGa hloc hcen hMBd hF hExt hRep hgg hgv
  have : IsDomain (MvPowerSeries (Fin p.N) K') := NoZeroDivisors.to_isDomain _
  have hR : η.R = ⊤ := hP.1
  have hR' : η'.R = ⊤ := hP'.1
  have hv : ∀ f, η.v f = η'.v (i f) := hG.1.2
  have hfix : IsInvariantUnderUnitPolydisc η' τ' :=
    (hGaussExtensionProperties.invariantWithRadius_iff p.τ τ' hV hG (fun b => (hc b).1.le) (fun _ => zero_le_one) p.id0 hExt).2 hF.isInvariantUnderUnitPolydisc
  let φ := MvPowerSeries.mapAlgHom (σ := Fin p.N) i
  have hτi : ∀ f, τ' (i f) = φ (p.τ f) := by
    intro f; ext d; simp only [φ, mapAlgHom_apply, coeff_map]; exact hExt.1 f d
  have htop : ∀ f' : K', f' ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by
    intro f'; rw [hV.2]; trivial
  have halg : ∀ f', IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin p.N)) (τ' f') := by
    intro f'
    refine IntermediateField.adjoin_induction k (motive := fun x _ => IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin p.N)) (τ' x))
      (mem := ?_) (algebraMap := ?_) (add := ?_) (inv := ?_) (mul := ?_) (htop f')
    · rintro x (⟨f, rfl⟩ | ⟨b, rfl⟩)
      · rw [hτi]
        exact AlgebraicityOfBoundedSeries.isAlgebraic_of_mem_boundedAlgebraicSeries (MapBoundedAlgebraicSeries.mapAlgHom_mem_boundedAlgebraicSeries η η' i hv hR'
          (IsometricAutomorphisms.mem_boundedAlgebraicSeries_of_isAlgebraic (hF.isInvariantUnderUnitPolydisc f (by rw [hR]; trivial)) (IsometricAutomorphisms.isAlgebraic_expansion hF f)))
      · rw [hExt.2 b]
        exact isAlgebraic_algebraMap (⟨_, AlgebraicityOfBoundedSeries.C_mem_polynomialSubalgebra (v b)⟩ : polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin p.N))
    · intro x
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      exact isAlgebraic_algebraMap (⟨_, AlgebraicityOfBoundedSeries.C_mem_polynomialSubalgebra (algebraMap k K' x)⟩ : polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin p.N))
    · intro x y _ _ hx hy; rw [map_add]; exact hx.add hy
    · intro x _ hx
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero, map_zero]; exact isAlgebraic_zero
      · have hτx : τ' x ≠ 0 := (map_ne_zero τ').2 hx0
        refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hτx) hx ?_
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]; exact isAlgebraic_one
    · intro x y _ _ hx hy; rw [map_mul]; exact hx.mul hy
  have hmem : ∀ f', τ' f' ∈ boundedAlgebraicSeriesAlgebra η' (Fin p.N) := fun f' =>
    Algebra.subset_adjoin (IsometricAutomorphisms.mem_boundedAlgebraicSeries_of_isAlgebraic (hfix f' (by rw [hR']; trivial)) (halg f'))
  refine ⟨hmem, fun ι' hι' f' hf' => ?_⟩
  have hcongr : ∀ (x y : MvPowerSeries (Fin p.N) K') (hx : x ∈ boundedAlgebraicSeriesAlgebra η' (Fin p.N)) (hy : y ∈ boundedAlgebraicSeriesAlgebra η' (Fin p.N)),
      x = y → ι' ⟨x, hx⟩ = ι' ⟨y, hy⟩ := by
    rintro x y hx hy rfl; rfl
  let ι : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ι'.comp ((φ.comp (boundedAlgebraicSeriesAlgebra η (Fin p.N)).val).codRestrict (boundedAlgebraicSeriesAlgebra η' (Fin p.N))
    (fun F => MapBoundedAlgebraicSeries.mapAlgHom_mem_boundedAlgebraicSeriesAlgebra η η' i hv hR' F))
  have hι : IsIsometricEvaluation η P (fun j => a (e j)) ι := by
    refine ⟨fun f h => ?_, fun j h => ?_, fun F => ?_⟩
    · have hm : (C (i f) : MvPowerSeries (Fin p.N) K') ∈ boundedAlgebraicSeriesAlgebra η' (Fin p.N) := by
        have := MapBoundedAlgebraicSeries.mapAlgHom_mem_boundedAlgebraicSeriesAlgebra η η' i hv hR' ⟨_, h⟩
        simpa [mapAlgHom_apply, map_C] using this
      show ι' ⟨φ (C f), _⟩ = P f
      rw [hcongr _ _ _ hm (by simp [φ, mapAlgHom_apply, map_C]), hι'.1, hPi]
    · have hm : (X j : MvPowerSeries (Fin p.N) K') ∈ boundedAlgebraicSeriesAlgebra η' (Fin p.N) := by
        have := MapBoundedAlgebraicSeries.mapAlgHom_mem_boundedAlgebraicSeriesAlgebra η η' i hv hR' ⟨_, h⟩
        simpa [mapAlgHom_apply, map_X] using this
      show ι' ⟨φ (X j), _⟩ = a (e j)
      rw [hcongr _ _ _ hm (by simp [φ, mapAlgHom_apply, map_X]), hι'.2.1]
    · show ‖ι' ⟨φ F.1, _⟩‖ = gaussNorm η F.1
      rw [hι'.2.2]
      unfold gaussNorm
      congr 1
      funext d
      simp only [φ, mapAlgHom_apply, coeff_map]
      exact (hv _).symm
  let α₁ : K' →ₐ[k] Ω := (g' : Ω →ₐ[k] Ω).comp P'
  let α₂ : K' →ₐ[k] Ω := ι'.comp (τ'.codRestrict (boundedAlgebraicSeriesAlgebra η' (Fin p.N)) hmem)
  have hα : ∀ x, α₁ x = α₂ x := by
    intro x
    refine IntermediateField.adjoin_induction k (motive := fun x _ => α₁ x = α₂ x)
      (mem := ?_) (algebraMap := ?_) (add := ?_) (inv := ?_) (mul := ?_) (htop x)
    · rintro x (⟨f, rfl⟩ | ⟨b, rfl⟩)
      · show g' (P' (i f)) = ι' ⟨τ' (i f), _⟩
        rw [hPi, hgg, hRep.2 ι hι f (hRep.1 f)]
        show ι' ⟨φ (p.τ f), _⟩ = _
        exact hcongr _ _ _ _ (hτi f).symm
      · show g' (P' (v b)) = ι' ⟨τ' (v b), _⟩
        have h3 : C (v b) ∈ boundedAlgebraicSeriesAlgebra η' (Fin p.N) := hExt.2 b ▸ hmem (v b)
        rw [hgv, hcongr _ _ _ h3 (hExt.2 b), hι'.1]
    · intro x; rw [AlgHom.commutes, AlgHom.commutes]
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro x _ hx; rw [map_inv₀, map_inv₀, hx]
    · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]
  exact hα f'

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
