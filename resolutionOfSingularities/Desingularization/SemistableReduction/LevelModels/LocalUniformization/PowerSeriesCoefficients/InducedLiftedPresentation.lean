import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AwayCoverSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

section
variable {L : Type u} [Field L] [Algebra k L] {σ : Type} {S : Subalgebra vk.integer L}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ L} (hF : HasCoeffsIn (S : Set L) F) (hG : HasCoeffsIn (S : Set L) G) :
    HasCoeffsIn (S : Set L) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ (fun x _ => S.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_C {x : L} (hx : x ∈ S) : HasCoeffsIn (S : Set L) (C x : MvPowerSeries σ L) := fun d => by
  classical
  rw [coeff_C]
  split_ifs
  exacts [hx, S.zero_mem]

theorem hasCoeffsIn_one : HasCoeffsIn (S : Set L) (1 : MvPowerSeries σ L) := by
  rw [← map_one (C (σ := σ) (R := L))]
  exact hasCoeffsIn_C S.one_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ L} (hF : HasCoeffsIn (S : Set L) F) (n : ℕ) :
    HasCoeffsIn (S : Set L) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

end

theorem scalesByUnit_of_ideal_eq_span (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hKp : CoeffPreservationProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {π : IdealSheaf vk K}
    {p : LocalPresentation vk K} {A₁ : Subalgebra vk.integer K} (hA₁ : GlobalPrincipalization.IsAffineChart A₁) (hA₁X : spec A₁ ⊆ X) {g : K} (hg : g ∈ A₁)
    (hg0 : g ≠ 0) (hπ : ∀ R ∈ spec A₁, π R = span R {g})
    (hst : ∀ R ∈ spec A₁, ∀ f ∈ pullback X π R, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (pullback X π R)) (p.τ f)) : ScalesByUnit A₁ p.τ g := by
  refine ⟨C g⁻¹ * p.τ g, fun d => ?_, ?_, ?_⟩
  · refine hB.mem_local.mpr ?_
    intro R hR
    have hpt : IsPoint R := ⟨A₁, hA₁, hR⟩
    obtain ⟨hRl, hRn, -⟩ := hB.pt hpt
    have hAR : A₁ ≤ R := (hB.spec_iff.mp hR).2.1
    have hpull : pullback X π R = span R {g} := by
      rw [pullback_eq_span hV hX (hA₁X hR) hRl, hπ R hR, span_span]
    have h1 := hst R hR g (by rw [hpull]; exact subset_span R _ rfl)
    rw [hpull] at h1
    obtain ⟨u, hu, -, hτ⟩ := hKp.princ p.τ p.id0 hRn (hAR hg) hg0 h1
    have : C g⁻¹ * p.τ g = u := by
      rw [hτ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg0, map_one, one_mul]
    rw [this]
    exact hu d
  · rw [map_mul, constantCoeff_C, p.id0, inv_mul_cancel₀ hg0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]

theorem inducesPresentation_liftPresentation [Fintype ι] (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation vk K) {A₀ : Subalgebra vk.integer K} (hK : MapsCoeffsInto p.τ (A₀ : Set K)) (hT : p.T ∈ A₀) :
    InducesPresentation A₀ ((i.restrictScalars vk.integer).comp A₀.val) p (liftPresentation hPowerSeriesExtension i v N hQ p) := by
  refine ⟨rfl, fun a => rfl, ⟨hT, rfl⟩, fun f d => ⟨?_, ?_⟩⟩
  · exact hK f f.2 _
  · show coeff d ((liftPresentation hPowerSeriesExtension i v N hQ p).τ (i f)) = i (coeff _ (p.τ f))
    rw [liftPresentation_expansion_map]
    change i (coeff (d : Fin p.N →₀ ℕ) (p.τ f)) =
      i (coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) (d : Fin p.N →₀ ℕ)) (p.τ f))
    rw [finCongr_refl]
    exact congrArg (fun e : Fin p.N →₀ ℕ => i (coeff e (p.τ f))) (Finsupp.equivMapDomain_refl _).symm

theorem adjoinCubeCoordinates_le_cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) :
    adjoinCubeCoordinates i A g v N ≤ cubeChartOfGenerator i A g v N := le_normalization _

theorem map_mem_cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) {a : K}
    (ha : a ∈ A) : i a ∈ cubeChartOfGenerator i A g v N :=
  adjoinCubeCoordinates_le_cubeChartOfGenerator i A g v N (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
