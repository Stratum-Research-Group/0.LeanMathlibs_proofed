import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ConstantCoefficientUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogTranslationScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem codimLEAt_zero_of_logSubmersive (hB : SpecLocalizationProperties vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hTermMemMonomialsAndNonUnitIff : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk) {j : ℕ}
    {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) (z : Subalgebra vk.integer K) (l : List (LocalPresentation vk K))
    (hl : c.IsPresentationWordAt z l) (hpt : IsPoint z) (hπ : pullback F.X F.π z ⊆ z) (hkeep : MapsCoeffsInto (expansionOfList l).τ (z : Set K))
    (hsc : ∀ m ∈ monomials (pullback F.X F.π) z, ScalesByUnit (z : Set K) (expansionOfList l).τ m)
    (hsub : LogSubmersive (pullback F.X F.π) z (expansionOfList l)) : CodimLEAt c z 0 := by
  classical
  haveI := (expansionOfList l).fin
  obtain ⟨L0, a, hdet⟩ := hsub
  obtain ⟨τ, hτ, -⟩ := hSA.word_hom l
  have hmul : ∀ x y, (expansionOfList l).τ (x * y) = (expansionOfList l).τ x * (expansionOfList l).τ y := by
    intro x y; rw [← hτ, ← hτ, ← hτ, map_mul]
  have hone : (expansionOfList l).τ 1 = 1 := by rw [← hτ, map_one]
  have hzloc : IsLocalSubalgebra z := (hB.pt hpt).1
  choose cc hcc hccQ using fun i : Fin L0.r => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution.exists_ne_zero_mem_polytopeMonoid (vk := vk) L0.t (Pi.single i 1)
  have hmonoQ := hTermMemMonomialsAndNonUnitIff K (pullback F.X F.π) z hpt hπ L0
  have hτc : ∀ c : k, (expansionOfList l).τ (algebraMap k K c) = C (algebraMap k K c) := fun c => by
    rw [← hτ, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  have hT : ∀ i, monomialTerm L0.e (cc i, Pi.single i 1) = algebraMap k K (cc i) * L0.e i := fun i => by
    simp only [monomialTerm]; congr 1
    rw [Fintype.prod_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero], Pi.single_eq_same, zpow_one]
  have hTm : ∀ i, monomialTerm L0.e (cc i, Pi.single i 1) ∈ monomials (pullback F.X F.π) z := fun i => (hmonoQ _ (hccQ i) (hcc i)).1
  have hscal : ∀ i, HasCoeffsIn (z : Set K) (C ((L0.e i : K)⁻¹) * (expansionOfList l).τ (L0.e i)) := by
    intro i
    obtain ⟨w, hw, -, hτm⟩ := hsc _ (hTm i)
    have hC0 : (C (algebraMap k K (cc i)) : MvPowerSeries (expansionOfList l).σ K) ≠ 0 := fun h =>
      hcc i (by simpa using congrArg constantCoeff h)
    rw [hT, hmul, hτc, map_mul, mul_assoc] at hτm
    rw [mul_left_cancel₀ hC0 hτm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (L0.e i).ne_zero, map_one, one_mul]
    exact hw
  let Gs0 : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → MvPowerSeries (expansionOfList l).σ K := fun _ => 1
  let H0 : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → MvPowerSeries (expansionOfList l).σ K :=
    Sum.elim (fun i => C ((L0.e i : K)⁻¹) * (expansionOfList l).τ (L0.e i))
      (Sum.elim (fun i => (expansionOfList l).τ (L0.y i)) (fun i => (expansionOfList l).τ (L0.W i)))
  have hGs0 : ∀ t, HasCoeffsIn (z : Set K) (Gs0 t) ∧ constantCoeff (Gs0 t) = 1 := fun _ => ⟨hasCoeffsIn_one z, map_one _⟩
  have hyz : ∀ i, L0.y i ∈ z := by
    intro i
    have : L0.y i ∈ nonunitsIn z := by
      rw [L0.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    exact this.1
  have hWz : ∀ i, L0.W i ∈ z := fun i => by
    have := L0.res.1 (MvPolynomial.X i) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X i)
    rw [MvPolynomial.aeval_X] at this
    exact this.1
  have hH0 : ∀ t, HasCoeffsIn (z : Set K) (H0 t) := by
    intro t
    rcases t with t | t | t
    · exact hscal t
    · exact hkeep _ (hyz t)
    · exact hkeep _ (hWz t)
  let M0 : Matrix (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) K :=
    Matrix.of fun i l' => coeff (Finsupp.single (a l') 1) (H0 i)
  have hdet0 : IsUnitIn z M0.det := hdet
  have hrow := exists_isUnitIn_entry_of_isUnitIn_det hB z hzloc M0 (fun i l' => hH0 i _) hdet0
  let E : Fin (L0.r + L0.c + L0.d) ≃ (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
  let n0 : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → K :=
    Sum.elim (fun i => monomialTerm L0.e (cc i, Pi.single i 1)) (fun _ => 1)
  let u0 : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → K := Sum.elim (fun _ => 1) (Sum.elim L0.y L0.W)
  let n0' : (Fin L0.r ⊕ Fin L0.c ⊕ Fin L0.d) → K := fun _ => 1
  have U1 : HasUnitCoeff z ((expansionOfList l).τ 1) := by rw [hone]; exact hasUnitCoeff_of_constantCoeff_eq_one z (map_one _)
  refine ⟨l, hl, L0.r + L0.c + L0.d, fun i => n0 (E i), fun i => u0 (E i), fun i => n0' (E i), fun _ => 1, ?_, ?_, ?_⟩
  · rw [L0.dim]; simp
  · intro i
    beta_reduce
    generalize E i = t
    rcases t with t | t | t
    · exact ⟨hTm t, one_mem_monomials _ z hπ, z.one_mem, z.one_mem, U1, U1⟩
    · obtain ⟨l', hl'⟩ := hrow (Sum.inr (Sum.inl t))
      exact ⟨one_mem_monomials _ z hπ, one_mem_monomials _ z hπ, hyz t, z.one_mem, ⟨_, hl'⟩, U1⟩
    · obtain ⟨l', hl'⟩ := hrow (Sum.inr (Sum.inr t))
      exact ⟨one_mem_monomials _ z hπ, one_mem_monomials _ z hπ, hWz t, z.one_mem, ⟨_, hl'⟩, U1⟩
  · have hF : (fun i => C (n0 (E i))⁻¹ * (expansionOfList l).τ (n0 (E i) * u0 (E i))) = fun i => Gs0 (E i) * H0 (E i) := by
      funext i
      generalize E i = t
      rcases t with t | t | t
      · have hc0 : (C (algebraMap k K (cc t))⁻¹ * C (algebraMap k K (cc t)) : MvPowerSeries (expansionOfList l).σ K) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ ((map_ne_zero _).mpr (hcc t)), map_one]
        simp only [n0, u0, Gs0, H0, Sum.elim_inl, mul_one, one_mul]
        rw [hT, hmul, hτc, mul_inv, map_mul]
        linear_combination (C ((L0.e t : K)⁻¹) * (expansionOfList l).τ (L0.e t)) * hc0
      · simp [n0, u0, Gs0, H0]
      · simp [n0, u0, Gs0, H0]
    have hGe : (fun i => C (n0' (E i))⁻¹ * (expansionOfList l).τ (n0' (E i) * 1)) = fun i => Gs0 (E i) := by
      funext i
      simp [n0', Gs0, hone]
    rw [hF, hGe]
    refine ⟨fun i => ⟨hasCoeffsIn_mul z (hGs0 (E i)).1 (hH0 _), (hGs0 (E i)).1, hasUnitCoeff_of_constantCoeff_eq_one z (hGs0 (E i)).2⟩, ?_⟩
    intro D q hq hu hD
    have hdetE : IsUnitIn z (Matrix.det (Matrix.of fun i l' => coeff (Finsupp.single (a (E l')) 1) (H0 (E i)))) := by
      have : (Matrix.of fun i l' => coeff (Finsupp.single (a (E l')) 1) (H0 (E i))) = M0.submatrix E E := rfl
      rw [this, Matrix.det_submatrix_equiv_self]
      exact hdet0
    exact hasUnitCoeff_homogenization_of_isUnitIn_det hB hPowerSeriesExtension z hzloc (fun i => Gs0 (E i)) (fun i => H0 (E i)) (fun i => a (E i))
      (fun i => (hGs0 (E i)).1) (fun i => (hGs0 (E i)).2) (fun i => hH0 _) hdetE D q hq hu hD

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero
