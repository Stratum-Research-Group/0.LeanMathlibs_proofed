import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOverCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace SeriesTransport
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

noncomputable def evalCoords (A : FormalFlow L) : MvPolynomial (Option (Fin A.D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] L :=
  MvPolynomial.aeval fun o : Option (Fin A.D) => o.elim A.x0 A.tt

theorem algHom_comp_evalCoords (A : FormalFlow L) (ψ : L →ₐ[k] Ω) :
    (ψ : L →+* Ω).comp (evalCoords A).toRingHom =
      (MvPolynomial.aeval fun o : Option (Fin A.D) => o.elim (ψ A.x0) fun i => ψ (A.tt i) :
        MvPolynomial (Option (Fin A.D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    show ψ (evalCoords A (MvPolynomial.C c)) = MvPolynomial.aeval _ (MvPolynomial.C c)
    rw [evalCoords, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact ψ.commutes (c : k)
  · intro o
    show ψ (evalCoords A (MvPolynomial.X o)) = MvPolynomial.aeval _ (MvPolynomial.X o)
    rw [evalCoords, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    cases o <;> rfl

theorem algHom_eval_map_evalCoords (A : FormalFlow L) (ψ : L →ₐ[k] Ω) (P : Polynomial (MvPolynomial (Option (Fin A.D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) :
    ψ ((P.map (evalCoords A).toRingHom).eval A.θ) =
      (P.map (MvPolynomial.aeval fun o : Option (Fin A.D) => o.elim (ψ A.x0) fun i => ψ (A.tt i)).toRingHom).eval (ψ A.θ) := by
  have h := apply_eval_map P (evalCoords A).toRingHom (ψ : L →+* Ω) A.θ
  rw [algHom_comp_evalCoords] at h
  exact h

theorem eval_map_evalCoords_mem_axisRing (A : FormalFlow L) (P : Polynomial (MvPolynomial (Option (Fin A.D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) :
    (((P.map (evalCoords A).toRingHom).eval A.θ : L) : Ω) ∈ A.Sg := by
  have hr : ∀ x, evalCoords A x ∈ axisSubalgebra A := by
    intro x
    have hx : evalCoords A x ∈ (evalCoords A).range := ⟨x, rfl⟩
    rw [evalCoords, MvPolynomial.aeval_range] at hx
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))
      (Set.range fun o : Option (Fin A.D) => o.elim A.x0 A.tt) ≤ axisSubalgebra A) hx
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact A.x0_mem
    | some i => exact A.tt_mem i
  have hθ : A.θ ∈ axisSubalgebra A := etaleGenerator_mem_axisRing A
  show _ ∈ axisSubalgebra A
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hr _) (pow_mem hθ _)

theorem etalePoly_eval_etaleGenerator_eq_zero (A : FormalFlow L) : (A.G.map (evalCoords A).toRingHom).eval A.θ = 0 := by
  apply Subtype.val_injective
  exact (algHom_eval_map_evalCoords A L.val A.G).trans A.G_root

theorem norm_derivative_etalePoly_eval_etaleGenerator_eq_one (A : FormalFlow L) : ‖((((Polynomial.derivative A.G).map (evalCoords A).toRingHom).eval A.θ : L) : Ω)‖ = 1 := by
  have h1 := algHom_eval_map_evalCoords A L.val (Polynomial.derivative A.G)
  have h := A.G_unit
  rw [Polynomial.derivative_map] at h
  change ‖L.val _‖ = 1
  rw [h1]
  exact h

noncomputable def transportAlongEmbedding (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1)
    (hQc : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖(f' : Ω)‖ < 1 → ‖Q f'‖ < 1) (hlaw : ‖Q A.lawc‖ ≤ 1) :
    FormalFlow Q.fieldRange where
  τ := transportSeriesMap Q A.τ
  τ0 := constantCoeff_transportSeriesMap Q A.τ A.τ0
  cap := A.cap
  cap_pos := A.cap_pos
  cap_lt := A.cap_lt
  Sg := localizationAtCenterSubalgebra (normValuation Ω) (imageSubalgebra Q A)
  Sg_aff := by
    obtain ⟨B, hB, hS⟩ := A.Sg_aff
    exact ⟨_, isAffineModel_map_comap Q A hQ hB hS, centerSubalgebra_imageSubalgebra_eq_localizationAtCenter Q A hQ hB hS⟩
  Sg_co := fun f e hf => seriesCoeff_mem_centerSubalgebra _ (constantCoeff_transportSeriesMap Q A.τ A.τ0) (imageSubalgebra Q A) (imageSubalgebra_subset_fieldRange Q A)
    (fun y hy e => seriesCoeff_mem_centerSubalgebra_imageSubalgebra Q A y hy e) f hf e
  D := A.D
  tt := fun i => equivFieldRange Q (A.tt i)
  tt_mem := fun i => le_centerSubalgebra _ ⟨A.tt i, A.tt_mem i, rfl⟩
  sepAlg := isSeparable_over_adjoin_range_coord Q A
  r := A.r
  bd := A.bd
  bd_inj := A.bd_inj
  bd_lt := fun i => hQc _ (A.tt_mem _) (A.bd_lt i)
  ϖ := A.ϖ
  ϖ_ne := A.ϖ_ne
  ϖ_lt := A.ϖ_lt
  x0 := equivFieldRange Q A.x0
  x0_mem := le_centerSubalgebra _ ⟨A.x0, A.x0_mem, rfl⟩
  x0_lt := hQc _ A.x0_mem A.x0_lt
  prod_eq := by rw [← map_prod, ← map_mul, A.prod_eq, AlgEquiv.commutes]
  ax0 := fun i e => by
    rw [seriesCoeff_transportSeriesMap, coe_equivFieldRange, ← map_div₀]
    refine le_centerSubalgebra _ ⟨_, ?_, rfl⟩
    show ((PowerSeries.coeff e (A.τ (A.tt (A.bd i))) / A.tt (A.bd i) : L) : Ω) ∈ A.Sg
    rw [IntermediateField.coe_div]
    exact A.ax0 i e
  θ := equivFieldRange Q A.θ
  G := A.G
  G_monic := A.G_monic
  G_root := by
    have := algHom_eval_map_evalCoords A Q A.G
    rw [etalePoly_eval_etaleGenerator_eq_zero, map_zero] at this
    exact this.symm
  G_unit := by
    rw [Polynomial.derivative_map]
    have := algHom_eval_map_evalCoords A Q (Polynomial.derivative A.G)
    change ‖(Polynomial.map (MvPolynomial.aeval fun o : Option (Fin A.D) => o.elim (Q A.x0) fun i => Q (A.tt i)).toRingHom
      (Polynomial.derivative A.G)).eval (Q A.θ)‖ = 1
    rw [← this]
    exact norm_apply_eq_one_of_mem_axisRing Q A hQ (eval_map_evalCoords_mem_axisRing A _) (norm_derivative_etalePoly_eval_etaleGenerator_eq_one A)
  Sg_std := by
    have hB : (A.Sg : Set Ω) = localizationAtCenter (normValuation Ω) ((Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert A.θ (insert A.x0 (Set.range A.tt)))).map (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) := by
      rw [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]; exact A.Sg_std
    rw [← centerSubalgebra_map_eq_centerSubalgebra_imageSubalgebra Q A hQ _ hB]
    show localizationAtCenter (normValuation Ω) _ = localizationAtCenter (normValuation Ω) _
    rw [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]; rfl
  poly := fun i => by
    obtain ⟨d, hd⟩ := A.poly i
    refine ⟨d, fun e he => ?_⟩
    rw [seriesCoeff_transportSeriesMap]
    have : PowerSeries.coeff e (A.τ (A.tt i)) = 0 := Subtype.val_injective (hd e he)
    rw [this, map_zero]
  lawc := equivFieldRange Q A.lawc
  law_le := hlaw
  toPowerSeries_lawConstant := by rw [transportSeriesMap_equivFieldRange, A.toPowerSeries_lawConstant, PowerSeries.map_C]; rfl
  law := seriesCoeff_transportSeriesMap_coeff_eq_sum Q A

end SeriesTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
