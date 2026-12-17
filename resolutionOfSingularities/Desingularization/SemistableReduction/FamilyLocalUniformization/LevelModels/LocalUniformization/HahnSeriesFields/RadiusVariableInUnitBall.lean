import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ChartRingInProductChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.VarsCloseOnSpecializationBalls
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

private theorem radiusVar_mem_adjoinParams : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] :=
  (le_sup_right : adjoin k _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

private theorem radiusVar_mem_adjoinParams_gaussVar (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b :=
  (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams _ Z.b) radiusVar_mem_adjoinParams

private theorem extensionEmbedding_radiusVar (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Z.Qb ⟨Y.u, radiusVar_mem_adjoinParams_gaussVar Z⟩ = Y.u :=
  (Z.Qb_Q ⟨Y.u, radiusVar_mem_adjoinParams⟩ _ rfl).trans (Y.Q_u _ rfl)

theorem norm_sub_radiusVar_lt_of_isInUnitBall (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j : Fin Z.m) (D : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ThetaDynamics (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))
    (hc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.DynamicsHypotheses Z D H₀) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.EventuallyForSpecializations Z j H₀ fun _ _ C' S => ∀ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) S C'.x π →
      ∀ z : S, (z : Ω) = Y.u → ‖π z - Y.u‖ < ‖Y.u‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hIF, -, -, -, hH₀⟩ := hc
  have huR : Y.u ∈ Z.R₁.R := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.mem_ring_of_isGroundMaximalIdealMultiple Z.R₁ _ (hIF 0)
  obtain ⟨γ, hγ, e, he, we, cc, hcu⟩ := Z.mono.1
  obtain ⟨gu, Bu, hgu, nBu, tu⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.exists_map_mem_localizationAtCenter_of_mem_ring Z H₀ hH₀ _ huR
  obtain ⟨ge, Be, hge, nBe, te⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.exists_map_mem_localizationAtCenter_of_mem_ring Z H₀ hH₀ _ he
  classical
  refine ⟨{Bu, Be, ge}, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨hTh, hCR, ⟨hr, hx⟩, -, -, -, -, hS⟩ := hG
  have nB : ∀ h ∈ ({Bu, Be, ge} : Finset _), ‖ϑ h‖ = ‖Z.Qb h‖ := hn
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  have gu_eq : gu = ⟨Y.u, radiusVar_mem_adjoinParams_gaussVar Z⟩ := inj (by rw [hgu, extensionEmbedding_radiusVar])
  have ϑu : ϑ ⟨Y.u, radiusVar_mem_adjoinParams_gaussVar Z⟩ = Y.u := hTh.2.2.2 0 _ rfl
  have hCRs : ∀ f, f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) → f ∈ C'.R := by
    intro f hf; rw [← SetLike.mem_coe, hCR]; exact hf
  have uC : Y.u ∈ C'.R := by
    have := tu ϑ (by rw [nB Bu (by simp), nBu]); rw [gu_eq, ϑu] at this; exact hCRs _ this
  have eC : ϑ ge ∈ C'.R := hCRs _ (te ϑ (by rw [nB Be (by simp), nBe]))
  have eN : ‖ϑ ge‖ = 1 := by
    rw [nB ge (by simp), hge]; change ‖e‖₊ = 1 at we; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) we; simpa using this
  choose fx hfx using hx
  have hprod : ∀ φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω, φ (algebraMap k _ γ * ge * ∏ i, fx i ^ cc (Fin.cast hr i)) =
      algebraMap k Ω γ * φ ge * ∏ i, φ (fx i) ^ cc (Fin.cast hr i) := by
    intro φ; rw [map_mul, map_mul, AlgHom.commutes, map_prod]; simp only [map_zpow₀]
  have hrel : ⟨Y.u, radiusVar_mem_adjoinParams_gaussVar Z⟩ = algebraMap k _ γ * ge * ∏ i, fx i ^ cc (Fin.cast hr i) := by
    apply inj
    rw [extensionEmbedding_radiusVar, hprod, hge]
    refine hcu.trans ?_
    congr 1
    rw [← (finCongr hr).prod_comp fun j => Z.R₁.x j ^ cc j]
    exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).1]; rfl
  have umono : C'.IsMonomial Y.u := by
    refine ⟨γ, hγ, ϑ ge, eC, by change ‖ϑ ge‖₊ = 1; exact NNReal.eq (by simpa using eN), fun i => cc (Fin.cast hr i), ?_⟩
    calc Y.u = ϑ ⟨Y.u, radiusVar_mem_adjoinParams_gaussVar Z⟩ := ϑu.symm
      _ = ϑ (algebraMap k _ γ * ge * ∏ i, fx i ^ cc (Fin.cast hr i)) := by rw [hrel]
      _ = algebraMap k Ω γ * ϑ ge * ∏ i, C'.x i ^ cc (Fin.cast hr i) := by
        rw [hprod]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).2]
  intro π hπ z hz
  have hRS : C'.R ≤ S := fun f hf => by rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.mem_localHenselization_of_mem _ _ f hf
  have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.norm_map_sub_lt_of_isMonomial C' S hRS S.val π (fun f _ h1 => by
      have := hπ.1 f; simp only [Subalgebra.coe_val]; rw [h1]
      change ‖π f - f‖₊ < 1 at this; exact_mod_cast this)
    (fun i f hf => by
      have := hπ.2 i f hf; simp only [Subalgebra.coe_val]; rw [← hf] at this
      change ‖π f - f‖₊ < ‖(f : Ω)‖₊ at this; exact_mod_cast this) ⟨Y.u, hRS uC⟩ umono
  have ez : z = ⟨Y.u, hRS uC⟩ := Subtype.ext hz
  rw [ez]
  simpa using this

theorem norm_sub_boundaryCoord_lt_of_isInUnitBall (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j₀ : Fin Z.m) (D : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ThetaDynamics (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))
    (hc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.DynamicsHypotheses Z D H₀) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.EventuallyForSpecializations Z j₀ H₀ fun _ ϑ C' S => ∀ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) S C'.x π →
      ∀ j (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b), Z.Qb f = Z.R₁.x j → ‖ϑ f‖ = ‖Z.R₁.x j‖ ∧ ϑ f ∈ C'.R ∧
        ∀ z : S, (z : Ω) = ϑ f → ‖π z - ϑ f‖ < ‖ϑ f‖ := by
  classical
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  let fx : Fin Z.R₁.r → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := fun j =>
    if h : ∃ f, Z.Qb f = Z.R₁.x j then h.choose else 0
  refine ⟨Finset.univ.image fx, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨-, -, ⟨hr, hx⟩, -, -, -, -, -⟩ := hG
  intro π hπ j f hf
  have hfx : fx j = f := by
    have h : ∃ f, Z.Qb f = Z.R₁.x j := ⟨f, hf⟩
    apply inj
    simp only [fx, dif_pos h]
    rw [h.choose_spec, hf]
  have hn' : ‖ϑ f‖ = ‖Z.R₁.x j‖ := by
    rw [← hf, ← hfx]; exact hn _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨f', hf'Q, hf'ϑ⟩ := hx (Fin.cast hr.symm j)
  have ej : Fin.cast hr (Fin.cast hr.symm j) = j := by ext; simp
  rw [ej] at hf'Q
  have ef : f' = f := inj (hf'Q.trans hf.symm)
  rw [ef] at hf'ϑ
  have hxC : ϑ f ∈ C'.R := hf'ϑ ▸ (C'.x_mem (Fin.cast hr.symm j)).1
  refine ⟨hn', hxC, fun z hz => ?_⟩
  have h2 := hπ.2 (Fin.cast hr.symm j) z (hz.trans hf'ϑ)
  rw [← hf'ϑ, hz] at h2
  change ‖π z - ϑ f‖₊ < ‖ϑ f‖₊ at h2
  exact_mod_cast h2

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
