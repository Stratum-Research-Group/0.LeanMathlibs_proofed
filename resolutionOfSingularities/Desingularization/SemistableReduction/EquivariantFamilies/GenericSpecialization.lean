import Desingularization.SemistableReduction.EquivariantFamilies.ExtendedEmbeddingOrZero
import Desingularization.SemistableReduction.StableCharts.VariablesCloseOnSpecializedBall
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

private theorem parameter_mem_adjoinTuple_self : Y.u ∈ adjoinTuple K ![Y.u] :=
  (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

private theorem parameter_mem_adjoinTuple_gaussVariables (Z : LaterGaussExtension Y) : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple _ Z.b) parameter_mem_adjoinTuple_self

private theorem extendedEmbedding_parameter (Z : LaterGaussExtension Y) : Z.Qb ⟨Y.u, parameter_mem_adjoinTuple_gaussVariables Z⟩ = Y.u :=
  (Z.Qb_Q ⟨Y.u, parameter_mem_adjoinTuple_self⟩ _ rfl).trans (Y.Q_u _ rfl)

theorem isTrueForGenericSpecialization_norm_sub_parameter_lt (Z : LaterGaussExtension Y) (j : Fin Z.m) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hc : StandingHypotheses Z D H₀) : IsTrueForGenericSpecialization Z j H₀ fun _ _ C' S => ∀ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π →
      ∀ z : S, (z : Ω) = Y.u → ‖π z - Y.u‖ < ‖Y.u‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hIF, -, -, -, hH₀⟩ := hc
  have huR : Y.u ∈ Z.R₁.R := mem_localRing_of_isMultipleOfFullMonomial Z.R₁ _ (hIF 0)
  obtain ⟨e, he, we, cc, hcu⟩ := Z.mono.1
  obtain ⟨gu, Bu, hgu, nBu, tu⟩ := exists_preimage_mem_localizationAtCenter_of_mem_chart Z H₀ hH₀ _ huR
  obtain ⟨ge, Be, hge, nBe, te⟩ := exists_preimage_mem_localizationAtCenter_of_mem_chart Z H₀ hH₀ _ he
  classical
  refine ⟨{Bu, Be, ge}, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨hTh, hCR, ⟨hr, hx⟩, -, -, -, -, hS⟩ := hG
  have nB : ∀ h ∈ ({Bu, Be, ge} : Finset _), ‖ϑ h‖ = ‖Z.Qb h‖ := hn
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  have gu_eq : gu = ⟨Y.u, parameter_mem_adjoinTuple_gaussVariables Z⟩ := inj (by rw [hgu, extendedEmbedding_parameter])
  have ϑu : ϑ ⟨Y.u, parameter_mem_adjoinTuple_gaussVariables Z⟩ = Y.u := hTh.2 0 _ rfl
  have hCRs : ∀ f, f ∈ localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) → f ∈ C'.R := by
    intro f hf; rw [← SetLike.mem_coe, hCR]; exact hf
  have uC : Y.u ∈ C'.R := by
    have := tu ϑ (by rw [nB Bu (by simp), nBu]); rw [gu_eq, ϑu] at this; exact hCRs _ this
  have eC : ϑ ge ∈ C'.R := hCRs _ (te ϑ (by rw [nB Be (by simp), nBe]))
  have eN : ‖ϑ ge‖ = 1 := by
    rw [nB ge (by simp), hge]; change ‖e‖₊ = 1 at we; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) we; simpa using this
  choose fx hfx using hx
  have hprod : ∀ φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω, φ (ge * ∏ i, fx i ^ cc (Fin.cast hr i)) =
      φ ge * ∏ i, φ (fx i) ^ cc (Fin.cast hr i) := by
    intro φ; rw [map_mul, map_prod]; simp only [map_zpow₀]
  have hrel : ⟨Y.u, parameter_mem_adjoinTuple_gaussVariables Z⟩ = ge * ∏ i, fx i ^ cc (Fin.cast hr i) := by
    apply inj
    rw [extendedEmbedding_parameter, hprod, hge]
    refine hcu.trans ?_
    congr 1
    rw [← (finCongr hr).prod_comp fun j => Z.R₁.x j ^ cc j]
    exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).1]; rfl
  have umono : C'.IsMonomial Y.u := by
    refine ⟨ϑ ge, eC, by change ‖ϑ ge‖₊ = 1; exact NNReal.eq (by simpa using eN), fun i => cc (Fin.cast hr i), ?_⟩
    calc Y.u = ϑ ⟨Y.u, parameter_mem_adjoinTuple_gaussVariables Z⟩ := ϑu.symm
      _ = ϑ (ge * ∏ i, fx i ^ cc (Fin.cast hr i)) := by rw [hrel]
      _ = ϑ ge * ∏ i, C'.x i ^ cc (Fin.cast hr i) := by
        rw [hprod]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).2]
  intro π hπ z hz
  have hRS : C'.R ≤ S := fun f hf => by rw [← SetLike.mem_coe, hS]; exact StableToricRefinement.mem_localHenselization_of_mem _ _ f hf
  have := norm_sub_lt_norm_of_isMonomial C' S hRS S.val π (fun f _ h1 => by
      have := hπ.1 f; simp only [Subalgebra.coe_val]; rw [h1]
      change ‖π f - f‖₊ < 1 at this; exact_mod_cast this)
    (fun i f hf => by
      have := hπ.2 i f hf; simp only [Subalgebra.coe_val]; rw [← hf] at this
      change ‖π f - f‖₊ < ‖(f : Ω)‖₊ at this; exact_mod_cast this) ⟨Y.u, hRS uC⟩ umono
  have ez : z = ⟨Y.u, hRS uC⟩ := Subtype.ext hz
  rw [ez]
  simpa using this

theorem isTrueForGenericSpecialization_monomialCoordinates (Z : LaterGaussExtension Y) (j₀ : Fin Z.m) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hc : StandingHypotheses Z D H₀) : IsTrueForGenericSpecialization Z j₀ H₀ fun _ ϑ C' S => ∀ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π →
      ∀ j (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), Z.Qb f = Z.R₁.x j → ‖ϑ f‖ = ‖Z.R₁.x j‖ ∧ ϑ f ∈ C'.R ∧
        ∀ z : S, (z : Ω) = ϑ f → ‖π z - ϑ f‖ < ‖ϑ f‖ := by
  classical
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  let fx : Fin Z.R₁.r → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun j =>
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
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
