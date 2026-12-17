import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SecondChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem exists_liesOver_inSameUnitBall_of_sameUnitBall (Z : LaterGaussExtension Y) (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1) (Q : ChartPoint Z)
    (h : SameUnitBall Z (theta Z true (baseParam Y) (identityPoint Z)) Q) :
    ∃ ρ : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, InSameUnitBall Z.R₁.x (productChartRing Z.R₁ a).val ρ ∧ LiesOver Z ρ Q := by
  rcases h with h | ⟨π0, π', -, ho, ho', hsb⟩
  · exact ⟨_, inSameUnitBall_val Z, h ▸ liesOver_theta_identityPoint Z hB hGa⟩
  · have := eq_val_of_liesOver Z π0 _ ho (liesOver_theta_identityPoint Z hB hGa)
    subst this
    exact ⟨π', hsb, ho'⟩

theorem apply_chartSubring_eq_of_liesOver (Z : LaterGaussExtension Y) (ρ : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (Q : ChartPoint Z) (h : LiesOver Z ρ Q) (b : chartSubring X.C₁)
    (f₁ : productChartRing Z.R₁ a) (hf : (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K))) :
    Q.1 ⟨((b : K) : Ω), firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ = ρ f₁ := by
  obtain ⟨f, hf1, hf2⟩ := exists_extensionEmbedding_eq_embedding Z (b : K)
  exact h.1.1 f _ f₁ (by rw [hf1]; exact coe_chartSubring_mem_ring b) hf1 (by rw [hf, hf2])

theorem apply_variables_eq_of_liesOver (Z : LaterGaussExtension Y) (ρ : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (Q : ChartPoint Z) (h : LiesOver Z ρ Q) (i : Fin (Z.m + 1)) :
    ρ ⟨allVars Z i, chart_ring_le_productChartRing Z (variables_mem_chart Z i)⟩ = Q.2 i :=
  h.2 i _ rfl

theorem exists_chartPoint_of_isInUnitBall (Z : LaterGaussExtension Y) (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hChartPointsExtend : ChartPointsExtendToHenselization k Ω) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i)) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) R₀.R)
    (π : R₀.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) R₀.R R₀.x π) :
    ∃ (hRS : R₀.R ≤ S) (πS : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P : ChartPoint Z) (Ph : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω),
      IsInUnitBall (normValuation Ω) S R₀.x πS ∧ (∀ f : R₀.R, πS ⟨f, hRS f.2⟩ = π f) ∧
      (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z) ∧
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P.1 f = a i) ∧ (∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = πS z) ∧
      IsCentredPoint (productChartRing X.C₂ a) X.C₂.x Ph ∧ P.1 = Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) ∧
      (∀ (b : chartSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph b = π f) ∧
      ∀ π₂ : chartSubring X.C₂ →+* Ω, (∀ (b : chartSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) →
        π₂ = restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph := by
  obtain ⟨hRS, πS, hπS, hc⟩ := exists_extension_localHenselization_isInUnitBall hB hChartPointsExtend R₀ S hS π hπ
  have hv : ∀ f : R₀.R, πS ⟨f, hRS f.2⟩ = π f := fun f => by
    have := AlgHom.congr_fun hc f; rwa [AlgHom.comp_apply] at this
  obtain ⟨P, hP1, hPa, hP2⟩ := exists_chartPoint_extending_localHenselization Z hGa R₀ hC₂ S hS πS hπS
  obtain ⟨Ph, hPh, hPPh, hPhv⟩ := exists_isCentredPoint_secondChart_extending Z hGa R₀ hC₂ hMono S hS πS hπS P hP1 hPa
  have hPc : ∀ (b : chartSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph b = π f := by
    intro b f hf
    rw [hPhv b ⟨f, hRS f.2⟩ hf, hv f]
  refine ⟨hRS, πS, P, Ph, hπS, hv, hP1, hPa, hP2, hPh, hPPh, hPc, fun π₂ h₂ => ?_⟩
  ext b
  rw [h₂ b ⟨_, hC₂ (coe_chartSubring_mem_ring b)⟩ rfl, hPc b ⟨_, hC₂ (coe_chartSubring_mem_ring b)⟩ rfl]

theorem exists_lift_isInUnitBall_of_thetaDynamics (hChartPointsExtend : ChartPointsExtendToHenselization k Ω) (hGI : ∀ Z : LaterGaussExtension Y, IsGenericParameter Z (identityPoint Z) (baseParam Y)) (Z : LaterGaussExtension Y) (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (hLev : D.Lev = level Z)
    (hΘ : D.Θ = theta Z true) (hCl : D.Close = AreClose Z) (hE0 : D.E0 = IsConjugateOfIdentity Z)
    (hGen : D.Gen = IsGenericParameter Z) (hb1 : D.b1 = SameUnitBall Z) (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (hBall : DomainEqUnitBall Z D R₀) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i)) (hvR : ∀ i, allVars Z i ∈ R₀.R) (π : R₀.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπ : IsInUnitBall (normValuation Ω) R₀.R R₀.x π) : ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      (∃ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ ∀ π₂ : chartSubring X.C₂ →+* Ω,
        (∀ (b : chartSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) → ∀ (b : chartSubring X.C₁) (f₁ : Z.R₁.R),
        (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) → π₁ f₁ = X.T₂ true (evalPoint π₂ fun i => π₂ X.ν₂ * s i) b) ∧
      ∀ l c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsTranslateAlongLetterLine X l c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsTranslateAlongLetterLine X l c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b))
            (π₁ : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) π₁') := by
  obtain ⟨S, hS, -, -⟩ := (ChartHenselizationProperties.chartHenselizationIsLocalIdempotent (isGround_of_isLargeExtension hB) (adjoinParams (adjoinParams K ![Y.u]) Z.b) R₀).1
  obtain ⟨hRS, πS, P, Ph, hπS, hv, hP1, hPa, hP2, hPh, hPPh, hPc, hπ₂⟩ :=
    exists_chartPoint_of_isInUnitBall Z hB hChartPointsExtend hGa R₀ hC₂ hMono S hS π hπ
  have hBallP : ∀ Q : ChartPoint Z, (∃ πQ : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S R₀.x πQ ∧
      (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = πQ z) ∧
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → Q.1 f = a i) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → Q.2 i = πQ z) →
      Q ∈ D.domain (identityPoint Z) (baseParam Y) := by
    rintro Q ⟨πQ, h1, h2, h3, h4⟩
    exact (hBall S hS Q).2 ⟨πQ, h1, h2, fun i f hf => by rw [h3 i f hf, sub_self, norm_zero]; exact one_pos, h4⟩
  have hPMemDomain : P ∈ D.domain (identityPoint Z) (baseParam Y) := hBallP P ⟨πS, hπS, hP1, hPa, hP2⟩
  have hE : D.E0 (identityPoint Z) := hE0 ▸ isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (identityPoint Z) (baseParam Y) := hGen ▸ hGI Z
  have hsm : ∀ i, ‖baseParam Y i‖₊ ≤ X.ρ := nnnorm_baseParam_le_radius
  obtain ⟨hP5, hbP⟩ := ThetaDomain.mem_level_and_sameBall_of_mem_domain D hE hG hPMemDomain
  rw [hb1, hΘ] at hbP
  rw [hLev] at hP5
  have hP5' : P.1 ∈ X.Lev 5 := hP5.1
  have hP1L : P.1 ∈ X.Lev 1 := X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hP5')))
  have hP2L : P.1 ∈ X.Lev 2 := X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hP5'))
  have hP3L : P.1 ∈ X.Lev 3 := X.lev_anti _ (X.lev_anti _ hP5')
  obtain ⟨ρ, hρ, hρo⟩ := exists_liesOver_inSameUnitBall_of_sameUnitBall Z hB hGa _ hbP
  obtain ⟨ph, hph, hpha, hphv⟩ := exists_isCentredPoint_secondChart_below Z hGa ρ hρ
  have hθa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → (theta Z true (baseParam Y) P).1 f = a i := fun i f hf => by
    show X.mΘ true (baseParam Y) P.1 f = a i
    rw [((X.map_apply_eq_of_eq_param P.1 hP1L i f hf).1 true (baseParam Y) hsm), hPa i f hf]
  have hΘP : (theta Z true (baseParam Y) P).1 = ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) := by
    apply productChartRing_algHom_ext
    · intro b
      rw [apply_chartSubring_eq_of_liesOver Z ρ _ hρo b ⟨_, chart_ring_le_productChartRing Z (embedding_chartSubring_mem_chart Z (liftChartOneToTwo b))⟩ rfl, comp_inclusion_apply_eq_restrictToChartRing_lift]
      exact (hphv (liftChartOneToTwo b) _ rfl).symm
    · intro i f hf
      rw [hθa i f hf, AlgHom.comp_apply,
        hpha i (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f) ((Subalgebra.coe_inclusion _ f).trans hf)]
  have hθL : (theta Z true (baseParam Y) P).1 ∈ X.Lev 1 := (X.m_lev 1 (by norm_num) P.1 hP2L).1 true (baseParam Y) hsm
  have hphc : ∀ π₂ : chartSubring X.C₂ →+* Ω, (∀ (b : chartSubring X.C₂) (f : Z.R₁.R), (f : Ω) = Y.Q (inclusion le_sup_left (b : K)) →
      π₂ b = (ρ.comp (Subalgebra.inclusion (chart_ring_le_productChartRing Z))) f) → π₂ = restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) ph := by
    intro π₂ h₂
    ext b
    rw [h₂ b ⟨_, embedding_chartSubring_mem_chart Z b⟩ rfl]
    exact (hphv b _ rfl).symm
  refine ⟨ρ.comp (Subalgebra.inclusion (chart_ring_le_productChartRing Z)), isInUnitBall_comp_inclusion_of_inSameUnitBall Z ρ hρ, ?_, ⟨baseParam Y, hsm, ?_⟩, ?_⟩
  · intro f f₁ hf hff
    obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
    have e1 : ρ (Subalgebra.inclusion (chart_ring_le_productChartRing Z) f₁) = ρ ⟨allVars Z i, chart_ring_le_productChartRing Z (variables_mem_chart Z i)⟩ :=
      congrArg ρ (Subtype.ext ((Subalgebra.coe_inclusion _ f₁).trans (hff.symm.trans hi.symm)))
    rw [AlgHom.comp_apply, e1, apply_variables_eq_of_liesOver Z ρ _ hρo i]
    show P.2 i = π f
    rw [hP2 i ⟨f, hRS f.2⟩ hi.symm, hv f]
  · intro π₂ h₂ b f₁ hf₁
    rw [hπ₂ π₂ h₂, AlgHom.comp_apply, ← apply_chartSubring_eq_of_liesOver Z ρ _ hρo b _ ((Subalgebra.coe_inclusion _ f₁).trans hf₁)]
    show X.mΘ true (baseParam Y) P.1 _ = _
    rw [hPPh]
    exact letterMove_apply_eq_secondExtension Ph hPh (baseParam Y) hsm b
  · intro l c hc
    set A : ChartPoint Z → ChartPoint Z := fun Q => (X.mA l c Q.1, Q.2) with hA
    have hA4 : A P ∈ D.Lev 4 := by
      rw [hLev]; exact ⟨(X.m_lev 4 (by norm_num) P.1 hP5').2.2 l c hc, hP5.2⟩
    have hCA : D.Close (D.Θ (baseParam Y) (A P)) (A (D.Θ (baseParam Y) P)) := by
      rw [hCl, hΘ]; exact ⟨X.close_A P.1 hP3L l (baseParam Y) c hsm hc, rfl⟩
    have hdesc := descentForConstant _ _ D A (identityPoint Z) (baseParam Y) P hE hG hPMemDomain hA4 hCA
    rw [hb1, hΘ] at hdesc
    have hAθ : ∀ b : chartSubring X.C₁, (A (theta Z true (baseParam Y) P)).1 ⟨((b : K) : Ω), firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ =
        X.TA l (evalPoint (restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) ph) fun _ => restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) ph X.νA * c) b := by
      intro b
      show X.mA l c (theta Z true (baseParam Y) P).1 _ = _
      rw [hΘP]; exact oneParamLetterMap_apply_eq_oneParamLetterExtension ph hph l c hc b
    have hAa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → (A (theta Z true (baseParam Y) P)).1 f = a i := by
      intro i f hf
      show X.mA l c (theta Z true (baseParam Y) P).1 f = a i
      rw [(X.map_apply_eq_of_eq_param _ hθL i f hf).2.2 l c hc, hθa i f hf]
    constructor
    · rintro ⟨π', hπ', hmv1, hmv2⟩
      obtain ⟨hRS', πS', P', Ph', hπS', hv', hP1', hPa', hP2', hPh', hPPh', hPc', hπ₂'⟩ :=
        exists_chartPoint_of_isInUnitBall Z hB hChartPointsExtend hGa R₀ hC₂ hMono S hS π' hπ'
      have hP'D := hBallP P' ⟨πS', hπS', hP1', hPa', hP2'⟩
      have hAP : P' = A P := by
        refine Prod.ext ?_ ?_
        · apply productChartRing_algHom_ext
          · intro b
            rw [hP1' _ ⟨_, hRS (hC₂ (firstChart_ring_subset_secondChart_ring X (coe_chartSubring_mem_ring b)))⟩ rfl, hv' ⟨_, hC₂ (firstChart_ring_subset_secondChart_ring X (coe_chartSubring_mem_ring b))⟩,
              hmv2 (restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph) hPc b ⟨_, hC₂ (firstChart_ring_subset_secondChart_ring X (coe_chartSubring_mem_ring b))⟩ rfl]
            show _ = X.mA l c P.1 _
            rw [hPPh]; exact (oneParamLetterMap_apply_eq_oneParamLetterExtension Ph hPh l c hc b).symm
          · intro i f hf
            rw [hPa' i f hf]
            show a i = X.mA l c P.1 f
            rw [(X.map_apply_eq_of_eq_param P.1 hP1L i f hf).2.2 l c hc, hPa i f hf]
        · funext i
          rw [hP2' i ⟨allVars Z i, hRS (hvR i)⟩ rfl, hv' ⟨allVars Z i, hvR i⟩,
            hmv1 ⟨allVars Z i, hvR i⟩ (variables_mem_insert_range Z i), ← hv ⟨allVars Z i, hvR i⟩, ← hP2 i _ rfl]
      obtain ⟨ρ', hρ', hρo'⟩ := exists_liesOver_inSameUnitBall_of_sameUnitBall Z hB hGa _ (hdesc.1 (hAP ▸ hP'D))
      refine ⟨ρ'.comp (Subalgebra.inclusion (chart_ring_le_productChartRing Z)), isInUnitBall_comp_inclusion_of_inSameUnitBall Z ρ' hρ', ?_, ?_⟩
      · intro f hf
        obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
        have e1 : ∀ ρ'' : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, ρ'' (Subalgebra.inclusion (chart_ring_le_productChartRing Z) f) =
            ρ'' ⟨allVars Z i, chart_ring_le_productChartRing Z (variables_mem_chart Z i)⟩ := fun ρ'' => congrArg ρ'' (Subtype.ext ((Subalgebra.coe_inclusion _ f).trans hi.symm))
        rw [AlgHom.comp_apply, AlgHom.comp_apply, e1, e1, apply_variables_eq_of_liesOver Z ρ' _ hρo' i, apply_variables_eq_of_liesOver Z ρ _ hρo i]
      · intro π₂ h₂ b f hf
        rw [hphc π₂ h₂, AlgHom.comp_apply, ← apply_chartSubring_eq_of_liesOver Z ρ' _ hρo' b _ ((Subalgebra.coe_inclusion _ f).trans hf)]
        exact hAθ b
    · rintro ⟨π₁', hπ₁', hm1, hm2⟩
      obtain ⟨ρ', hρ', hρc, hρa⟩ := exists_inSameUnitBall_extension_to_chart Z hGb π₁' hπ₁'
      obtain ⟨ph', hph', hpha', hphv'⟩ := exists_isCentredPoint_secondChart_below Z hGa ρ' hρ'
      have hρv : ∀ f : Z.R₁.R, ρ' (Subalgebra.inclusion (chart_ring_le_productChartRing Z) f) = π₁' f := fun f => by
        have := AlgHom.congr_fun hρc f; rwa [AlgHom.comp_apply] at this
      let P'' : ChartPoint Z := (ph'.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)), P.2)
      have ho'' : LiesOver Z ρ' P'' := by
        refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => ?_⟩
        · obtain ⟨b, hb⟩ := exists_chartSubring_coe_eq hf
          have e0 : f₀ = ⟨((b : K) : Ω), firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ := Subtype.ext (hf₀.symm.trans hb.symm)
          rw [e0]
          show (ph'.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) _ = _
          rw [comp_inclusion_apply_eq_restrictToChartRing_lift]
          exact hphv' (liftChartOneToTwo b) f₁ (hf₁.trans (Z.Qb_Q _ f (by rw [← hb]; rfl)))
        · show (ph'.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) f₀ = ρ' f₁
          rw [AlgHom.comp_apply, hpha' i (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f₀) ((Subalgebra.coe_inclusion _ f₀).trans h₀),
            hρa i f₁ h₁]
        · have e1 : f = ⟨allVars Z i, chart_ring_le_productChartRing Z (variables_mem_chart Z i)⟩ := Subtype.ext hf
          rw [e1]
          have := hρv ⟨allVars Z i, variables_mem_chart Z i⟩
          rw [Subalgebra.inclusion_mk] at this
          rw [this, hm1 ⟨allVars Z i, variables_mem_chart Z i⟩ (variables_mem_insert_range Z i)]
          show ρ (Subalgebra.inclusion (chart_ring_le_productChartRing Z) ⟨allVars Z i, variables_mem_chart Z i⟩) = P.2 i
          rw [Subalgebra.inclusion_mk, apply_variables_eq_of_liesOver Z ρ _ hρo i]
          rfl
      have hb1'' : SameUnitBall Z (theta Z true (baseParam Y) (identityPoint Z)) P'' := Or.inr ⟨_, ρ', isCentredPoint_val Z hB hGb, liesOver_theta_identityPoint Z hB hGa, ho'', hρ'⟩
      have hP''eq : P'' = A (theta Z true (baseParam Y) P) := by
        refine Prod.ext ?_ rfl
        apply productChartRing_algHom_ext
        · intro b
          show (ph'.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) _ = _
          rw [comp_inclusion_apply_eq_restrictToChartRing_lift, hAθ b, hphv' (liftChartOneToTwo b) ⟨_, chart_ring_le_productChartRing Z (embedding_chartSubring_mem_chart Z (liftChartOneToTwo b))⟩ rfl]
          have := hρv ⟨_, embedding_chartSubring_mem_chart Z (liftChartOneToTwo b)⟩
          rw [Subalgebra.inclusion_mk] at this
          rw [this]
          exact (hm2 _ (fun b' f' hf' => hphv b' (Subalgebra.inclusion (chart_ring_le_productChartRing Z) f') hf') b ⟨_, embedding_chartSubring_mem_chart Z (liftChartOneToTwo b)⟩ rfl)
        · intro i f hf
          rw [hAa i f hf]
          show (ph'.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) f = a i
          rw [AlgHom.comp_apply, hpha' i (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f) ((Subalgebra.coe_inclusion _ f).trans hf)]
      have hAPD := hdesc.2 (hP''eq ▸ hb1'')
      obtain ⟨πQ, hπQ, hq1, -, hq4⟩ := (hBall S hS (A P)).1 hAPD
      refine ⟨πQ.comp (Subalgebra.inclusion hRS), isInUnitBall_restrict R₀ S hRS πQ hπQ, ?_, ?_⟩
      · intro f hf
        obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
        rw [AlgHom.comp_apply, ← hq4 i _ ((Subalgebra.coe_inclusion _ f).trans hi.symm)]
        show P.2 i = π f
        rw [hP2 i ⟨f, hRS f.2⟩ hi.symm, hv f]
      · intro π₂ h₂ b f hf
        rw [hπ₂ π₂ h₂, AlgHom.comp_apply, ← hq1 ⟨_, firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ _ (hf.symm.trans (Subalgebra.coe_inclusion _ f).symm)]
        show X.mA l c P.1 _ = _
        rw [hPPh]; exact oneParamLetterMap_apply_eq_oneParamLetterExtension Ph hPh l c hc b

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
