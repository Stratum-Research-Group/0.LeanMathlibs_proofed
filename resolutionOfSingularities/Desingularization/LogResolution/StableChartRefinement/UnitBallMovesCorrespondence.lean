import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.SecondChartToField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_isInUnitBallOf_liesOver_of_sameChartBall (Z : GaussExtension Y) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (Q : Point Z)
    (h : SameChartBall Z (thetaMap Z true (scaledParameters Y) (identityPoint Z)) Q) :
    ∃ ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, IsInUnitBallOf Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val ρ ∧ LiesOver Z ρ Q := by
  rcases h with h | ⟨π0, π', -, ho, ho', hsb⟩
  · exact ⟨_, isInUnitBallOf_val_self Z, h ▸ liesOver_val_thetaMap_identityPoint Z hB hGa⟩
  · have := eq_val_of_liesOver Z π0 _ ho (liesOver_val_thetaMap_identityPoint Z hB hGa)
    subst this
    exact ⟨π', hsb, ho'⟩

theorem apply_firstChart_of_liesOver (Z : GaussExtension Y) (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Q : Point Z) (h : LiesOver Z ρ Q) (b : centerSubring X.C₁)
    (f₁ : centerSubalgebraSupAdjoin Z.R₁ a) (hf : (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K))) :
    Q.1 ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = ρ f₁ := by
  obtain ⟨f, hf1, hf2⟩ := exists_extendedPoint_eq_embedding Z (b : K)
  exact h.1.1 f _ f₁ (by rw [hf1]; exact coe_mem_centerRing b) hf1 (by rw [hf, hf2])

theorem apply_variables_of_liesOver (Z : GaussExtension Y) (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Q : Point Z) (h : LiesOver Z ρ Q) (i : Fin (Z.m + 1)) :
    ρ ⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩ = Q.2 i :=
  h.2 i _ rfl

theorem exists_point_of_isInUnitBall (Z : GaussExtension Y) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hPointsExtend : PointsExtendToHenselization k Ω) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hG : R₀.IsCenterOfFiniteType κg) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i)) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) R₀.R)
    (π : R₀.R →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) R₀.R R₀.x π) :
    ∃ (hRS : R₀.R ≤ S) (πS : S →ₐ[k] Ω) (P : Point Z) (Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω),
      IsInUnitBall (normValuation Ω) S R₀.x πS ∧ (∀ f : R₀.R, πS ⟨f, hRS f.2⟩ = π f) ∧
      (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P.1 f = a i) ∧ (∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = πS z) ∧
      IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x Ph ∧ P.1 = Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) ∧
      (∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph b = π f) ∧
      ∀ π₂ : centerSubring X.C₂ →+* Ω, (∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) →
        π₂ = restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph := by
  obtain ⟨hRS, πS, hπS, hc⟩ := exists_extend_isInUnitBall_localHenselization hB hPointsExtend R₀ hG Z.full_adjoinTuple_gaussVars S hS π hπ
  have hv : ∀ f : R₀.R, πS ⟨f, hRS f.2⟩ = π f := fun f => by
    have := AlgHom.congr_fun hc f; rwa [AlgHom.comp_apply] at this
  obtain ⟨P, hP1, hPa, hP2⟩ := exists_point_of_isInUnitBall_localHenselization Z hGa R₀ hG hC₂ S hS πS hπS
  obtain ⟨Ph, hPh, hPPh, hPhv⟩ := exists_isCenteredPoint_secondChart_of_point Z hGa R₀ hG hC₂ hMono S hS πS hπS P hP1 hPa
  have hPc : ∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph b = π f := by
    intro b f hf
    rw [hPhv b ⟨f, hRS f.2⟩ hf, hv f]
  refine ⟨hRS, πS, P, Ph, hπS, hv, hP1, hPa, hP2, hPh, hPPh, hPc, fun π₂ h₂ => ?_⟩
  ext b
  rw [h₂ b ⟨_, hC₂ (coe_mem_centerRing b)⟩ rfl, hPc b ⟨_, hC₂ (coe_mem_centerRing b)⟩ rfl]

theorem unitBallMovesCorrespond_of_isUnitBallOfDynamics (hPointsExtend : PointsExtendToHenselization k Ω) (hGI : ∀ Z : GaussExtension Y, IsGenericParam Z (identityPoint Z) (scaledParameters Y)) (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (hLev : D.Lev = levelSet Z)
    (hΘ : D.Θ = thetaMap Z true) (hCl : D.Close = IsClose Z) (hE0 : D.E0 = IsConjugateOfIdentity Z)
    (hGen : D.Gen = IsGenericParam Z) (hb1 : D.b1 = SameChartBall Z) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hBall : IsUnitBallOfDynamics Z D R₀) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i)) (hvR : ∀ i, allGaussVars Z i ∈ R₀.R) (π : R₀.R →ₐ[k] Ω)
    (hπ : IsInUnitBall (normValuation Ω) R₀.R R₀.x π) : ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      (∃ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ ∀ π₂ : centerSubring X.C₂ →+* Ω,
        (∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) → ∀ (b : centerSubring X.C₁) (f₁ : Z.R₁.R),
        (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) → π₁ f₁ = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * s i) b) ∧
      ∀ l c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X l c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneVariableTranslate X l c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b))
            (π₁ : Z.R₁.R →ₐ[k] Ω) π₁') := by
  obtain ⟨S, hS, -, -⟩ := (HahnFieldRefinements.chartHenselizationClosed (normValuation_algebraMap_eq_one_of_isLargeHahnField hB) κg (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) R₀ hBall.1).1
  obtain ⟨hRS, πS, P, Ph, hπS, hv, hP1, hPa, hP2, hPh, hPPh, hPc, hπ₂⟩ :=
    exists_point_of_isInUnitBall Z hB hPointsExtend hGa R₀ hBall.1 hC₂ hMono S hS π hπ
  have hBallP : ∀ Q : Point Z, (∃ πQ : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S R₀.x πQ ∧
      (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = πQ z) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → Q.1 f = a i) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → Q.2 i = πQ z) →
      Q ∈ D.disc (identityPoint Z) (scaledParameters Y) := by
    rintro Q ⟨πQ, h1, h2, h3, h4⟩
    exact (hBall.2 S hS Q).2 ⟨πQ, h1, h2, fun i f hf => by rw [h3 i f hf, sub_self, norm_zero]; exact one_pos, h4⟩
  have hPMemDisc : P ∈ D.disc (identityPoint Z) (scaledParameters Y) := hBallP P ⟨πS, hπS, hP1, hPa, hP2⟩
  have hE : D.E0 (identityPoint Z) := hE0 ▸ isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (identityPoint Z) (scaledParameters Y) := hGen ▸ hGI Z
  have hsm : ∀ i, ‖scaledParameters Y i‖₊ ≤ X.ρ := nnnorm_scaledParameters_le_radius
  obtain ⟨hP5, hbP⟩ := Desingularization.HenselianFunctions.DiscDynamics.mem_level_and_sameBall_of_mem_disc D hE hG hPMemDisc
  rw [hb1, hΘ] at hbP
  rw [hLev] at hP5
  have hP5' : P.1 ∈ X.Lev 5 := hP5.1
  have hP1L : P.1 ∈ X.Lev 1 := X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hP5')))
  have hP2L : P.1 ∈ X.Lev 2 := X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hP5'))
  have hP3L : P.1 ∈ X.Lev 3 := X.lev_anti _ (X.lev_anti _ hP5')
  obtain ⟨ρ, hρ, hρo⟩ := exists_isInUnitBallOf_liesOver_of_sameChartBall Z hB hGa _ hbP
  obtain ⟨ph, hph, hpha, hphv⟩ := exists_isCentredPoint_under_of_isInUnitBallOf Z hGa ρ hρ
  have hθa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → (thetaMap Z true (scaledParameters Y) P).1 f = a i := fun i f hf => by
    show X.mΘ true (scaledParameters Y) P.1 f = a i
    rw [((X.moves_apply_eq_of_mem_pointLevel_one P.1 hP1L i f hf).1 true (scaledParameters Y) hsm), hPa i f hf]
  have hΘP : (thetaMap Z true (scaledParameters Y) P).1 = ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) := by
    apply algHom_ext_centerSubalgebraAdjoin
    · intro b
      rw [apply_firstChart_of_liesOver Z ρ _ hρo b ⟨_, centerRing_le_centerSubalgebraAdjoin Z (embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b))⟩ rfl, comp_inclusion_apply_eq_restrictToCenterSubring]
      exact (hphv (inclusionFirstToSecond b) _ rfl).symm
    · intro i f hf
      rw [hθa i f hf, AlgHom.comp_apply,
        hpha i (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f) ((Subalgebra.coe_inclusion _ f).trans hf)]
  have hθL : (thetaMap Z true (scaledParameters Y) P).1 ∈ X.Lev 1 := (X.m_lev 1 (by norm_num) P.1 hP2L).1 true (scaledParameters Y) hsm
  have hphc : ∀ π₂ : centerSubring X.C₂ →+* Ω, (∀ (b : centerSubring X.C₂) (f : Z.R₁.R), (f : Ω) = Y.Q (inclusion le_sup_left (b : K)) →
      π₂ b = (ρ.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z))) f) → π₂ = restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) ph := by
    intro π₂ h₂
    ext b
    rw [h₂ b ⟨_, embedding_secondChart_mem_centerRing Z b⟩ rfl]
    exact (hphv b _ rfl).symm
  refine ⟨ρ.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z)), isInUnitBall_of_isInUnitBallOf Z ρ hρ, ?_, ⟨scaledParameters Y, hsm, ?_⟩, ?_⟩
  · intro f f₁ hf hff
    obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
    have e1 : ρ (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f₁) = ρ ⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩ :=
      congrArg ρ (Subtype.ext ((Subalgebra.coe_inclusion _ f₁).trans (hff.symm.trans hi.symm)))
    rw [AlgHom.comp_apply, e1, apply_variables_of_liesOver Z ρ _ hρo i]
    show P.2 i = π f
    rw [hP2 i ⟨f, hRS f.2⟩ hi.symm, hv f]
  · intro π₂ h₂ b f₁ hf₁
    rw [hπ₂ π₂ h₂, AlgHom.comp_apply, ← apply_firstChart_of_liesOver Z ρ _ hρo b _ ((Subalgebra.coe_inclusion _ f₁).trans hf₁)]
    show X.mΘ true (scaledParameters Y) P.1 _ = _
    rw [hPPh]
    exact letterMove_apply_eq_secondPointMap Ph hPh (scaledParameters Y) hsm b
  · intro l c hc
    set A : Point Z → Point Z := fun Q => (X.mA l c Q.1, Q.2) with hA
    have hA4 : A P ∈ D.Lev 4 := by
      rw [hLev]; exact ⟨(X.m_lev 4 (by norm_num) P.1 hP5').2.2 l c hc, hP5.2⟩
    have hCA : D.Close (D.Θ (scaledParameters Y) (A P)) (A (D.Θ (scaledParameters Y) P)) := by
      rw [hCl, hΘ]; exact ⟨X.close_A P.1 hP3L l (scaledParameters Y) c hsm hc, rfl⟩
    have hdesc := Desingularization.HenselianFunctions.disc_descent _ _ D A (identityPoint Z) (scaledParameters Y) P hE hG hPMemDisc hA4 hCA
    rw [hb1, hΘ] at hdesc
    have hAθ : ∀ b : centerSubring X.C₁, (A (thetaMap Z true (scaledParameters Y) P)).1 ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ =
        X.TA l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) ph) fun _ => restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) ph X.νA * c) b := by
      intro b
      show X.mA l c (thetaMap Z true (scaledParameters Y) P).1 _ = _
      rw [hΘP]; exact axisMove_apply_eq_axisPointMap ph hph l c hc b
    have hAa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → (A (thetaMap Z true (scaledParameters Y) P)).1 f = a i := by
      intro i f hf
      show X.mA l c (thetaMap Z true (scaledParameters Y) P).1 f = a i
      rw [(X.moves_apply_eq_of_mem_pointLevel_one _ hθL i f hf).2.2 l c hc, hθa i f hf]
    constructor
    · rintro ⟨π', hπ', hmv1, hmv2⟩
      obtain ⟨hRS', πS', P', Ph', hπS', hv', hP1', hPa', hP2', hPh', hPPh', hPc', hπ₂'⟩ :=
        exists_point_of_isInUnitBall Z hB hPointsExtend hGa R₀ hBall.1 hC₂ hMono S hS π' hπ'
      have hP'D := hBallP P' ⟨πS', hπS', hP1', hPa', hP2'⟩
      have hAP : P' = A P := by
        refine Prod.ext ?_ ?_
        · apply algHom_ext_centerSubalgebraAdjoin
          · intro b
            rw [hP1' _ ⟨_, hRS (hC₂ (firstChart_subset_secondChart X (coe_mem_centerRing b)))⟩ rfl, hv' ⟨_, hC₂ (firstChart_subset_secondChart X (coe_mem_centerRing b))⟩,
              hmv2 (restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph) hPc b ⟨_, hC₂ (firstChart_subset_secondChart X (coe_mem_centerRing b))⟩ rfl]
            show _ = X.mA l c P.1 _
            rw [hPPh]; exact (axisMove_apply_eq_axisPointMap Ph hPh l c hc b).symm
          · intro i f hf
            rw [hPa' i f hf]
            show a i = X.mA l c P.1 f
            rw [(X.moves_apply_eq_of_mem_pointLevel_one P.1 hP1L i f hf).2.2 l c hc, hPa i f hf]
        · funext i
          rw [hP2' i ⟨allGaussVars Z i, hRS (hvR i)⟩ rfl, hv' ⟨allGaussVars Z i, hvR i⟩,
            hmv1 ⟨allGaussVars Z i, hvR i⟩ (variables_mem_insert_range Z i), ← hv ⟨allGaussVars Z i, hvR i⟩, ← hP2 i _ rfl]
      obtain ⟨ρ', hρ', hρo'⟩ := exists_isInUnitBallOf_liesOver_of_sameChartBall Z hB hGa _ (hdesc.1 (hAP ▸ hP'D))
      refine ⟨ρ'.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z)), isInUnitBall_of_isInUnitBallOf Z ρ' hρ', ?_, ?_⟩
      · intro f hf
        obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
        have e1 : ∀ ρ'' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, ρ'' (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f) =
            ρ'' ⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩ := fun ρ'' => congrArg ρ'' (Subtype.ext ((Subalgebra.coe_inclusion _ f).trans hi.symm))
        rw [AlgHom.comp_apply, AlgHom.comp_apply, e1, e1, apply_variables_of_liesOver Z ρ' _ hρo' i, apply_variables_of_liesOver Z ρ _ hρo i]
      · intro π₂ h₂ b f hf
        rw [hphc π₂ h₂, AlgHom.comp_apply, ← apply_firstChart_of_liesOver Z ρ' _ hρo' b _ ((Subalgebra.coe_inclusion _ f).trans hf)]
        exact hAθ b
    · rintro ⟨π₁', hπ₁', hm1, hm2⟩
      obtain ⟨ρ', hρ', hρc, hρa⟩ := exists_isInUnitBallOf_extension_chart Z hGb π₁' hπ₁'
      obtain ⟨ph', hph', hpha', hphv'⟩ := exists_isCentredPoint_under_of_isInUnitBallOf Z hGa ρ' hρ'
      have hρv : ∀ f : Z.R₁.R, ρ' (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f) = π₁' f := fun f => by
        have := AlgHom.congr_fun hρc f; rwa [AlgHom.comp_apply] at this
      let P'' : Point Z := (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)), P.2)
      have ho'' : LiesOver Z ρ' P'' := by
        refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => ?_⟩
        · obtain ⟨b, hb⟩ := exists_centerSubring_coe_eq hf
          have e0 : f₀ = ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ := Subtype.ext (hf₀.symm.trans hb.symm)
          rw [e0]
          show (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) _ = _
          rw [comp_inclusion_apply_eq_restrictToCenterSubring]
          exact hphv' (inclusionFirstToSecond b) f₁ (hf₁.trans (Z.Qb_Q _ f (by rw [← hb]; rfl)))
        · show (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) f₀ = ρ' f₁
          rw [AlgHom.comp_apply, hpha' i (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f₀) ((Subalgebra.coe_inclusion _ f₀).trans h₀),
            hρa i f₁ h₁]
        · have e1 : f = ⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩ := Subtype.ext hf
          rw [e1]
          have := hρv ⟨allGaussVars Z i, variables_mem_centerRing Z i⟩
          rw [Subalgebra.inclusion_mk] at this
          rw [this, hm1 ⟨allGaussVars Z i, variables_mem_centerRing Z i⟩ (variables_mem_insert_range Z i)]
          show ρ (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) ⟨allGaussVars Z i, variables_mem_centerRing Z i⟩) = P.2 i
          rw [Subalgebra.inclusion_mk, apply_variables_of_liesOver Z ρ _ hρo i]
          rfl
      have hb1'' : SameChartBall Z (thetaMap Z true (scaledParameters Y) (identityPoint Z)) P'' := Or.inr ⟨_, ρ', isCenteredPoint_val_of_isGaussTuple Z hB hGb, liesOver_val_thetaMap_identityPoint Z hB hGa, ho'', hρ'⟩
      have hP''eq : P'' = A (thetaMap Z true (scaledParameters Y) P) := by
        refine Prod.ext ?_ rfl
        apply algHom_ext_centerSubalgebraAdjoin
        · intro b
          show (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) _ = _
          rw [comp_inclusion_apply_eq_restrictToCenterSubring, hAθ b, hphv' (inclusionFirstToSecond b) ⟨_, centerRing_le_centerSubalgebraAdjoin Z (embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b))⟩ rfl]
          have := hρv ⟨_, embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b)⟩
          rw [Subalgebra.inclusion_mk] at this
          rw [this]
          exact (hm2 _ (fun b' f' hf' => hphv b' (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f') hf') b ⟨_, embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b)⟩ rfl)
        · intro i f hf
          rw [hAa i f hf]
          show (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) f = a i
          rw [AlgHom.comp_apply, hpha' i (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f) ((Subalgebra.coe_inclusion _ f).trans hf)]
      have hAPD := hdesc.2 (hP''eq ▸ hb1'')
      obtain ⟨πQ, hπQ, hq1, -, hq4⟩ := (hBall.2 S hS (A P)).1 hAPD
      refine ⟨πQ.comp (Subalgebra.inclusion hRS), isInUnitBall_centerRing_comp_inclusion_of_le R₀ S hRS πQ hπQ, ?_, ?_⟩
      · intro f hf
        obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
        rw [AlgHom.comp_apply, ← hq4 i _ ((Subalgebra.coe_inclusion _ f).trans hi.symm)]
        show P.2 i = π f
        rw [hP2 i ⟨f, hRS f.2⟩ hi.symm, hv f]
      · intro π₂ h₂ b f hf
        rw [hπ₂ π₂ h₂, AlgHom.comp_apply, ← hq1 ⟨_, firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ _ (hf.symm.trans (Subalgebra.coe_inclusion _ f).symm)]
        show X.mA l c P.1 _ = _
        rw [hPPh]; exact axisMove_apply_eq_axisPointMap Ph hPh l c hc b

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
