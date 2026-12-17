import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaNearPushedEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingPolynomialValues
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem level_antitone (X : ChartTower p K a FF ℓA) {l l' : ℕ} (h : l ≤ l') : X.Lev l' ⊆ X.Lev l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (X.lev_anti _).trans ih

theorem productChartRing_mono {C C' : ValuationChart (normValuation Ω) K} (h : C.R ≤ C'.R) : productChartRing C a ≤ productChartRing C' a := by
  rintro z ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, sup_le_sup_right h _ hg, h', sup_le_sup_right h _ hh, h1, rfl⟩

theorem ring_le_productChartRing (C : ValuationChart (normValuation Ω) K) : C.R ≤ productChartRing C a := fun f hf =>
  ⟨f, (le_sup_left : C.R ≤ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a)) hf, 1,
    Subalgebra.one_mem _, by simp, by simp⟩

structure IsNormCompatiblePoint (Y : PushedEmbedding X) (P : K →ₐ[k] Ω) : Prop where
  norm : ∀ f, ‖P f‖ = ‖restrictedPoint Y f‖
  gauss : IsGaussTuple (normValuation Ω) P a 1

theorem norm_apply_of_mem_ring (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) {P : K →ₐ[k] Ω} (hP : IsNormCompatiblePoint Y P) (f : K) (hf : (f : Ω) ∈ X.C₂.R) :
    ‖P f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P f‖ < 1) ∧ (‖(f : Ω)‖ = 1 → ‖P f‖ = 1) := by
  rw [hP.norm]
  have h := hF.1 (IntermediateField.inclusion le_sup_left f) (secondChart_ring_le_thirdChart_ring X hf)
  refine ⟨h.1, h.2.1, fun h1 => ?_⟩
  have := h.2.2
  rw [← h1]; exact norm_eq_of_norm_sub_lt (by rw [h1]; exact this)

theorem norm_apply_eq_norm_boundaryCoord (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) {P : K →ₐ[k] Ω} (hP : IsNormCompatiblePoint Y P) (i : Fin X.C₂.r) (f : K)
    (hf : (f : Ω) = X.C₂.x i) : ‖P f‖ = ‖X.C₂.x i‖ := by
  rw [hP.norm]
  have hx3 : ∀ i, ‖restrictedPoint Y ⟨X.C₃.x i, X.C₃.mem_field_of_mem_ring (X.C₃.x_mem i).1⟩‖ = ‖X.C₃.x i‖ := fun i =>
    hF.2.1 i _ rfl
  have e : f = ⟨X.C₂.x i, X.C₂.mem_field_of_mem_ring (X.C₂.x_mem i).1⟩ := Subtype.ext hf
  rw [e]
  exact norm_restrictedPoint_of_isMonomial Y hF X.C₃ le_rfl hx3 _ ((X.h₃ true).le.2 i)

theorem exists_isCentredPoint_productChartRing (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) {P : K →ₐ[k] Ω}
    (hP : IsNormCompatiblePoint Y P) : ∃ π : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π ∧
      (∀ (z : productChartRing X.C₂ a) (f : K), (z : Ω) = f → π z = P f) ∧ ∀ i (z : productChartRing X.C₂ a), (z : Ω) = a i → π z = a i := by
  obtain ⟨Pa, h1, h2⟩ := exists_extension_adjoinParams_of_isGaussTuple P hga hP.gauss
  refine ⟨(Pa.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (Subalgebra.inclusion (productChartRing_le_adjoinParams X.C₂)),
    isCentredPoint_restrict_productChartRing X.C₂ P (norm_apply_of_mem_ring Y hF hP) (norm_apply_eq_norm_boundaryCoord Y hF hP) hga hP.gauss Pa h1 h2, fun z f hz => ?_, fun i z hz => ?_⟩
  · rw [← h1 f]
    show Pa (Subalgebra.inclusion (productChartRing_le_adjoinParams X.C₂) z) = Pa (IntermediateField.inclusion le_sup_left f)
    exact congrArg Pa (Subtype.ext hz)
  · rw [← h2 i]
    show Pa (Subalgebra.inclusion (productChartRing_le_adjoinParams X.C₂) z) = Pa ⟨a i, mem_sup_adjoin_range_self K a i⟩
    exact congrArg Pa (Subtype.ext hz)

theorem nnnorm_shiftVar_div_gaussVariable_le_radius (Y : PushedEmbedding X) (hcn : ∀ i, ‖Y.c i‖ = 1) (i : Fin X.e) : ‖Y.c i / Y.u‖₊ ≤ X.ρ := by
  have hu : ‖Y.u‖₊ = Y.ru := by
    have h := Y.gauss.1 (Fin.castAdd _ 0)
    rw [Fin.append_left, Fin.append_left, normValuation_apply] at h
    simpa using h
  have hc : ‖Y.c i‖₊ = 1 := by ext; simpa using hcn i
  rw [nnnorm_div, hu, hc]
  have h2 := Y.ru_gt
  rw [one_div_le Y.ru_pos (lt_trans zero_lt_one X.ρ_gt)]
  · exact (div_le_iff₀ (lt_trans zero_lt_one X.ρ_gt)).2 (by rw [mul_comm]; exact h2.le)

theorem letterMove_eq_comp_inclusion {h : productChartRing X.C₁ a ≤ productChartRing X.C₂ a} {h₁ : X.C₁.R ≤ productChartRing X.C₁ a} (πP πϑ : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hQ₀ : πP.comp (Subalgebra.inclusion h) ∈ X.Lev 1)
    (hR : ∀ b : chartSubring X.C₁, restrictToChartRing X.C₁ h₁ (X.mΘ true s (πP.comp (Subalgebra.inclusion h))) b =
      πϑ (Subalgebra.inclusion h ⟨((b : K) : Ω), h₁ b.2⟩))
    (ha : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → πP (Subalgebra.inclusion h f) = πϑ (Subalgebra.inclusion h f)) :
    X.mΘ true s (πP.comp (Subalgebra.inclusion h)) = πϑ.comp (Subalgebra.inclusion h) := by
  refine productChartRing_hom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_)
  · exact hR ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_ring hf⟩, hf⟩
  · rw [((X.map_apply_eq_of_eq_param _ hQ₀ i f hf).1 true s hs)]
    exact ha i f hf

theorem restrictToChartRing_apply (C : ValuationChart (normValuation Ω) K) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : C.R ≤ B)
    (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (r : chartSubring C) :
    restrictToChartRing C h π r = π ⟨((r : K) : Ω), h r.2⟩ := rfl

theorem thetaPushOnChart_inverse_apply_eq (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hcn : ∀ i, ‖Y.c i‖ = 1)
    {P ϑ : K →ₐ[k] Ω} (hP : IsNormCompatiblePoint Y P) (hϑ : IsNormCompatiblePoint Y ϑ) (hϑR : ∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true P Y.u Y.c b) :
    ∀ b : chartSubring X.C₁, thetaPushOnChart X false ϑ Y.u Y.c b = P b := by
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := productChartRing_mono hC12
  have h₁ : X.C₁.R ≤ productChartRing X.C₁ a := ring_le_productChartRing X.C₁
  have h₂ : X.C₂.R ≤ productChartRing X.C₂ a := ring_le_productChartRing X.C₂
  obtain ⟨πP, hπP, hπP1, hπP2⟩ := exists_isCentredPoint_productChartRing Y hF hga hP
  obtain ⟨πϑ, hπϑ, hπϑ1, hπϑ2⟩ := exists_isCentredPoint_productChartRing Y hF hga hϑ
  have hQ₀ : πP.comp (Subalgebra.inclusion h) ∈ X.Lev 6 := X.lev_top h πP hπP
  have hQ₁ : πP.comp (Subalgebra.inclusion h) ∈ X.Lev 1 := level_antitone X (by norm_num) hQ₀
  have hQ₂ : πP.comp (Subalgebra.inclusion h) ∈ X.Lev 2 := level_antitone X (by norm_num) hQ₀
  have hs : ∀ i, ‖Y.c i / Y.u‖₊ ≤ X.ρ := nnnorm_shiftVar_div_gaussVariable_le_radius Y hcn
  have htoP : restrictToChartRing X.C₂ h₂ πP = restrictPoint P (chartSubring X.C₂) := RingHom.ext fun r => by
    rw [restrictToChartRing_apply]; exact hπP1 ⟨((r : K) : Ω), h₂ r.2⟩ (r : K) rfl
  have htoϑ : restrictToChartRing X.C₂ h₂ πϑ = restrictPoint ϑ (chartSubring X.C₂) := RingHom.ext fun r => by
    rw [restrictToChartRing_apply]; exact hπϑ1 ⟨((r : K) : Ω), h₂ r.2⟩ (r : K) rfl
  have eP : restrictToChartRing X.C₁ h₁ (X.mΘ true (fun i => Y.c i / Y.u) (πP.comp (Subalgebra.inclusion h))) =
      thetaPushOnChart X true P Y.u Y.c := by
    rw [(X.mΘ_eq h h₁ h₂ πP hπP).1 true _ hs, htoP]; rfl
  have eϑ : restrictToChartRing X.C₁ h₁ (X.mΘ false (fun i => Y.c i / Y.u) (πϑ.comp (Subalgebra.inclusion h))) =
      thetaPushOnChart X false ϑ Y.u Y.c := by
    rw [(X.mΘ_eq h h₁ h₂ πϑ hπϑ).1 false _ hs, htoϑ]; rfl
  have hR : ∀ b : chartSubring X.C₁, restrictToChartRing X.C₁ h₁ (X.mΘ true (fun i => Y.c i / Y.u) (πP.comp (Subalgebra.inclusion h))) b =
      πϑ (Subalgebra.inclusion h ⟨((b : K) : Ω), h₁ b.2⟩) := fun b => by
    rw [eP, ← hϑR]
    exact (hπϑ1 (Subalgebra.inclusion h ⟨((b : K) : Ω), h₁ b.2⟩) (b : K)
      (by rw [Subalgebra.coe_inclusion])).symm
  have ha : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i →
      πP (Subalgebra.inclusion h f) = πϑ (Subalgebra.inclusion h f) := fun i f hf => by
    rw [hπP2 i (Subalgebra.inclusion h f) (by rw [Subalgebra.coe_inclusion]; exact hf),
      hπϑ2 i (Subalgebra.inclusion h f) (by rw [Subalgebra.coe_inclusion]; exact hf)]
  have hmove := letterMove_eq_comp_inclusion (h₁ := h₁) πP πϑ (fun i => Y.c i / Y.u) hs hQ₁ hR ha
  have hinv : X.mΘ false (fun i => Y.c i / Y.u) (πϑ.comp (Subalgebra.inclusion h)) =
      πP.comp (Subalgebra.inclusion h) := by
    have h0 := (X.m_inv _ hQ₂ true).1 _ hs
    rw [hmove] at h0; exact h0
  intro b
  rw [← eϑ, hinv, restrictToChartRing_apply]
  exact hπP1 (Subalgebra.inclusion h ⟨((b : K) : Ω), h₁ b.2⟩) (b : K) (by rw [Subalgebra.coe_inclusion])

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
