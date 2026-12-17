import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PointCompFamilyExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem map_point_aut_symm_of_map_point_aut (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (hSinv : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π) (g₁ : Ω ≃ₐ[k] Ω) (hg₁n : ∀ z, ‖g₁ z‖ = ‖z‖) (hg₁a : ∀ i, g₁ (a i) = a i)
    (hg₁R : ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g f₀ → g₁ (π f₀) = π f') :
    ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g.symm f₀ → g₁ (π f') = π f₀ := by
  have hRS2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a ≤ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hz
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h12 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := by
    rintro z ⟨g', hg', h', hh', h1, e⟩
    exact ⟨g', sup_le_sup_right hC12 _ hg', h', sup_le_sup_right hC12 _ hh', h1, e⟩
  have hS1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ S := fun z hz => hRS2 (h12 hz)
  have hC1Ra : ∀ z ∈ X.C₁.R, z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := fun z hz =>
    ⟨z, (le_sup_left : X.C₁.R ≤ _) hz, 1, Subalgebra.one_mem _, by simp, by simp⟩
  have hw : ∀ z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((FF t).g z) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z := fun z => Subtype.ext ((FF t).iso z)
  have hinvπ : ∀ (s s' : S), (s : Ω) * s' = 1 → π s' = (π s)⁻¹ := fun s s' h => by
    have h' : π s * π s' = 1 := by rw [← map_mul, show s * s' = 1 from Subtype.ext h, map_one]
    exact eq_inv_of_mul_eq_one_right h'
  let E : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
    { carrier := {z | z ∈ S ∧ (FF t).g z ∈ S ∧
        ∀ (u v : S), (u : Ω) = (FF t).g z → (v : Ω) = z → π u = g₁ (π v)}
      mul_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.mul_mem h1 h1', by rw [map_mul]; exact S.mul_mem h2 h2', fun u v hu hv => ?_⟩
        have hu' : u = ⟨(FF t).g x, h2⟩ * ⟨(FF t).g y, h2'⟩ := Subtype.ext (by rw [hu, map_mul]; rfl)
        have hv' : v = ⟨x, h1⟩ * ⟨y, h1'⟩ := Subtype.ext (by rw [hv]; rfl)
        rw [hu', hv', map_mul, map_mul, map_mul, e ⟨_, h2⟩ ⟨x, h1⟩ rfl rfl, e' ⟨_, h2'⟩ ⟨y, h1'⟩ rfl rfl]
      add_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.add_mem h1 h1', by rw [map_add]; exact S.add_mem h2 h2', fun u v hu hv => ?_⟩
        have hu' : u = ⟨(FF t).g x, h2⟩ + ⟨(FF t).g y, h2'⟩ := Subtype.ext (by rw [hu, map_add]; rfl)
        have hv' : v = ⟨x, h1⟩ + ⟨y, h1'⟩ := Subtype.ext (by rw [hv]; rfl)
        rw [hu', hv', map_add, map_add, map_add, e ⟨_, h2⟩ ⟨x, h1⟩ rfl rfl, e' ⟨_, h2'⟩ ⟨y, h1'⟩ rfl rfl]
      algebraMap_mem' := fun c => by
        have hgc : (FF t).g (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω c) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω c := (FF t).g.commutes (c : k)
        refine ⟨S.algebraMap_mem c, by rw [hgc]; exact S.algebraMap_mem c, fun u v hu hv => ?_⟩
        have hu' : u = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S c := Subtype.ext (by rw [hu, hgc]; rfl)
        have hv' : v = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S c := Subtype.ext (by rw [hv]; rfl)
        rw [hu', hv', AlgHom.commutes]; exact (g₁.commutes (c : k)).symm }
  have hC1E : X.C₁.R ≤ E := fun z hz => by
    refine ⟨hS1 (hC1Ra z hz), by rw [← SetLike.mem_coe, hS]; exact (X.g_mem t z hz).1, fun u v hu hv => ?_⟩
    exact (hg₁R v u (by rw [hv]; exact hz) (by rw [hu, hv])).symm
  have haE : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤ E := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hai : a i ∈ S := hRS2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.param_mem_productChartRing X i)
    refine ⟨hai, by rw [(FF t).map_param i]; exact hai, fun u v hu hv => ?_⟩
    rw [hπ.2.2 i u (by rw [hu, (FF t).map_param i]), hπ.2.2 i v hv, hg₁a]
  have hR1E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X ≤ E := sup_le hC1E haE
  have hinvE : ∀ z ∈ E, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z = 1 → z⁻¹ ∈ E := by
    rintro z ⟨h1, h2, e⟩ hz1
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
    have hgz1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((FF t).g z) = 1 := by rw [hw]; exact hz1
    have hgz0 : (FF t).g z ≠ 0 := by intro h0; rw [h0] at hgz1; simp at hgz1
    refine ⟨hSinv z h1 hz1, by rw [map_inv₀]; exact hSinv _ h2 hgz1, fun u v hu hv => ?_⟩
    rw [hinvπ ⟨_, h2⟩ u (by rw [hu, map_inv₀]; exact mul_inv_cancel₀ hgz0),
      hinvπ ⟨z, h1⟩ v (by rw [hv]; exact mul_inv_cancel₀ hz0), map_inv₀, e ⟨_, h2⟩ ⟨z, h1⟩ rfl rfl]
  have hRaE : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ E := by
    rintro z ⟨g', hg', h', hh', h1, rfl⟩
    rw [div_eq_mul_inv]
    exact E.mul_mem (hR1E hg') (hinvE _ (hR1E hh') h1)
  have hgS : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a, (FF t).g f ∈ S := fun f => (hRaE f.2).2.1
  have hPt2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x (π.comp (Subalgebra.inclusion hRS2)) := by
    refine ⟨fun f => ?_, fun i f hf => ?_⟩
    · have h := hπ.1.1 (Subalgebra.inclusion hRS2 f)
      rw [Subalgebra.coe_inclusion] at h
      rw [AlgHom.comp_apply]; exact h
    · rw [AlgHom.comp_apply]
      exact hπ.1.2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf)
  have hP6 : π.comp (Subalgebra.inclusion hS1) ∈ X.Lev 6 := by
    have e : (π.comp (Subalgebra.inclusion hRS2)).comp (Subalgebra.inclusion h12) =
      π.comp (Subalgebra.inclusion hS1) := AlgHom.ext fun f => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.inclusion_inclusion]
    rw [← e]; exact X.lev_top h12 _ hPt2
  have hP2 : π.comp (Subalgebra.inclusion hS1) ∈ X.Lev 2 :=
    X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 hP6)))
  let π₂ : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := ((g₁ : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp π
  have hπ₂app : ∀ f, π₂ f = g₁ (π f) := fun f => rfl
  have hπ₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S X.C₂.x π₂ := by
    refine ⟨fun f => ?_, fun i f hf => ?_⟩
    · rw [hπ₂app, hg₁n]; exact hπ.1.1 f
    · rw [hπ₂app, hg₁n]; exact hπ.1.2 i f hf
  have hfwd : X.mφ true t (π.comp (Subalgebra.inclusion hS1)) = π₂.comp (Subalgebra.inclusion hS1) := by
    ext f
    rw [X.mφ_eq S hS1 hS π hπ.1 true t f ⟨_, hgS f⟩ (by rw [if_pos rfl]), AlgHom.comp_apply, hπ₂app]
    exact (hRaE f.2).2.2 ⟨_, hgS f⟩ (Subalgebra.inclusion hS1 f) rfl (Subalgebra.coe_inclusion _ _)
  have hinv : X.mφ false t (X.mφ true t (π.comp (Subalgebra.inclusion hS1))) = π.comp (Subalgebra.inclusion hS1) :=
    (X.m_inv _ hP2 true).2 t
  intro f₀ f' hf₀ hf'
  have e1 : X.mφ false t (π₂.comp (Subalgebra.inclusion hS1)) ⟨f₀, hC1Ra _ hf₀⟩ =
      (π.comp (Subalgebra.inclusion hS1)) ⟨f₀, hC1Ra _ hf₀⟩ := by rw [← hfwd, hinv]
  rw [X.mφ_eq S hS1 hS π₂ hπ₂ false t _ f' (by rw [hf', if_neg Bool.false_ne_true])] at e1
  rw [hπ₂app, AlgHom.comp_apply] at e1
  exact e1.trans (congrArg π (Subtype.ext (by rw [Subalgebra.coe_inclusion])))

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
