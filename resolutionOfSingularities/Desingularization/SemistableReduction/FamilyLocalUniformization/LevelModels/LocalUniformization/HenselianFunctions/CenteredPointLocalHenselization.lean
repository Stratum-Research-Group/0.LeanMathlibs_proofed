import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {M : ℕ}

theorem mem_productChartRing_of_mem_sup_adjoin (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (b : Fin M → Ω) {z : Ω} (hz : z ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b)) :
    z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b := ⟨z, hz, 1, Subalgebra.one_mem _, by simp, by simp⟩

theorem mem_productChartRing_of_mem_ring (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (b : Fin M → Ω) {z : Ω} (hz : z ∈ C.R) : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.mem_productChartRing_of_mem_sup_adjoin C b ((le_sup_left : C.R ≤ _) hz)

theorem apply_mem_productChartRing (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (b : Fin M → Ω) (i : Fin M) : b i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.mem_productChartRing_of_mem_sup_adjoin C b ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem exists_isCentredPoint_localHenselization_extending (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hLH : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) {b b' : Fin M → Ω}
    (hgb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val b 1) (hgb' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y) b' 1) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b)) :
    ∃ Pt : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S ![] Pt ∧ (∀ (f : K) (f' : S), (f : Ω) ∈ X.C₂.R → (f' : Ω) = f → Pt f' = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) ∧
      ∀ i (f' : S), (f' : Ω) = b i → Pt f' = b' i := by
  obtain ⟨C', hC'R, -⟩ := hP1 K X.C₂ M b hgb
  have hRS : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hz
  have hS' : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) C' S hle hS'
  obtain ⟨Qb, hQK, hQb_b, hQb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.exists_adjoinParams_algHom_extending_restrictToBase Y hgb hgb'
  have hC'Ra : C'.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b := hC'R.le
  let π₀ : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := ((Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.productChartRing_le_adjoinParams X b))).comp (Subalgebra.inclusion hC'Ra)
  have hpt0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint C'.R ![] π₀ :=
    ⟨fun f => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_adjoinParams_extension Y hY hgb hgb' Qb hQb).1 (Subalgebra.inclusion hC'Ra f), fun i => Fin.elim0 i⟩
  obtain ⟨π, ⟨hπpt, hπc⟩, -⟩ := hex π₀ hpt0
  have hval : ∀ (f' : S) (hf : (f' : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b), π f' = Qb ⟨f', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.productChartRing_le_adjoinParams X b hf⟩ := by
    intro f' hf
    have hf' : (f' : Ω) ∈ C'.R := by rw [hC'R]; exact hf
    have h2 : π (Subalgebra.inclusion hle ⟨f', hf'⟩) = π₀ ⟨f', hf'⟩ := by rw [← AlgHom.comp_apply, hπc]
    rw [show Subalgebra.inclusion hle ⟨f', hf'⟩ = f' from Subtype.ext rfl] at h2
    rw [h2]; rfl
  refine ⟨π, hπpt, fun f f' hf e => ?_, fun i f' hf' => ?_⟩
  · have hz : (f' : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b := by rw [e]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.mem_productChartRing_of_mem_ring X.C₂ b hf
    rw [hval f' hz, ← hQK]
    congr 1; exact Subtype.ext e
  · have hz : (f' : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b := by rw [hf']; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_productChartRing X.C₂ b i
    rw [hval f' hz, ← hQb_b i]
    congr 1; exact Subtype.ext hf'

theorem isCentredPoint_ext_localHenselization (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hLH : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) {b : Fin M → Ω}
    (hgb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val b 1) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b))
    (π₁ π₂ : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (h₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S ![] π₁) (h₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S ![] π₂)
    (hR : ∀ f : S, (f : Ω) ∈ C.R → π₁ f = π₂ f) (hb : ∀ i (f : S), (f : Ω) = b i → π₁ f = π₂ f) :
    π₁ = π₂ := by
  obtain ⟨C', hC'R, -⟩ := hP1 K C M b hgb
  have hRS : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hz
  have hS' : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) C' S hle hS'
  let E : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
    { carrier := {z | ∃ h : z ∈ S, π₁ ⟨z, h⟩ = π₂ ⟨z, h⟩}
      mul_mem' := by
        rintro x y ⟨h1, e⟩ ⟨h1', e'⟩
        refine ⟨S.mul_mem h1 h1', ?_⟩
        show π₁ (⟨x, h1⟩ * ⟨y, h1'⟩) = π₂ (⟨x, h1⟩ * ⟨y, h1'⟩)
        rw [map_mul, map_mul, e, e']
      add_mem' := by
        rintro x y ⟨h1, e⟩ ⟨h1', e'⟩
        refine ⟨S.add_mem h1 h1', ?_⟩
        show π₁ (⟨x, h1⟩ + ⟨y, h1'⟩) = π₂ (⟨x, h1⟩ + ⟨y, h1'⟩)
        rw [map_add, map_add, e, e']
      algebraMap_mem' := fun c => by
        refine ⟨S.algebraMap_mem c, ?_⟩
        show π₁ (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S c) = π₂ (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S c)
        rw [AlgHom.commutes, AlgHom.commutes] }
  have hB : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b) ≤ E := by
    refine sup_le (fun z hz => ⟨hRS z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.mem_productChartRing_of_mem_ring C b hz), hR _ hz⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨hRS _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_productChartRing C b i), hb i _ rfl⟩
  have hRa : ∀ z (hz : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b), π₁ ⟨z, hRS z hz⟩ = π₂ ⟨z, hRS z hz⟩ := by
    intro z hz
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hz
    obtain ⟨hgS, eg⟩ := hB hg
    obtain ⟨hhS, eh⟩ := hB hh
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    have hinv : h⁻¹ ∈ S := hRS _ ⟨1, Subalgebra.one_mem _, h, hh, h1, by rw [one_div]⟩
    have hu : (⟨h, hhS⟩ : S) * ⟨h⁻¹, hinv⟩ = 1 := Subtype.ext (by simp [hh0])
    have hne : π₁ ⟨h, hhS⟩ ≠ 0 := by
      intro h0; have := congrArg π₁ hu; rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
    have e1 : (⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ : S) * ⟨h, hhS⟩ = ⟨g, hgS⟩ :=
      Subtype.ext (by simp [div_mul_cancel₀ _ hh0])
    have a1 := congrArg π₁ e1
    have a2 := congrArg π₂ e1
    rw [map_mul] at a1 a2
    have : π₁ ⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ * π₁ ⟨h, hhS⟩ =
        π₂ ⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ * π₁ ⟨h, hhS⟩ := by
      rw [a1, eg, ← a2, eh]
    exact mul_right_cancel₀ hne this
  let π₀ : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := π₁.comp (Subalgebra.inclusion hle)
  have hpt0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint C'.R ![] π₀ := ⟨fun f => h₁.1 (Subalgebra.inclusion hle f), fun i => Fin.elim0 i⟩
  obtain ⟨π, -, huniq⟩ := hex π₀ hpt0
  have e1 := huniq π₁ ⟨h₁, rfl⟩
  have e2 := huniq π₂ ⟨h₂, by
    ext f
    have hf : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b := by rw [← hC'R]; exact f.2
    exact (hRa f hf).symm⟩
  rw [e1, e2]

theorem isometry_mem_localHenselization_of_map_mem {B B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.HenselizationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B') (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hB : ∀ f ∈ B, g f ∈ H.S) {f : Ω} (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B) : g f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B' := by
  have hgw : ∀ z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (g z) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z := fun z => by
    change ‖g z‖₊ = ‖z‖₊
    exact Subtype.ext (hg z)
  obtain ⟨G, θ₀, θ, h1, h2, h3, h4, h5, h6, h7⟩ := hf
  have hc : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B, g z ∈ H.S := fun z hz => H.map_mem_of_mem_localizationAtCenter g hgw hB hz
  let gr : Ω →+* Ω := (g : Ω ≃+* Ω)
  have hgr : ∀ z, gr z = g z := fun _ => rfl
  apply H.absorb H.S (by rw [H.coe])
  refine ⟨G.map gr, g θ₀, g θ, h1.map gr, fun i => ?_, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (hc _ h3), ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map, hgr]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (hc _ (h2 i))
  · rw [← hgr, ← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.map_eval_eq_eval_map, h4, map_zero]
  · rw [Polynomial.derivative_map, ← hgr, ← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.map_eval_eq_eval_map, hgr, hgw, h5]
  · rw [← map_sub, hgw]; exact h6
  · obtain ⟨p, hp, q, hq, hq1, rfl⟩ := h7
    have hm : ∀ z ∈ B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {θ}, g z ∈ H.S ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {g θ} := by
      intro z hz
      obtain ⟨P, hP, rfl⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.mem_sup_adjoin_singleton_iff.1 hz
      refine Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.mem_sup_adjoin_singleton_iff.2 ⟨P.map gr, fun i => ?_, ?_⟩
      · rw [Polynomial.coeff_map, hgr]; exact hB _ (hP i)
      · rw [← hgr θ, ← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.map_eval_eq_eval_map]; rfl
    exact ⟨g p, hm p hp, g q, hm q hq, by rw [hgw, hq1], by rw [map_div₀]⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
