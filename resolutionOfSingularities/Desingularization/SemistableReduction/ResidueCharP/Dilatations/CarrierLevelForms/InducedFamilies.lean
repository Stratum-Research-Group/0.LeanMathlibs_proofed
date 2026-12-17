import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries

private theorem exists_forall₂_of_forall_exists {α β : Type*} {R : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, R a b) → ∃ l' : List β, List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_forall₂_of_forall_exists l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

private theorem subalgebra_le_of_mem_spec {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
    {A R : Subalgebra vk.integer K} (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

private theorem le_of_mem_spec_subalgebra {K : Type u} [Field K] {k : Type u} [Field k] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

private theorem dominates_refl {K : Type u} [Field K] {k : Type u} [Field k] [Algebra k K] (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

private theorem subalgebra_dominates_trans {K : Type u} [Field K] {k : Type u} [Field k] [Algebra k K] {R₁ R₂ R₃ : Subalgebra k K}
    (h₁ : Desingularization.LogRegularModels.Dominates R₁ R₂) (h₂ : Desingularization.LogRegularModels.Dominates R₂ R₃) : Desingularization.LogRegularModels.Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

private theorem monomials_congr {K : Type u} [Field K] {k : Type u} [Field k] [Algebra k K] {π₁ π₂ : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : π₁ R = π₂ R) : Desingularization.LogRegularModels.monomials π₁ R = Desingularization.LogRegularModels.monomials π₂ R := by
  simp [Desingularization.LogRegularModels.monomials, h]

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']

private theorem restrictSubalgebra_mono {R R' : Subalgebra g.vE.integer K} (h : R ≤ R') : L.restrictSubalgebra R ≤ L.restrictSubalgebra R' := fun _ hx => h hx

private theorem injective_subalgebraToField : Function.Injective (subalgebraToField L ξ) := fun a b h => Subtype.ext (L.incl.injective h)

private theorem map_mem_imageSubalgebra (ρ : ξ →+* K') {R : Subalgebra L.valuation.integer L.FormField} (f : ξ) (hf : (f : L.FormField) ∈ R) : ρ f ∈ imageSubalgebra ρ R :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

private theorem imageSubalgebra_le_normalization (ρ : ξ →+* K') (R : Subalgebra L.valuation.integer L.FormField) : imageSubalgebra ρ R ≤ Desingularization.LogRegularModels.normalization (imageSubalgebra ρ R) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral (imageSubalgebra ρ R) x
  exact isIntegral_algebraMap (R := imageSubalgebra ρ R) (A := K') (x := ⟨x, hx⟩)

private theorem residueIdeal_eq_spanIn_imageSet {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} {ρ : ξ →+* K'} {R' : Subalgebra kk K'} {R : Subalgebra L.valuation.integer L.FormField}
    (hU : ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R) (hB : LiesOverLevelPoint Y ρ R' R) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) :
    residueIdeal Y ρ J R' = Desingularization.LogRegularModels.spanIn R' (imageSet ρ (J R)) := by
  unfold residueIdeal
  congr 1
  ext z
  constructor
  · rintro ⟨R₂, h2, hz⟩
    rwa [hU R₂ h2] at hz
  · intro hz
    exact ⟨R, hB, hz⟩

private theorem imageSubalgebra_fg {ρ : ξ →+* K'} (hρ : IsResidueMap L ξ ρ) {C : Subalgebra L.valuation.integer L.FormField} (hC : C.FG) (hle : C ≤ ξ) : (imageSubalgebra ρ C).FG := by
  classical
  obtain ⟨s, hs⟩ := hC
  let S' : Set K' := (fun f : ξ => ρ f) '' {f : ξ | (f : L.FormField) ∈ (s : Set L.FormField)}
  have hfin : S'.Finite := by
    refine Set.Finite.image _ ?_
    exact Set.Finite.preimage (fun a _ b _ h => Subtype.ext h) s.finite_toSet
  refine Subalgebra.fg_def.2 ⟨S', hfin, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨f, hf, rfl⟩
    exact Algebra.subset_adjoin ⟨f, hs ▸ Algebra.subset_adjoin hf, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨f, hf, rfl⟩
    have key : ∀ x (hx : x ∈ Algebra.adjoin L.valuation.integer (s : Set L.FormField)), ∀ hξ : x ∈ ξ, ρ ⟨x, hξ⟩ ∈ Algebra.adjoin kk S' := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact fun hξ => Algebra.subset_adjoin ⟨⟨x, hξ⟩, hx, rfl⟩
      | algebraMap c =>
        intro hξ
        have : (⟨algebraMap L.valuation.integer L.FormField c, hξ⟩ : ξ) = algebraMap L.valuation.integer ξ c := rfl
        rw [this, hρ.compat]
        exact Subalgebra.algebraMap_mem _ _
      | add x y hx hy h1 h2 =>
        intro hξ
        have : (⟨x + y, hξ⟩ : ξ) = ⟨x, hle (hs ▸ hx)⟩ + ⟨y, hle (hs ▸ hy)⟩ := rfl
        rw [this, RingHom.map_add]
        exact Subalgebra.add_mem _ (h1 _) (h2 _)
      | mul x y hx hy h1 h2 =>
        intro hξ
        have : (⟨x * y, hξ⟩ : ξ) = ⟨x, hle (hs ▸ hx)⟩ * ⟨y, hle (hs ▸ hy)⟩ := rfl
        rw [this, map_mul]
        exact Subalgebra.mul_mem _ (h1 _) (h2 _)
    exact key f (hs ▸ hf) f.2
end

section
variable {K' : Type u} [Field K'] [Algebra kk K']

theorem exists_induced_presentation_of_chart_le (hLevelModelStrictStability : LevelModelStrictStability g) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
    {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {ρ : ξ →+* K'} (h : VerticalSetting A L 𝔰 G Y ξ φ) (hρ : IsResidueMap L ξ ρ)
    {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X} (hm : m ∈ A.c.M) (i : m.ι) (hle : L.restrictSubalgebra (m.A i) ≤ ξ) : ∃ p', InducesReducedPresentation ρ (m.p i) p' := by
  have hpa : IsPresentationAt A L ξ (m.p i) := Or.inr ⟨m, hm, i, rfl, hle⟩
  have hkeep := (hLevelModelStrictStability A L 𝔰 h.ok h.mod).1 ξ (h.op.1 h.memY) (m.p i) hpa
  have hcl := h.cl ξ h.memY (m.p i) hpa
  obtain ⟨t, ht⟩ := (h.ok.pres m hm i).2.2
  have hTA : (m.p i).T ∈ m.A i := ((m.chart i).2.2.1).1
  obtain ⟨p', hp'⟩ := IsInducedPresentation.exists_of_expansion_coeff_mem_range (ι := subalgebraToField L ξ) (r := ρ) (kk := kk) injective_subalgebraToField hρ.surj (m.p i)
    (fun f d => by
      obtain ⟨c, hc, e⟩ := hkeep f f.2 d
      exact ⟨⟨c, hc⟩, e⟩)
    (fun f hf d c hc => by
      obtain ⟨c₁, hc₁, e₁⟩ := hcl f ⟨f.2, fun _ => (hρ.ker f).1 hf⟩ d
      have hcc : (c : L.FormField) = c₁ := L.incl.injective (hc.trans e₁.symm)
      exact (hρ.ker c).2 (by rw [hcc]; exact hc₁.2 le_rfl))
    ⟨⟨t, hle (show L.incl t ∈ m.A i by rw [ht]; exact hTA)⟩, ht⟩
    (fun a => by
      obtain ⟨y, hy⟩ := DiscreteSubfield.residueMap_surjective L.toDiscreteSubfieldOver a
      refine ⟨algebraMap L.valuation.integer ξ y, ?_, ?_⟩
      · rw [hρ.compat, ← hy]
        rfl
      · have e : subalgebraToField L ξ (algebraMap L.valuation.integer ξ y) = algebraMap g.Eb A.K ((y : L.E) : g.Eb) := L.compat (y : L.E)
        rw [e, (m.p i).τ.commutes]
        simp [MvPowerSeries.algebraMap_apply])
  exact ⟨p', (induces_iff_induces_comp_inclusion ρ _ _).2 hp'⟩

theorem inducesResidue_inclusion_of_carrier {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} (ρ : ξ →+* K')
    {A₀ : Subalgebra L.valuation.integer L.FormField} (hle : A₀ ≤ ξ) {pL : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation L.valuation L.FormField} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'}
    (hC : ∃ h : pL.N = p.N, L.incl pL.T = p.T ∧ (∀ a, pL.ε a = p.ε (Fin.cast h a)) ∧
      ∀ (f : L.FormField) (d : Fin pL.N →₀ ℕ), L.incl (coeff d (pL.τ f)) = coeff (d.mapDomain (Fin.cast h)) (p.τ (L.incl f)))
    (hA : pL.IsAlgebraicOn A₀) (hind : InducesReducedPresentation ρ p p') : IsInducedPresentation A₀.val.toRingHom (ρ.comp (Subalgebra.inclusion hle).toRingHom) pL p' := by
  obtain ⟨hT0, B, s, t, hBc, -, -, -, htC, -⟩ := hA
  have hco : ∀ (a : A₀) d, coeff d (pL.τ a) ∈ A₀ := fun a d => by
    have := hBc _ (t (MvPolynomial.C a)).2 d
    rwa [htC] at this
  rcases pL with ⟨N, τL, i0, TL, εL, fTL⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨h1, hT1, hε1, hc1⟩ := hC
  obtain ⟨h2, hε2, ⟨t', ht', hT'⟩, hc2⟩ := hind
  dsimp only at h1 h2 hT1 hε1 hc1 hε2 hT' hc2 hco hT0 ⊢
  subst h1 h2
  refine ⟨rfl, fun a => ?_, ⟨⟨TL, hT0⟩, rfl, ?_⟩, fun f d => ⟨⟨_, hco f d⟩, rfl, ?_⟩⟩
  · show ε' _ = εL a
    rw [hε1]
    exact hε2 a
  · show T' = ρ (Subalgebra.inclusion hle ⟨TL, hT0⟩)
    rw [hT']
    congr 1
    apply Subtype.ext
    apply L.incl.injective
    rw [ht', ← hT1]
    rfl
  · obtain ⟨c, hc, e⟩ := hc2 ⟨f, hle f.2⟩ d
    have e1 := hc1 f d
    rw [mapDomain_finCast_self] at e1 ⊢
    rw [mapDomain_finCast_self] at e
    have hcc : (c : L.FormField) = coeff d (τL f) := L.incl.injective (by rw [hc, e1])
    show coeff d (τ' (ρ ⟨f, hle f.2⟩)) = ρ ⟨coeff d (τL f), hle (hco f d)⟩
    rw [e]
    congr 1
    exact Subtype.ext hcc
end

section
variable {K' : Type u} [Field K'] [Algebra kk K']

theorem exists_residue_div_eq_of_chart_le (hDn : IsLocalizationOfChartAtVertical g) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
    {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {ρ : ξ →+* K'} (h : VerticalSetting A L 𝔰 G Y ξ φ) (hρ : IsResidueMap L ξ ρ)
    {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X} (hm : m ∈ A.c.M) (i : m.ι) (hle : L.restrictSubalgebra (m.A i) ≤ ξ) :
    ∀ y : K', ∃ a b : L.restrictSubalgebra (m.A i), ρ ⟨b, hle b.2⟩ ≠ 0 ∧ y = ρ ⟨a, hle a.2⟩ / ρ ⟨b, hle b.2⟩ := by
  intro y
  obtain ⟨f, rfl⟩ := hρ.surj y
  obtain ⟨-, hloc⟩ := hDn A L h.ok m hm i ξ (h.gok.op.1 h.memG) h.str.1 hle
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hloc f f.2
  have hb0 : ρ ⟨b, hle hb⟩ ≠ 0 := fun h0 => ((hρ.ker _).1 h0).2 hbu
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1
  apply Subtype.ext
  show (f : L.FormField) * b = a
  rw [hfab, div_mul_cancel₀ _ hbu.2.1]

theorem preservesCoeffs_normalization_imageSubalgebra (hK : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties kk) {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {ρ : ξ →+* K'}
    (hρ : IsResidueMap L ξ ρ) {C A₀ : Subalgebra L.valuation.integer L.FormField} (hCfg : C.FG) (hle : C ≤ ξ) (hA₀C : A₀ ≤ C)
    (hfrac : ∀ y : K', ∃ a b : A₀, ρ ⟨b, hle (hA₀C b.2)⟩ ≠ 0 ∧ y = ρ ⟨a, hle (hA₀C a.2)⟩ / ρ ⟨b, hle (hA₀C b.2)⟩)
    {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} (hkeepC : PresentationPreserves L p (C : Set L.FormField)) {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hind : InducesReducedPresentation ρ p p') :
    Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p'.τ (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ C)) := by
  refine hK.mapsCoeffsInto_normalization p'.τ p'.id0 (imageSubalgebra_fg hρ hCfg hle) ?_ ?_
  · intro y
    obtain ⟨a, b, hb0, rfl⟩ := hfrac y
    exact ⟨_, map_mem_imageSubalgebra ρ _ (hA₀C a.2), _, map_mem_imageSubalgebra ρ _ (hA₀C b.2), hb0, rfl⟩
  · intro z hz
    refine hK.kadjoin p'.τ (B := Desingularization.LogRegularModels.normalization (imageSubalgebra ρ C)) ?_ z hz
    rintro _ ⟨f, hf, rfl⟩
    have hco := IsInducedPresentation.coeff_expand_mem_map injective_subalgebraToField ((induces_iff_induces_comp_inclusion ρ _ _).1 hind) {c : ξ | (c : L.FormField) ∈ C} f (fun d => by
      obtain ⟨c, hc, e⟩ := hkeepC f hf d
      exact ⟨⟨c, hle hc⟩, hc, e⟩)
    intro d
    obtain ⟨c, hc, e⟩ := hco d
    rw [e]
    exact imageSubalgebra_le_normalization ρ C (map_mem_imageSubalgebra ρ c hc)

theorem coeffIn_span_residueImage_of_mem (hLevelModelStrictStability : LevelModelStrictStability g) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
    {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {ρ : ξ →+* K'} (h : VerticalSetting A L 𝔰 G Y ξ φ)
    {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X} (hm : m ∈ A.c.M) (i : m.ι) (hle : L.restrictSubalgebra (m.A i) ≤ ξ) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ Y)
    (hiR : L.restrictSubalgebra (m.A i) ≤ R) {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hind : InducesReducedPresentation ρ (m.p i) p') (R' : Subalgebra kk K') :
    ∀ z ∈ imageSet ρ (φ R), Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.LogRegularModels.spanIn R' (imageSet ρ (φ R))) (p'.τ z) := by
  have hφk := h.phiS R hR (m.p i) (Or.inr ⟨m, hm, i, rfl, hiR⟩)
  have hξk := (hLevelModelStrictStability A L 𝔰 h.ok h.mod).1 ξ (h.op.1 h.memY) (m.p i) (Or.inr ⟨m, hm, i, rfl, hle⟩)
  rintro _ ⟨f₀, hf₀, rfl⟩
  have hco := IsInducedPresentation.coeff_expand_mem_map injective_subalgebraToField ((induces_iff_induces_comp_inclusion ρ _ _).1 hind) {c : ξ | (c : L.FormField) ∈ φ R} f₀ (fun d => by
    obtain ⟨c, hc, e⟩ := hφk f₀ hf₀ d
    obtain ⟨c', hc', e'⟩ := hξk f₀ f₀.2 d
    have hcc : c = c' := L.incl.injective (e.trans e'.symm)
    exact ⟨⟨c', hc'⟩, show c' ∈ φ R from hcc ▸ hc, e'⟩)
  intro d
  obtain ⟨c, hc, e⟩ := hco d
  rw [e]
  exact Submodule.subset_span ⟨c, hc, rfl⟩

set_option maxHeartbeats 800000 in
theorem existsInducedFamilies_of_strictStability [Desingularization.PerfectBaseField kk] (hLevelModelStrictStability : LevelModelStrictStability g) (hCov : ExistsFiniteChartCover g) (hRC : ResidueChartSpec g) (hO : ExistsResidueMapAndCenter g) (hDn : IsLocalizationOfChartAtVertical g)
    (hRM : RadiusIsMonomial g) (hMR : MonomialResidueIsMonomial g) (hAlg : CarrierBaseChange kk) : ExistsInducedFamilies g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' h hc hρ hX hπ
  have hB := ChartAxioms.subalgebraSpectrumProperties kk
  have hV := ChartAxioms.normalVarietyProperties kk
  have hK := ChartAxioms.coeffPreservationProperties kk
  have hId := ChartAxioms.idealSheafAxioms kk
  have hIc := ChartAxioms.integralClosureAxioms kk
  obtain ⟨hUq, hCh⟩ := hRC A L 𝔰 G Y ξ φ K' ρ h hρ
  obtain ⟨ρo, hUp, hPt⟩ := hO A L 𝔰 G Y ξ φ K' ρ h hρ
  have hρo : Function.Surjective ρo := fun y => by
    obtain ⟨f, rfl⟩ := hρ.surj y
    exact ⟨toBaseChangePoint L ξ f, hUp.ext f _⟩
  apply exists_forall₂_of_forall_exists
  intro m hm
  choose n C hC hcov using hCov A L 𝔰 Y h.ok h.mod h.op m hm
  let ι' := {x : Σ i : m.ι, Fin (n i) // C x.1 x.2 ≤ ξ}
  have hle0 : ∀ x : ι', L.restrictSubalgebra (m.A x.1.1) ≤ ξ := fun x => (hC x.1.1 x.1.2).2.1.trans x.2
  have hex : ∀ x : ι', ∃ p', InducesReducedPresentation ρ (m.p x.1.1) p' := fun x => exists_induced_presentation_of_chart_le hLevelModelStrictStability h hρ hm x.1.1 (hle0 x)
  choose P hP using hex
  let Ā : ι' → Subalgebra kk K' := fun x => Desingularization.LogRegularModels.normalization (imageSubalgebra ρ (C x.1.1 x.1.2))
  have hChx : ∀ x : ι', Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf (C x.1.1 x.1.2) ξ ∧ Desingularization.LogRegularModels.IsAffineChart (Ā x) ∧
      ∀ R', R' ∈ Desingularization.LogRegularModels.spec (Ā x) ↔ R' ∈ normalizedResidueSpace Y ρ ∧ ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (C x.1.1 x.1.2), LiesOverLevelPoint Y ρ R' R :=
    fun x => hCh _ (hC x.1.1 x.1.2).1 (hC x.1.1 x.1.2).2.2.1 x.2
  have hspecX : ∀ x : ι', Desingularization.LogRegularModels.spec (Ā x) ⊆ F'.X := fun x R' hR' => by
    rw [hX]; exact (((hChx x).2.2 R').1 hR').1
  have hfr : ∀ x : ι', ∀ y : K', ∃ a b : L.restrictSubalgebra (m.A x.1.1), ρ ⟨b, hle0 x b.2⟩ ≠ 0 ∧ y = ρ ⟨a, hle0 x a.2⟩ / ρ ⟨b, hle0 x b.2⟩ :=
    fun x => exists_residue_div_eq_of_chart_le hDn h hρ hm x.1.1 (hle0 x)
  have hkeepA : ∀ x : ι', Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs (P x).τ (Ā x) := fun x =>
    preservesCoeffs_normalization_imageSubalgebra hK hρ (hC x.1.1 x.1.2).1.1 x.2 (hC x.1.1 x.1.2).2.1 (hfr x) (hC x.1.1 x.1.2).2.2.2 (hP x)
  have hAlgx : ∀ x : ι', (P x).IsAlgebraicOn (Ā x) := by
    intro x
    obtain ⟨pL, hpl1, hpl2⟩ := hc m hm x.1.1
    exact hAlg L.E L.valuation L.FormField K' (L.restrictSubalgebra (m.A x.1.1)) (Ā x) (ρ.comp (Subalgebra.inclusion (hle0 x)).toRingHom) pL (P x) hpl2 (hChx x).2.1
      (fun a => imageSubalgebra_le_normalization ρ _ (map_mem_imageSubalgebra ρ _ ((hC x.1.1 x.1.2).2.1 a.2))) (inducesResidue_inclusion_of_carrier ρ (hle0 x) hpl1 hpl2 (hP x)) (hfr x) (hkeepA x)
  have hGrpx : ∀ x : ι', (P x).IsGroupLaw := fun x =>
    IsInducedPresentation.isGroupLaw injective_subalgebraToField hρ.surj ((induces_iff_induces_comp_inclusion ρ _ _).1 (hP x)) ((m.chart x.1.1).2.2.2)
  have hcoverR : ∀ R' R, LiesOverLevelPoint Y ρ R' R → R' ∈ normalizedResidueSpace Y ρ → ∀ i, L.restrictSubalgebra (m.A i) ≤ R →
      ∃ x : ι', x.1.1 = i ∧ R' ∈ Desingularization.LogRegularModels.spec (Ā x) ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (C x.1.1 x.1.2) := by
    intro R' R hBel hR' i hi
    obtain ⟨a, ha⟩ := hcov i R hBel.1 hi
    exact ⟨⟨⟨i, a⟩, (subalgebra_le_of_mem_spec ha).trans hBel.2.1⟩, rfl, ((hChx _).2.2 R').2 ⟨hR', R, ha, hBel⟩, ha⟩
  have hcover : ∀ R' ∈ F'.X, ∃ x, R' ∈ Desingularization.LogRegularModels.spec (Ā x) := by
    intro R' hR'
    have hR'' : R' ∈ normalizedResidueSpace Y ρ := hX ▸ hR'
    obtain ⟨R, hBel, -⟩ := id hR''
    obtain ⟨R₀, hR₀, -, -, hR₀R, -⟩ := hPt R' R hBel
    obtain ⟨i, hi⟩ := m.cover R₀ hR₀
    obtain ⟨x, -, hx, -⟩ := hcoverR R' R hBel hR'' i ((restrictSubalgebra_mono (subalgebra_le_of_mem_spec hi)).trans hR₀R)
    exact ⟨x, hx⟩
  have hcompat : ∀ x y : ι', ∀ R' ∈ Desingularization.LogRegularModels.spec (Ā x) ∩ Desingularization.LogRegularModels.spec (Ā y), (P x).T = (P y).T ∧
      ∃ c, Desingularization.SemistableReduction.BallPresentations.IsReparametrization R' c ∧ ∀ f, (P y).τ f = subst c ((P x).τ f) := by
    rintro x y R' ⟨h1, h2⟩
    obtain ⟨-, R₁, hR₁, hB₁⟩ := ((hChx x).2.2 R').1 h1
    obtain ⟨-, R₂, hR₂, hB₂⟩ := ((hChx y).2.2 R').1 h2
    have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.1 h1).1
    have e := hUq R' R₂ R₁ hloc hB₂ hB₁
    subst e
    obtain ⟨R₀, -, hR₀ξ, hR₀', -, hR₀m⟩ := hPt R' R₂ hB₂
    have hix : L.restrictSubalgebra (m.A x.1.1) ≤ R₂ := (hC _ _).2.1.trans (subalgebra_le_of_mem_spec hR₁)
    have hiy : L.restrictSubalgebra (m.A y.1.1) ≤ R₂ := (hC _ _).2.1.trans (subalgebra_le_of_mem_spec hR₂)
    obtain ⟨hT, hrep⟩ := m.compat x.1.1 y.1.1 R₀ ⟨hR₀m m hm x.1.1 hix, hR₀m m hm y.1.1 hiy⟩
    refine ⟨?_, IsInducedPresentation.exists_isReparametrization (ι := (L.baseChangePoint ξ).val.toRingHom) (r := ρo) Subtype.val_injective hρo (fun z hz => ⟨⟨z, hR₀ξ hz⟩, rfl⟩)
      (fun c hc => hR₀' c hc) (isInducedPresentation_baseChangePoint hUp (hP x)) (isInducedPresentation_baseChangePoint hUp (hP y)) hrep⟩
    obtain ⟨-, -, ⟨t₁, ht₁, e₁⟩, -⟩ := hP x
    obtain ⟨-, -, ⟨t₂, ht₂, e₂⟩, -⟩ := hP y
    rw [e₁, e₂]
    congr 1
    exact Subtype.ext (L.incl.injective (by rw [ht₁, ht₂, hT]))
  let m' : Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X :=
    { ι := ι'
      fin := by have := m.fin; infer_instance
      A := Ā
      p := P
      chart := fun x => ⟨(hChx x).2.1, hspecX x, hAlgx x, hGrpx x⟩
      cover := hcover
      compat := hcompat }
  refine ⟨m', ?_, ?_, ?_, ?_⟩
  · intro R' R hR' hBel i hi
    obtain ⟨x, rfl, hx, -⟩ := hcoverR R' R hBel (hX ▸ hR') i hi
    exact ⟨P x, ⟨x, rfl, R', hx, dominates_refl R'⟩, hP x⟩
  · rintro R' hR' q' ⟨x, rfl, R₀', hR₀', hd⟩
    obtain ⟨-, R, hRC, hBel⟩ := ((hChx x).2.2 R₀').1 hR₀'
    exact ⟨R, x.1.1, ⟨hBel.1, hBel.2.1, subalgebra_dominates_trans hd hBel.2.2⟩, (hC _ _).2.1.trans (subalgebra_le_of_mem_spec hRC), hP x⟩
  · intro R' hR' p' hp' f hf
    rw [hId.pull_self F'.var F'.idl hR'] at hf ⊢
    obtain ⟨x, rfl, R₀', hR₀', hd⟩ := hp'
    have hR'x : R' ∈ Desingularization.LogRegularModels.spec (Ā x) := hV.chart_mem F'.var (hspecX x) hR' ((le_of_mem_spec_subalgebra hR₀').trans hd.1)
    obtain ⟨-, R, hRC, hBel⟩ := ((hChx x).2.2 R').1 hR'x
    have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.1 hR'x).1
    have hE : F'.π R' = Desingularization.LogRegularModels.spanIn R' (imageSet ρ (φ R)) := by
      rw [hπ R' hR']
      exact residueIdeal_eq_spanIn_imageSet (fun R₂ h2 => hUq R' R₂ R hloc h2 hBel) hBel φ
    rw [hE] at hf ⊢
    have hkR' : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs (P x).τ R' := hK.kloc (P x).τ (P x).id0 (hkeepA x) (hB.spec_iff.1 hR'x).2
    have hgen := coeffIn_span_residueImage_of_mem hLevelModelStrictStability h hm x.1.1 (hle0 x) hBel.1 ((hC _ _).2.1.trans (subalgebra_le_of_mem_spec hRC)) (hP x) R'
    have h2 := hK.kspan (P x).τ hkR' hgen f hf
    intro d
    exact (hIc.span (R := R') (I := Desingularization.LogRegularModels.spanIn R' (imageSet ρ (φ R)))).2.2.1 (Submodule.subset_span (h2 d))
  · intro x
    obtain ⟨-, -, ⟨t₀, ht₀, eT⟩, -⟩ := hP x
    show (P x).T = 0 ∨ ∀ R' ∈ Desingularization.LogRegularModels.spec (Ā x), (P x).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R'
    rw [eT]
    by_cases h0 : ρ t₀ = 0
    · exact Or.inl h0
    right
    intro R' hR'
    obtain ⟨hR'', R, hRC, hBel⟩ := ((hChx x).2.2 R').1 hR'
    have hMemCarrier : R' ∈ F'.X := hX ▸ hR''
    rw [monomials_congr (hId.pull_self F'.var F'.idl hMemCarrier), monomials_congr (hπ R' hMemCarrier)]
    exact hMR A L 𝔰 G Y ξ φ K' ρ h hρ R' hR'' R hBel t₀
      (hRM A L 𝔰 G Y ξ φ K' ρ h hρ R' R hBel m hm x.1.1 ((hC _ _).2.1.trans (subalgebra_le_of_mem_spec hRC)) t₀ ht₀) h0
end

end Desingularization.SemistableReduction.LevelIdeals
