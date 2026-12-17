import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.VerticalResolutionFromStability
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.InducedSeries
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueMap
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'}

theorem mem_imageSubalgebra {R : Subalgebra L.valuation.integer L.FormField} (f : ξ) (hf : (f : L.FormField) ∈ R) : ρ f ∈ imageSubalgebra ρ R :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

theorem imageSubalgebra_mono {R R₁ : Subalgebra L.valuation.integer L.FormField} (h : R ≤ R₁) : imageSubalgebra ρ R ≤ imageSubalgebra ρ R₁ :=
  Algebra.adjoin_mono fun _ ⟨f, hf, e⟩ => ⟨f, h hf, e⟩

theorem imageSet_mono {S T : Set L.FormField} (h : S ⊆ T) : imageSet ρ S ⊆ imageSet ρ T := fun _ ⟨f, hf, e⟩ => ⟨f, h hf, e⟩

theorem map_mem_span_imageSet {R : Subalgebra L.valuation.integer L.FormField} {R' : Subalgebra kk K'} (hRξ : R ≤ ξ) (hRR' : imageSubalgebra ρ R ≤ R') {S : Set L.FormField} (hS : S ⊆ R)
    {x : L.FormField} (hx : x ∈ Submodule.span R S) : ∃ hx' : x ∈ ξ, ρ ⟨x, hx'⟩ ∈ Submodule.span R' (imageSet ρ S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hRξ (hS hx), Submodule.subset_span ⟨⟨x, hRξ (hS hx)⟩, hx, rfl⟩⟩
  | zero => exact ⟨ξ.zero_mem, by
      have : (⟨0, ξ.zero_mem⟩ : ξ) = 0 := rfl
      rw [this, map_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨ξ.add_mem hx1 hy1, ?_⟩
    have : (⟨x + y, ξ.add_mem hx1 hy1⟩ : ξ) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
    rw [this, RingHom.map_add]
    exact Submodule.add_mem _ hx2 hy2
  | smul a x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    have ha : (a : L.FormField) ∈ ξ := hRξ a.2
    refine ⟨ξ.mul_mem ha hx1, ?_⟩
    have : (⟨a • x, ξ.mul_mem ha hx1⟩ : ξ) = ⟨(a : L.FormField), ha⟩ * ⟨x, hx1⟩ := rfl
    rw [this, map_mul]
    exact Submodule.smul_mem _ (⟨_, hRR' (mem_imageSubalgebra (ρ := ρ) ⟨(a : L.FormField), ha⟩ a.2)⟩ : R') hx2

theorem spanIn_imageSet_span_eq {R : Subalgebra L.valuation.integer L.FormField} {R' : Subalgebra kk K'} (hRξ : R ≤ ξ) (hRR' : imageSubalgebra ρ R ≤ R') {S : Set L.FormField} (hS : S ⊆ R) :
    Desingularization.LogRegularModels.spanIn R' (imageSet ρ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S)) = Desingularization.LogRegularModels.spanIn R' (imageSet ρ S) := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 ?_
    rintro z ⟨f, hf, rfl⟩
    exact (map_mem_span_imageSet hRξ hRR' hS hf).2
  · exact Submodule.span_mono (imageSet_mono Submodule.subset_span)

variable {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}

theorem residueIdeal_eq_spanIn_imageSet {R' : Subalgebra kk K'} {R : Subalgebra L.valuation.integer L.FormField} (huq : ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R) (hb : LiesOverLevelPoint Y ρ R' R)
    (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : residueIdeal Y ρ J R' = Desingularization.LogRegularModels.spanIn R' (imageSet ρ (J R)) := by
  have : {z | ∃ R, LiesOverLevelPoint Y ρ R' R ∧ z ∈ imageSet ρ (J R)} = imageSet ρ (J R) := by
    ext z
    constructor
    · rintro ⟨R₂, h2, hz⟩
      rwa [huq R₂ h2] at hz
    · exact fun hz => ⟨R, hb, hz⟩
  unfold residueIdeal
  rw [this]

theorem ne_zero_iff_isUnitIn (hρ : IsResidueMap L ξ ρ) (f : ξ) : ρ f ≠ 0 ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (f : L.FormField) := by
  rw [Ne, hρ.ker f]
  constructor
  · intro h
    by_contra hn
    exact h ⟨f.2, hn⟩
  · exact fun h hn => hn.2 h

theorem hasCoeffsIn_span_imageSet_expand {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hind : InducesReducedPresentation ρ p p') {I : Set L.FormField} (hI : I ⊆ ξ) (hk : PresentationPreserves L p I)
    (R' : Subalgebra kk K') : ∀ z ∈ imageSet ρ I, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.LogRegularModels.spanIn R' (imageSet ρ I)) (p'.τ z) := by
  rintro z ⟨f, hf, rfl⟩ d
  have hι : Function.Injective (subalgebraToField L ξ) := fun a b hab => Subtype.ext (L.incl.injective hab)
  obtain ⟨c, hc, e⟩ := Desingularization.SemistableReduction.LevelIdeals.IsInducedPresentation.coeff_expand_mem_map hι ((induces_iff_induces_comp_inclusion ρ p p').1 hind) {c : ξ | (c : L.FormField) ∈ I} f (fun d => by
    obtain ⟨c, hc, e⟩ := hk f hf d
    exact ⟨⟨c, hI hc⟩, hc, e⟩) d
  rw [e]
  exact Submodule.subset_span ⟨c, hc, rfl⟩
end

theorem residueIdealStableOfStrictlyStable_of_residueChartSpec [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hRC : ResidueChartSpec g) :
    ResidueIdealStableOfStrictlyStable g := by
  intro A L 𝔰 G Y ξ φ σ K' _ _ ρ F' c' h hσI hσP hσS hφσ hρ hres
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have aV := ChartAxioms.normalVarietyProperties kk
  have aI := ChartAxioms.idealSheafAxioms kk
  have aIc := ChartAxioms.integralClosureAxioms kk
  have aT := ChartAxioms.hasTorusPresentations kk
  have aK := ChartAxioms.coeffPreservationProperties kk
  have lB := hBL L.toDiscreteSubfieldOver
  have lI := hIL L.toDiscreteSubfieldOver
  obtain ⟨huq, hch⟩ := hRC A L 𝔰 G Y ξ φ K' ρ h hρ
  have hYY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y Y := ⟨subset_rfl, h.op.2⟩
  have hloc' : ∀ R' ∈ F'.X, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := fun R' hR' => Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isLocalSubalgebra_of_mem aB aV F'.var hR'
  have hbel : ∀ R' ∈ F'.X, ∃ R, LiesOverLevelPoint Y ρ R' R := by
    intro R' hR'
    rw [hres.X_eq] at hR'
    obtain ⟨R, hb, -⟩ := hR'
    exact ⟨R, hb⟩
  have hform : ∀ J R' R, R' ∈ F'.X → LiesOverLevelPoint Y ρ R' R → residueIdeal Y ρ J R' = Desingularization.LogRegularModels.spanIn R' (imageSet ρ (J R)) :=
    fun J R' R hR' hb => residueIdeal_eq_spanIn_imageSet (fun R₂ h2 => huq R' R₂ R (hloc' R' hR') h2 hb) hb J
  have hsub : ∀ R ∈ Y, σ R ⊆ R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (σ R) = σ R := fun R hR =>
    let h := lI.at_pt hYY hσI hR
    ⟨h.1, h.2.1⟩
  have hξloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ := by
    obtain ⟨A₀, -, hA₀, -⟩ := h.op.2 ξ h.memY
    exact (lB.spec_iff.1 hA₀).1
  have hIdl : Desingularization.LogRegularModels.IsCoherentIdeal F'.X (residueIdeal Y ρ σ) := by
    apply aI.loc
    intro R' hR'
    have hR'r : R' ∈ normalizedResidueSpace Y ρ := hres.X_eq ▸ hR'
    obtain ⟨R, hb, -⟩ := id hR'r
    obtain ⟨O, hO, hRO, hOY⟩ := h.op.2 R hb.1
    have hOR : O ≤ R := (lB.spec_iff.1 hRO).2.1
    obtain ⟨hOξ, hNch, hNiff⟩ := hch O hO hOY (hOR.trans hb.2.1)
    obtain ⟨S, -, hSO, -, hSgen⟩ := hσI O hO hOY
    refine ⟨_, imageSet ρ S, hNch, (hNiff R').2 ⟨hR'r, R, hRO, hb⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro z ⟨f, hf, rfl⟩
      exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _ (mem_imageSubalgebra f (hSO hf))
    · intro R'' hR''
      obtain ⟨hX'', R₂, hR₂O, hb₂⟩ := (hNiff R'').1 hR''
      rw [hform σ R'' R₂ (hres.X_eq ▸ hX'') hb₂, hSgen R₂ hR₂O]
      exact spanIn_imageSet_span_eq hb₂.2.1 hb₂.2.2.1 (hSO.trans (lB.spec_iff.1 hR₂O).2.1)
    · by_contra hall
      push Not at hall
      have hSn : S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
        intro s hs
        have hsξ : s ∈ ξ := hOξ.1 (hSO hs)
        exact (hρ.ker ⟨s, hsξ⟩).1 (hall _ ⟨⟨s, hsξ⟩, hs, rfl⟩)
      have h1 : (1 : L.FormField) ∈ σ ξ := hφσ ξ h.memY h.unit
      rw [hSgen ξ (lB.spec_iff.2 ⟨hξloc, hOξ⟩)] at h1
      have h2 : (1 : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) := Submodule.span_mono hSn h1
      rw [lB.nonU_add hξloc] at h2
      exact h2.2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩
  have hInv : F'.G.IsInvariantIdeal F'.X (residueIdeal Y ρ σ) := by
    refine (aT.invIdl_iff c'.isTor F'.inv hIdl).2 fun R' hR' => ?_
    obtain ⟨R, hb⟩ := hbel R' hR'
    rw [hform σ R' R hR' hb]
    intro f hf
    exact aK.kspan c'.tor.τ (aT.keeps_sp c'.isTor F'.inv R' hR')
      (hasCoeffsIn_span_imageSet_expand hres.tor ((hsub R hb.1).1.trans hb.2.1) (hσS R hb.1 _ (Or.inl rfl)) R') f hf
  have hCos : Desingularization.LogRegularModels.IsCosupportedIn F'.X (residueIdeal Y ρ σ) (Desingularization.LogRegularModels.pullback F'.X F'.π) := by
    intro R' hR'
    rw [aI.pull_self F'.var F'.idl hR', hres.π_eq R' hR']
    obtain ⟨R, hb⟩ := hbel R' hR'
    have hle : residueIdeal Y ρ φ R' ⊆ residueIdeal Y ρ σ R' := by
      rw [hform φ R' R hR' hb, hform σ R' R hR' hb]
      exact Submodule.span_mono (imageSet_mono (hφσ R hb.1))
    have hin := (aI.at_pt (Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isOpenSubspace_self aV F'.var) hIdl hR').1
    intro f hf
    exact ⟨hin (hle hf), 1, by rw [pow_one]; exact Submodule.subset_span (hle hf)⟩
  have hFam : ∀ m' ∈ c'.M, m'.IsStable F'.X (residueIdeal Y ρ σ) := by
    intro m' hm' R' hR' p' hp' f hf d
    obtain ⟨R, p, hb, hp, hind⟩ := hres.up R' hR' m' hm' p' hp'
    have hkR' := Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.preservesCoeffs_of_mem_presentationsAt aB aV aK F'.var m' hR' hp'
    rw [hform σ R' R hR' hb] at hf ⊢
    rw [aIc.span.2.1]
    exact aIc.span.2.2.1 (aK.kspan p'.τ hkR' (hasCoeffsIn_span_imageSet_expand hind ((hsub R hb.1).1.trans hb.2.1) (hσS R hb.1 p hp) R') f hf d)
  refine ⟨⟨⟨hIdl, hInv, hCos⟩, hFam⟩, fun R' hR' => ?_⟩
  obtain ⟨R, hb⟩ := hbel R' hR'
  obtain ⟨s, hs⟩ := hσP R hb.1
  have hsR : s ∈ R := (hsub R hb.1).1 (by rw [hs]; exact Submodule.subset_span rfl)
  refine ⟨ρ ⟨s, hb.2.1 hsR⟩, ?_⟩
  rw [hform σ R' R hR' hb, hs, spanIn_imageSet_span_eq hb.2.1 hb.2.2.1 (Set.singleton_subset_iff.2 hsR)]
  congr 1
  ext z
  constructor
  · rintro ⟨f, hf, rfl⟩
    have : f = ⟨s, hb.2.1 hsR⟩ := Subtype.ext hf
    rw [this]; rfl
  · rintro rfl
    exact ⟨⟨s, hb.2.1 hsR⟩, rfl, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
