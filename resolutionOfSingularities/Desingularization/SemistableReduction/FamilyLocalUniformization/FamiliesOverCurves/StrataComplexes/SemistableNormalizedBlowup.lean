import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.StrataComplexes.StrataComplex
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionOfLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.FrameSpreadingOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EventualIdealForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealLevelOn
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealLevelForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizedBlowupSpreadsOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FrameSpreading
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizedBlowupLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.ToroidalReductionRefinement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.LogCoordinateCorrespondence
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem existsComponentFunctionFieldForms : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsComponentFunctionFieldForms.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsComponentFunctionFieldForms_of_regularEverywhere (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.genericFiberRegularEverywhere_of_regularAtClosed Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.genericFiberDecompositionRegularAtClosed) Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logCoordinateCorrespondence Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_integralModels_of_components

theorem existsSemistableBlowupOfIntegral : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSemistableBlowupOfIntegral.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsSemistableBlowupOfIntegral_of_normalization Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsFiniteNormalization Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsIdealSheafOfCoherentIdeal Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsBlowupRealizingNormalizedBlowup Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strictlySemistableOfSemistableStalks Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseFunctionCompatible Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupOfCoherentIdealIsVariety

def HasSemistableNormalizedBlowupAtLevels {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {h : ℕ} (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) : Prop :=
  ∃ 𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i),
    (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
    (∀ i, Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L i) (V i) ∧ Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn (L i) (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
    ∀ i, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i), Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver (L i) R ∧ Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt (L i).formUniformizer ((L i).comapSubalgebra R)

theorem hasSemistableNormalizedBlowupAtLevels_of_isStrataComplex (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (rft : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE)
    (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (hF : ∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i))
    (hG : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R)
    (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (hL2 : ∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀)
    (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
    (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
    (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
    (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
    (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ))
    (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (c : ℕ)
    (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
    (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω) (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (hRam : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableNormalizedBlowupAtLevels g K V L := by
  obtain ⟨k, 𝔨, hk, hI, hJ⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsCoherentMonomialIdeal p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L hL2 hS hO hRam
  have hC := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupSemistable p kk g rft h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI
    (fun i => ⟨(hJ i).1, (hJ i).2.1⟩)
  exact ⟨𝔨, fun i => ⟨(hJ i).1, (hJ i).2.1, (hC i).1⟩, fun i => ⟨(hJ i).2.2.2.2.1, (hJ i).2.2.2.2.2, (hC i).2.1⟩,
    fun i => (hC i).2.2⟩

private theorem coe_eq_span_one {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    (R : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {(1 : K)} := by
  ext x
  constructor
  · intro hx
    have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro hx
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_subset_of_subset R _ (by simpa using R.one_mem) hx

theorem hasSemistableNormalizedBlowupAtLevels_of_not_isVertical {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i))
    (hG : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) (hnv : ∀ i, ∀ R ∈ V i, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (hL : ∀ i, Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L i) (V i)) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableNormalizedBlowupAtLevels g K V L := by
  have hnbl : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (fun R => (R : Set (K i))) = V i := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_unitIdeal_eq_self_of_hasLogCoordinates (V i) (hV i) (hG i)
  refine ⟨fun i R => (R : Set (K i)), fun i => ⟨?_, ?_, ?_⟩, fun i => ⟨hL i, ?_, ?_⟩, ?_⟩
  · intro A _ _
    exact ⟨{1}, Set.finite_singleton _, by simpa using A.one_mem, ⟨1, rfl, one_ne_zero⟩, fun R _ => coe_eq_span_one R⟩
  · intro R _ z hz
    have hzR : z ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_subset_of_subset R _ (by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem g R) hz
    exact ⟨hzR, 1, by rw [pow_one]; exact Submodule.subset_span hzR⟩
  · rw [hnbl i]; exact hV i
  · intro A _ _ _
    refine ⟨{1}, Set.finite_singleton _, by simpa using ((L i).comapSubalgebra A).one_mem, fun R _ => ?_⟩
    rw [Set.image_singleton, map_one]; exact coe_eq_span_one R
  · rw [hnbl i]; exact hL i
  · intro i R hR hv
    rw [hnbl i] at hR
    exact absurd hv (hnv i R hR)

theorem semistableOver_of_hasSemistableNormalizedBlowupAtLevels (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k)
    (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i))
    (I : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)) (hI : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (X i) (I i))
    (hIc : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (X i) (I i) (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i))) (hIv : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i)))
    (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (hKs : ∀ i, (∃ s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut (L i) (X i), s.IsLogRegularOffSpecialFiber) ∧ Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn (L i) (X i) (I i))
    (hRef : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableNormalizedBlowupAtLevels g K (fun i => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i)) L)
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb)
    (hD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ComponentFunctionFieldCorrespondence g f O' j h K X L) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStrictlySemistableBlowup O' f := by
  obtain ⟨𝔨, h𝔨, hlv, hss⟩ := hRef
  choose s hs using fun i => (hKs i).1
  choose 𝔰 N h𝔰 hN hpt using fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ideal_normalizedBlowup_isUnitIn_or_isVertical Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealLevelFormExists Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupSpreadsOutOfSpaceIsOfLevel p k g (K i) (X i) (I i) (𝔨 i) (L i) (s i) (hs i) (hV i) (hI i) (hIc i)
    (hKs i).2 (hIv i) (hlv i).1 (h𝔨 i).1 (h𝔨 i).2.1 (hlv i).2.1 (hlv i).2.2
  have hSS : ∀ i, ∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup (s i).𝒳 (𝔰 i), Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt (L i).formUniformizer S := by
    intro i S hS
    rcases hpt i S hS with ⟨hS𝒳, hU⟩ | ⟨R, hR, hv, rfl⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableOfHorizontalLogCoordinates k g (K i) (L i) S hU (hs i S hS𝒳 hU)
    · exact (hss i R hR hv).2
  obtain ⟨hno, q, hint, M, hq, heft, hkc, -, ⟨ϖ', hϖ, hϖi⟩, hmeet, hnor, hpts⟩ := hD
  have hne : ∀ i, (L i).formUniformizer ≠ 0 := fun i h0 => (L i).ne (by
    have h1 : (L i).incl (L i).formUniformizer = algebraMap g.Eb (K i) (L i).ϖ := ((L i).base (L i).ϖ (L i).mem).choose_spec
    rw [h0, map_zero] at h1
    exact (map_eq_zero (algebraMap g.Eb (K i))).1 h1.symm)
  have key := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.existsSemistableBlowupOfIntegral p k O' ((algebraMap O O').comp (algebraMap k O)) (q i).subscheme ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (L i).formField (M i) (L i).formUniformizer (s i).𝒳 (𝔰 i) (N i)
      ((⨅ (l : Fin h) (_ : l ≠ i), q l).comap (q i).subschemeι) heft (hkc i) (s i).var (h𝔰 i) (hN i _ le_rfl) (hSS i)
      (fun T hT => by obtain ⟨R, hRX, rfl⟩ := hpts i T hT; exact (s i).sub R hRX) ⟨ϖ', hϖ, hϖi i⟩ (hne i) (hnor i) (hmeet i)
  choose b W π hb1 hb2 hb3 hb4 using key
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.globalSemistableBlowup_of_componentwise O O' X₀ f ⟨hno, h, q, b, W, π, hq, hb1, hb2, hb3, hb4⟩

theorem semistableReductionAtLargeLevels : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableReductionAtLargeLevels.{u} := by
  intro p _ k _ _ _ O _ _ _ _ g ι hft hg rft gm X₀ f _ _ _ _ hsm
  obtain ⟨h, K, iF, iA, X, L₁, hF, hV, hh, hD⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.existsComponentFunctionFieldForms p k O g ι hft hg rft X₀ f hsm
  choose I hI hIc hIv hIg using fun i => gm (K i) (X i) (hF i) (hV i) (hh i)
  choose Lk hL₁k hLk using fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.varietyAndIdealDescend_of_frameSpreadsOut Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallyFrameSpreadsOut Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallyExistsIdealForm Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealLevelOn_of_levelForm p k g rft (K i) (X i) (I i) (hF i) (hV i)
    (hh i) (hI i) (hIc i) (L₁ i)
  obtain ⟨La₀, La, hLka, hLa0, hLev⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsCommonLevel p k g h K (fun i => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i)) hF hIv hIg Lk
  refine ⟨La₀, fun L₂₀ hle => ?_⟩
  choose L₂ hL2 hLa2 using fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.exists_le_functionFieldForm_of_subfield_le (La i) L₂₀ (by
    have : (La i).E = La₀.E := by rw [← hLa0 i]
    rw [this]; exact hle)
  have hLev2 : ∀ i, Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L₂ i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i)) ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i), Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel (L₂ i) R :=
    fun i => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.spaceIsOfLevel_mono (hLa2 i) (hLev i).1, fun R hR hv => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.hasLogCoordinatesAtLevel_mono (hLa2 i) ((hLev i).2 R hR hv)⟩
  have fin : ∀ (c : ℕ), 1 ≤ c → ∀ L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g, L₀.ϖ ^ c = L₂₀.ϖ → L₀.E = L₂₀.E ⊔ IntermediateField.adjoin k {L₀.ϖ} →
      ∃ L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L ∧
        (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableNormalizedBlowupAtLevels g K (fun i => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i)) L →
          ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
            Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsValuationRingOfDiscretelyValuedSubfield g ι L₀ O' j → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStrictlySemistableBlowup O' f) := by
    intro c hc L₀ hpow hE
    choose L h1 h2 h3 using fun i => Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_functionFieldForm_of_pow_eq_uniformizer (L₂ i) L₀ c hc (by rw [hpow, ← hL2 i]) (by rw [hE, ← hL2 i])
    refine ⟨L, ⟨h2, h1, hpow, hE, h3⟩, fun hRef O' _ _ _ _ j hj => ?_⟩
    have hkL : ∀ i, Lk i ≤ L i := fun i => le_trans (hLka i) (le_trans (hLa2 i) (h2 i))
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.semistableOver_of_hasSemistableNormalizedBlowupAtLevels p k O g X₀ f h K X hV I hI hIc hIv L (fun i => hLk i (L i) (hkL i)) hRef O' j
      (hD L₀ L (fun i => le_trans (hL₁k i) (hkL i)) h1 O' j hj)
  by_cases hv : ∃ i, ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i), Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · obtain ⟨n, r, Vc, ℓ, le, gm', cellAt, idx, ev, hS⟩ :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.exists_isStrataComplex p k g h K (fun i => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i)) hF hIv hv L₂ hLev2
    refine ⟨n, r, Vc, ℓ, le, gm', hS.1, fun c T ω hO L₀ hpow hE O' _ _ _ _ j hj => ?_⟩
    obtain ⟨L, hRam, hfin⟩ := fin c hO.1 L₀ hpow hE
    exact hfin (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.hasSemistableNormalizedBlowupAtLevels_of_isStrataComplex p k g rft h K _ hF hIv hIg L₂₀ L₂ hL2 n r Vc ℓ le gm' cellAt idx ev hS c T ω hO L₀ L hRam) O' j hj
  · refine ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j _ => j.elim0, fun j _ => j.elim0,
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0⟩, fun c T ω hO L₀ hpow hE O' _ _ _ _ j hj => ?_⟩
    obtain ⟨L, hRam, hfin⟩ := fin c hO.1 L₀ hpow hE
    exact hfin (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.hasSemistableNormalizedBlowupAtLevels_of_not_isVertical g h K _ hIv hIg (fun i R hR hvR => hv ⟨i, R, hR, hvR⟩) L
      (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.spaceIsOfLevel_mono (hRam.1 i) (hLev2 i).1)) O' j hj

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
