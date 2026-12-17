import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LogSubmersiveLevelCoordinates
import Desingularization.SemistableReduction.LevelModels.StableIdeals.UnitMinorOfLogSubmersive
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFrameExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodIndependentOfUniformizer
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CommonLevelStrata
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizedBlowupLevel
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_forall_mem_range_embedding_of_finset (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (s : Finset K) : ∃ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ s, x ∈ Set.range L'.incl := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, by simp⟩
  | insert x s _ ih =>
    obtain ⟨L₁, h1, h2⟩ := ih
    obtain ⟨L₂, h3, y, hy⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g K).2.1 L₁ x
    refine ⟨L₂, h1.trans h3, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨y, hy⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h3 (h2 z hz)

theorem exists_le_forall_mem_of_finset_carrier (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (s : Finset g.Eb) : ∃ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ s, x ∈ L'.E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, by simp⟩
  | insert x s _ ih =>
    obtain ⟨L₁, h1, h2⟩ := ih
    obtain ⟨L₂, h3, hy⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g K).2.2 L₁ x
    refine ⟨L₂, h1.trans h3, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hy
    · exact (show (L₁.E, L₁.incl.fieldRange) ≤ (L₂.E, L₂.incl.fieldRange) from h3).1 (h2 z hz)

theorem mem_of_le_of_mem {L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (h : L ≤ L') {x : g.Eb} (hx : x ∈ L.E) : x ∈ L'.E :=
  (show (L.E, L.incl.fieldRange) ≤ (L'.E, L'.incl.fieldRange) from h).1 hx

theorem exists_le_logCoordinates_mem_range_embedding (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} {πR : Set K} (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) :
    ∃ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' ∧ (∀ i, (c.e i : K) ∈ Set.range L'.incl) ∧ (∀ i, c.y i ∈ Set.range L'.incl) ∧
      (∀ i, c.W i ∈ Set.range L'.incl) ∧ ∀ v i, (c.t v i : g.Eb) ∈ L'.E := by
  classical
  obtain ⟨L₁, h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_forall_mem_range_embedding_of_finset L (Finset.univ.image (fun i => (c.e i : K)) ∪ Finset.univ.image c.y ∪ Finset.univ.image c.W)
  obtain ⟨L₂, h3, h4⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_forall_mem_of_finset_carrier L₁ (Finset.univ.image fun x : Fin c.m × Fin c.r => (c.t x.1 x.2 : g.Eb))
  refine ⟨L₂, h1.trans h3, fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h3 (h2 _ ?_), fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h3 (h2 _ ?_),
    fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h3 (h2 _ ?_), fun v i => h4 _ (Finset.mem_image.2 ⟨(v, i), Finset.mem_univ _, rfl⟩)⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)

theorem formUniformizer_mem_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.formUniformizer ∈ L.comapSubalgebra R := by
  show L.incl L.formUniformizer ∈ R
  rw [L.embedding_formUniformizer_eq_algebraMap_carrier_uniformizer]
  exact R.algebraMap_mem (⟨L.ϖ, L.lt.le⟩ : g.vE.integer)

theorem exists_isUnit_minor_of_levelCoordinates (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L' R) (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L'.comapSubalgebra R))
    {t q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {t' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L'.formField} (ht : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L' t t') (hq : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L' q q')
    (hkt : t'.IsDefinedOver (L'.comapSubalgebra R)) (hkq : q'.IsDefinedOver (L'.comapSubalgebra R)) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLogSubmersiveInLevelCoords L' R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]))
    (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)) (he : ∀ i, (c.e i : K) ∈ Set.range L'.incl) (hy : ∀ i, c.y i ∈ Set.range L'.incl)
    (hW : ∀ i, c.W i ∈ Set.range L'.incl) (hE : ∀ v i, (c.t v i : g.Eb) ∈ L'.E) :
    ∃ a : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).σ,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
        (Sum.elim (fun i => C ((c.e i : K)⁻¹) * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).τ (c.e i))
          (Sum.elim (fun i => (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).τ (c.y i)) (fun i => (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).τ (c.W i))) i))) := by
  have hEl := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hCoeffSpan := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.coeffSpanProperties kk p 0 hEl
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isRelativelyLogSubmersive_of_isLogSubmersiveInLevelCoords p L' R hF hV hP ht hq h
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L'.toDiscretelyValuedSubfield c.t hE
  choose ys hys using hy
  choose Ws hWs using hW
  have hpm := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_comapSubalgebra L' R
  have hπR : L'.uniformizerIdeal (L'.comapSubalgebra R) ⊆ (L'.comapSubalgebra R : Set L'.formField) := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.mem_spanIn_singleton_iff.1 hf
    exact (L'.comapSubalgebra R).mul_mem hr hpm
  have hne : ∃ f ∈ L'.uniformizerIdeal (L'.comapSubalgebra R), f ≠ 0 :=
    ⟨L'.formUniformizer, Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul _).symm⟩, L'.formUniformizer_ne_zero_of_form⟩
  have hkw : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs (Desingularization.SemistableReduction.BallPresentations.composeList [t', q']).τ (L'.comapSubalgebra R : Set L'.formField) := hCoeffSpan.word_keeps _ (L'.comapSubalgebra R).zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt, hkq])
  have hbd : ∀ f ∈ L'.uniformizerIdeal (L'.comapSubalgebra R), Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.LogRegularModels.radical (L'.comapSubalgebra R) (L'.uniformizerIdeal (L'.comapSubalgebra R))) ((Desingularization.SemistableReduction.BallPresentations.composeList [t', q']).τ f) := by
    intro f hf d
    obtain ⟨r, hr, rfl⟩ := Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.mem_spanIn_singleton_iff.1 hf
    obtain ⟨τw, hτw, -⟩ := hCoeffSpan.word_hom [t', q']
    rw [← hτw, map_mul, hτw, hτw, Desingularization.SemistableReduction.LevelSubrings.UnitDeterminants.word_pair_expand_eq_C t' q' L'.formUniformizer (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.expand_formUniformizer_eq_C ht) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.expand_formUniformizer_eq_C hq), mul_comm, coeff_C_mul, mul_comm]
    exact Desingularization.SemistableReduction.LevelSubrings.UnitDeterminants.subset_rad hπR (Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.mem_spanIn_singleton_iff.2 ⟨_, hkw r hr d, rfl⟩)
  obtain ⟨a', ha'⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_isUnit_minor_of_isRelativelyLogSubmersive hCoeffSpan (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.logSubmersiveTaylorSubstitution kk p 0 hEl) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.existsUniqueTaylorMapAtPoint kk p 0 hEl)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.taylorMapUniqueUpToReparametrization kk p 0 hEl) L'.uniformizerIdeal L'.formUniformizer (L'.comapSubalgebra R) t' q' hpt hπR hne (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.expand_formUniformizer_eq_C ht) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.expand_formUniformizer_eq_C hq) hkt hkq hbd h1
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p L' R hF hV hP c he ys hys Ws hWs τ hτ) (Fin.last c.r) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_last L' c.e he)
  refine ⟨fun l => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.wordVariablesEquiv ht hq (a' ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rowsExceptLastEquiv c.r c.c c.d).symm l)), ?_⟩
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_det_logJacobianMinor_eq L' c he ys hys Ws hWs ht hq]
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra
  simp only [Equiv.symm_apply_apply]
  exact ha'
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem pull_frameBoundary_eq (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {R : Subalgebra g.vE.integer A.K} (hR : R ∈ A.F.X) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g A.K R := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R', hR', hd, hf⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.boundaryIdeal_eq_uniformizerIdeal A R' hR'] at hf
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact Submodule.mem_span_singleton.2 ⟨⟨r.1, hd.1 r.2⟩, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, ?_⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.boundaryIdeal_eq_uniformizerIdeal A R hR]
    exact Submodule.subset_span rfl

theorem eventuallyLogSmoothOfUnitRadius_of_isAlgClosed (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLA : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonLevel.{u}) (hGV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusIsVariety g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLogSubmersiveOfUnitRadius g := by
  intro A hne
  obtain ⟨hF, -, hvar⟩ := hGV A
  obtain ⟨-, L₂, -, -, hL₂⟩ := hLA p kk g 1 (fun _ => A.K) (fun _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) (fun _ => hF) (fun _ => hvar)
    (fun _ R hR => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodIndependentOfUniformizer g A R hR.1).1 hR.2) (fun _ => hne.some)
  have hGL : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R := by
    refine ⟨L₂ 0, fun L hL R hR hv => ?_⟩
    obtain ⟨C, h1, h2, h3, h4⟩ := (hL₂ 0).2 R hR hv
    exact ⟨C, fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le hL (h1 a), fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le hL (h2 a), fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le hL (h3 a),
      fun s a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_le_of_mem hL (h4 s a)⟩
  obtain ⟨L₀, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g A.K).1 hGL (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallySpreadingOutExists.{u} kk g A.K A.F.X A.F.var hne)
  refine ⟨L₀, fun L hL m hm R hR hv hP q hq hT hpt hpq hkt hkq => ?_⟩
  have hu := A.c.unit m hm R hR q hq hT
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogSubmersive at hu
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pull_frameBoundary_eq A hR] at hu
  obtain ⟨C, a, hdet⟩ := hu
  have hgood : R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A := ⟨hR, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodIndependentOfUniformizer g A R hR).2 ⟨C⟩⟩
  obtain ⟨C', he', hy', hW', hE'⟩ := (h L hL).1 R hgood hv
  obtain ⟨L', hLL', he, hy, hW, hE⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_logCoordinates_mem_range_embedding L C
  obtain ⟨sp⟩ := (h L' (hL.trans hLL')).2
  have hP' : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L' R := sp.lev R hR hv
  have hpt' : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L'.comapSubalgebra R) := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem sp.var (sp.sub R hR)
  obtain ⟨t', ht'⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.moveIsOfLevel_exists kk g A.K L' A.c.tor ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.moveIsOfLevel_exists kk g A.K L A.c.tor hpt).1 L' hLL')).2
  obtain ⟨q', hq'⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.moveIsOfLevel_exists kk g A.K L' q ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.moveIsOfLevel_exists kk g A.K L q hpq).1 L' hLL')).2
  have hkt' := (Desingularization.SemistableReduction.LevelSubrings.presentationEquivIffLevelForm kk g A.K L' A.c.tor t' R ht' (Or.inr ⟨hv, hP'⟩)).1 hkt
  have hkq' := (Desingularization.SemistableReduction.LevelSubrings.presentationEquivIffLevelForm kk g A.K L' q q' R hq' (Or.inr ⟨hv, hP'⟩)).1 hkq
  obtain ⟨a', ha'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isUnit_minor_of_levelCoordinates p L' R hF hv hP' hpt' ht' hq' hkt' hkq' ⟨C, a, he, hy, hW, hE, hdet⟩ C'
    (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le hLL' (he' i)) (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le hLL' (hy' i)) (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le hLL' (hW' i))
    (fun v i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_le_of_mem hLL' (hE' v i))
  exact ⟨C', a', he', hy', hW', hE', ha'⟩

theorem relativeUnitAtVerticalPoints_of_isAlgClosed (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLA : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonLevel.{u}) (hGV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusIsVariety g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RelativeUnitAtVerticalPoints g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.relativeUnitAtVerticalPoints_of_eventuallyLogSubmersive p (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallyLogSmoothOfUnitRadius_of_isAlgClosed p hLA hGV)
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
