import Foliation.AllRanks.Global.LocalGoodness.KummerChartAway

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def GoodStarIndepOfTrivialisation (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (A : Subalgebra k K)
    (h h' : Fin La.length → K), IsFrameList ff V La → IsTrivializedAffine V La A h → IsTrivializedAffine V La A h' →
    InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La h') (piGens K X π A) →
    InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La h) (piGens K X π A)

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem free_of_submodule_eq {C : Subalgebra k E} {T T' : Submodule C (Derivation k C C)} (h : T = T') :
    Module.Free C T → Module.Free C T' := by
  subst h; exact id

theorem finrank_of_submodule_eq {C : Subalgebra k E} {T T' : Submodule C (Derivation k C C)} (h : T = T') :
    Module.finrank C T = Module.finrank C T' := by
  subst h; rfl

theorem latticesInValuationSpans_congr {C : Subalgebra k E} {P P' : Set E} (h : spanIn C P = spanIn C P')
    (hg : InvariantIdeals.LatticesInValuationSpans K F C P) : InvariantIdeals.LatticesInValuationSpans K F C P' := by
  have hT := tsharp_congr (K := K) (F := F) h
  intro μ hμ
  have hPsub : P ⊆ spanIn C P' := by
    rw [← h]; exact fun x hx => Submodule.subset_span hx
  have := hg μ (isDivisorialCenteredOver_of_span hPsub hμ)
  show InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆
    InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C (InvariantIdeals.foliationLogDerivations K F C P'))
  rw [← hT]; exact this

theorem isGood_congr {C : Subalgebra k E} {P P' : Set E} (h : spanIn C P = spanIn C P')
    (hg : InvariantIdeals.IsFoliationGood K F C P) : InvariantIdeals.IsFoliationGood K F C P' := by
  have hT := tsharp_congr (K := K) (F := F) h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hg
  exact ⟨⟨free_of_submodule_eq hT h1, finite_of_submodule_eq hT h2, by rw [← finrank_of_submodule_eq hT]; exact h3⟩, latticesInValuationSpans_congr h h4⟩

theorem isFoliationGoodProjective_of_isGood {C : Subalgebra k E} {P : Set E} (hg : InvariantIdeals.IsFoliationGood K F C P) :
    InvariantIdeals.IsFoliationGoodProjective K F C P := by
  obtain ⟨⟨h1, h2, -⟩, h4⟩ := hg
  haveI := h1
  exact ⟨Module.Projective.of_free, h2, h4⟩

theorem isTrivializedAffine_away [Desingularization.PerfectBaseField k] {V : Model k K} {La : DivisorList k K} {A : Subalgebra k K}
    {h : Fin La.length → K} (hAh : IsTrivializedAffine V La A h) {f : K} (hf : f ∈ A) (hf0 : f ≠ 0) :
    IsTrivializedAffine V La (Desingularization.SemistableReduction.BirationalAlgebra.away A f) h :=
  isTrivializedAffine_away_of_subset hAh hf hf0 ((spec_away_le hAh.1 hf hf0).trans hAh.2.1)
    fun a R' hR' => (hAh.2.2 a).2 R' (spec_away_le hAh.1 hf hf0 hR')

theorem isGoodProjectiveAdmissibleCover_frameKummerChart_away (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) (hS : FoliationSetting K F X π)
    (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K} {A : Subalgebra k K} {h : Fin La.length → K}
    (hL : IsFrameList ff V La) (hAh : IsTrivializedAffine V La A h)
    (hG : InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La h) (piGens K X π A)) {f : K} (hfA : f ∈ A) (hf0 : f ≠ 0) :
    InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hadm : InvariantIdeals.IsAdmissibleCover (Statement.mapToExtension K A) (frameKummerChart ff A La h) (piGens K X π A) :=
    KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order
      (hKD hS ff V La A h hL hAh) (piGens_subset K X π A)
  have h3 := (hg0 hS V (pull_principal_of_isFrameOpen_of_isNormalVariety hS.2.2.2.2.1 ff hL.1) (identityEtaleNbhd hAh.1 hAh.2.1) (frameKummerChart ff A La h)
    hadm).2.2 hG
  let e : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
  have hne : e ⟨f, hfA⟩ ≠ 0 := by
    intro h0
    apply hf0
    have h1 : ((e ⟨f, hfA⟩ : Statement.mapToExtension K A) : E) = 0 := by rw [h0]; simp
    exact Subtype.ext h1
  have h4 : InvariantIdeals.IsFoliationGoodProjective K F (InvariantIdeals.awayIn (frameKummerChart ff A La h) (f : E)) (piGens K X π A) :=
    h3 (e ⟨f, hfA⟩) hne
  rw [← kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD hS ff V La A h hL hAh f hfA hf0] at h4
  have hle : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ≤ frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h :=
    fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) _ _ _ _ (mem_of_mem_toE K _) hx
  exact isFoliationGoodProjective_congr (piGeneratorsAwaySpan K F X π hS ff V La A h hL hAh f hfA hf0 _ hle).symm h4

theorem exists_good_trivialisedAffine_of_isListedPiece (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) : ListedPieceLocallyGoodCover K F X π := by
  intro hS ff V La hP R hR
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨A, h, hAh, hRA⟩ := exists_trivialisedAffine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) ff hP.1 hR
  obtain ⟨p, hp, rfl⟩ := hRA
  have hadm : InvariantIdeals.IsAdmissibleCover (Statement.mapToExtension K A) (frameKummerChart ff A La h) (piGens K X π A) :=
    KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order
      (hKD hS ff V La A h hP.1 hAh) (piGens_subset K X π A)
  have hpi := pull_principal_of_isFrameOpen_of_isNormalVariety hS.2.2.2.2.1 ff hP.1.1
  let e : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
  let P : Ideal (Statement.mapToExtension K A) := p.comap e.symm.toRingEquiv.toRingHom
  have hPp : P.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨g, hgP, -, hgood⟩ :=
    (hg0 hS V hpi (identityEtaleNbhd hAh.1 hAh.2.1) (frameKummerChart ff A La h) hadm).1 (hP.2 A h hAh) P hPp
  set a : A := e.symm g with ha
  have hga : e a = g := e.apply_symm_apply g
  have hgf : ((g : Statement.mapToExtension K A) : E) = (((a : A) : K) : E) := (congrArg (fun x : Statement.mapToExtension K A => (x : E)) hga).symm
  have hap : a ∉ p := hgP
  have hU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (a : K) := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp a).2 hap
  have hf0 : ((a : A) : K) ≠ 0 := hU.2.1
  have ht := isTrivializedAffine_away hAh a.2 hf0
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K), h, ht, ?_, ?_, ?_⟩
  · rw [((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hAh.1 a.2 hf0).2]
    exact ⟨⟨p, hp, rfl⟩, hU⟩
  · exact KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K))) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)))
      (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order (hKD hS ff V La _ h hP.1 ht) (piGens_subset K X π _)
  · have h4 : InvariantIdeals.IsFoliationGood K F (InvariantIdeals.awayIn (frameKummerChart ff A La h) (((a : A) : K) : E)) (piGens K X π A) := by
      rw [← hgf]; exact hgood
    rw [← kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD hS ff V La A h hP.1 hAh _ a.2 hf0] at h4
    have hle : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) ≤ frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) La h :=
      fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K))) _ _ _ _ (mem_of_mem_toE K _) hx
    exact isGood_congr (piGeneratorsAwaySpan K F X π hS ff V La A h hP.1 hAh _ a.2 hf0 _ hle).symm h4

theorem preGood_of_isListedPiece_of_exists_good (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hb : ListedPieceLocallyGoodCover K F X π) : ListedPieceIsPreGood K F X π := by
  intro hS ff V La hP R hR
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨A, h, hAh, hRA, hgc⟩ := hb hS ff V La hP R hR
  refine ⟨identityEtaleNbhd hAh.1 hAh.2.1, ⟨hRA, ?_⟩, frameKummerChart ff A La h, hgc⟩
  obtain ⟨p, hp, hRp⟩ := hRA
  let e : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
  refine ⟨p.comap e.symm.toRingEquiv.toRingHom, Ideal.IsPrime.comap _, fun b hb => ?_⟩
  have key : ∀ x : Statement.mapToExtension K A, (x : E) = (b : E) →
      (x ∈ p.comap e.symm.toRingEquiv.toRingHom ↔ b ∈ nonUnits R) := by
    intro x hx
    have hx' : e.symm x = ⟨b, hb⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hx
    show e.symm x ∈ p ↔ b ∈ nonUnits R
    rw [hx', hRp]
    constructor
    · intro hbp
      exact ⟨Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec ⟨p, hp, rfl⟩ hb, fun hU => (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨b, hb⟩).1 hU hbp⟩
    · rintro ⟨-, hnU⟩
      by_contra hbp
      exact hnU ((Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨b, hb⟩).2 hbp)
  exact key _ rfl

theorem isListedPiece_iff_exists_good_of_criteria (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hb : ListedPieceLocallyGoodCover K F X π) (ha : ListedPieceOfGoodStarCover K F X π) : ListedPieceIffLocallyGood K F X π := by
  intro hS ff V La hL
  constructor
  · intro hP R hR
    obtain ⟨A, h, hAh, hRA, hgc⟩ := hb hS ff V La hP R hR
    exact ⟨A, h, hAh, hRA, hgc.2⟩
  · intro hloc
    refine ha hS ff V La hL fun R hR => ?_
    obtain ⟨A, h, hAh, hRA, hg⟩ := hloc R hR
    exact ⟨A, h, hAh, hRA, isFoliationGoodProjective_of_isGood hg⟩

theorem isListedPiece_of_goodStar_cover (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) (hCh : GoodStarIndepOfTrivialisation K F X π) :
    ListedPieceOfGoodStarCover K F X π := by
  intro hS ff V La hL hcov
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨hL, fun A h hAh => goodStarKummerChartLocal_of_goodStarLocal K F X π hg0 hKD (kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD) (piGeneratorsAwaySpan K F X π)
    hS ff V La A h hL hAh fun R hR => ?_⟩
  obtain ⟨Ac, hc, hAc, hRc, hGc⟩ := hcov R (hAh.2.1 hR)
  obtain ⟨f, hfA, g, hgAc, hfR, hgR, heq⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).refine hAh.1 hAc.1 hR hRc
  refine ⟨f, hfA, hfR, ?_⟩
  have hD := isGoodProjectiveAdmissibleCover_frameKummerChart_away hg0 hKD hS ff hL hAc hGc hgAc hgR.2.1
  have htc := isTrivializedAffine_away hAc hgAc hgR.2.1
  rw [← heq] at hD htc
  exact hCh hS ff V La _ h hc hL (isTrivializedAffine_away hAh hfA hfR.2.1) htc hD

theorem listedPiece_union_of_goodStarLocal (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) : ListedPieceUnion K F X π :=
  listedPiece_union_of_goodStarLocal_of_away K F X π hg0 hKD (kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD) (piGeneratorsAwaySpan K F X π)

theorem listedPiece_extendByZero_of_goodStarLocal (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π)
    (hAdd : KummerChartGoodStarOffBoundary K F X π) : ListedPieceExtendByZero K F X π :=
  listedPiece_extendByZero_of_goodStarLocal_of_away K F X π hg0 hKD (kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD) (piGeneratorsAwaySpan K F X π) hAdd

end Foliation.AllRanks.Global.LocalGoodness
