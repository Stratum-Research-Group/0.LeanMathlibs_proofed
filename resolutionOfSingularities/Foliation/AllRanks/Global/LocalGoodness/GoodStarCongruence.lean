import Foliation.AllRanks.Global.LocalGoodness.ListedPieceGluing
import Foliation.AllRanks.Global.LocalGoodness.ListPullback
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def KummerChartAwayEq (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (A : Subalgebra k K)
    (h : Fin La.length → K), IsFrameList ff V La → IsTrivializedAffine V La A h → ∀ f ∈ A, f ≠ 0 →
    frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h = InvariantIdeals.awayIn (frameKummerChart ff A La h) (f : E)

def PiGeneratorsAwaySpan (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (A : Subalgebra k K)
    (h : Fin La.length → K), IsFrameList ff V La → IsTrivializedAffine V La A h → ∀ f ∈ A, f ≠ 0 →
    ∀ C : Subalgebra k E, Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ≤ C →
      spanIn C (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) = spanIn C (piGens K X π A)

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem tsharp_congr {C : Subalgebra k E} {P P' : Set E} (h : spanIn C P = spanIn C P') :
    InvariantIdeals.foliationLogDerivations K F C P = InvariantIdeals.foliationLogDerivations K F C P' := by
  ext V
  show (V ∈ foliationOn K F C ∧ ∀ x : C, (x : E) ∈ spanIn C P → ((V x : C) : E) ∈ spanIn C P) ↔
    (V ∈ foliationOn K F C ∧ ∀ x : C, (x : E) ∈ spanIn C P' → ((V x : C) : E) ∈ spanIn C P')
  rw [h]

theorem mem_valuationMaximalIdealIn_of_span {K' : IntermediateField k E} {μ : AddValuation K' (WithTop ℤ)} {C : Subalgebra k E}
    {P : Set E} (hC : ∀ x ∈ C, x ∈ InvariantIdeals.valuationRingIn K' μ) (hP : ∀ x ∈ P, x ∈ InvariantIdeals.valuationMaximalIdealIn K' μ) {x : E}
    (hx : x ∈ spanIn C P) : x ∈ InvariantIdeals.valuationMaximalIdealIn K' μ := by
  have hx' : x ∈ Submodule.span C P := hx
  refine Submodule.span_induction (p := fun x _ => x ∈ InvariantIdeals.valuationMaximalIdealIn K' μ) (fun y hy => hP y hy) ?_ ?_ ?_ hx'
  · refine ⟨K'.zero_mem, ?_⟩
    have : (⟨0, K'.zero_mem⟩ : K') = 0 := rfl
    rw [this, AddValuation.map_zero]
    exact WithTop.coe_lt_top 0
  · rintro y z - - ⟨hy, hy0⟩ ⟨hz, hz0⟩
    refine ⟨K'.add_mem hy hz, ?_⟩
    have : (⟨y + z, K'.add_mem hy hz⟩ : K') = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [this]
    exact lt_of_lt_of_le (lt_min hy0 hz0) (μ.map_add _ _)
  · rintro c y - ⟨hy, hy0⟩
    obtain ⟨hc, hc0⟩ := hC (c : E) c.2
    have hcy : c • y ∈ K' := by rw [Subalgebra.smul_def]; exact K'.mul_mem hc hy
    refine ⟨hcy, ?_⟩
    show 0 < μ (⟨(c : E), hc⟩ * ⟨y, hy⟩)
    rw [AddValuation.map_mul]
    exact lt_of_lt_of_le hy0 (le_add_of_nonneg_left hc0)

theorem isDivisorialCenteredOver_of_span {K' : IntermediateField k E} {C : Subalgebra k E} {P P' : Set E}
    {μ : AddValuation K' (WithTop ℤ)} (hsub : P' ⊆ spanIn C P) (h : InvariantIdeals.IsDivisorialCenteredOver K' C P μ) :
    InvariantIdeals.IsDivisorialCenteredOver K' C P' μ :=
  ⟨h.1, h.2.1, fun x hx => mem_valuationMaximalIdealIn_of_span h.2.1 h.2.2 (hsub hx)⟩

theorem projective_of_submodule_eq {C : Subalgebra k E} {T T' : Submodule C (Derivation k C C)} (h : T = T') :
    Module.Projective C T → Module.Projective C T' := by
  subst h; exact id

theorem finite_of_submodule_eq {C : Subalgebra k E} {T T' : Submodule C (Derivation k C C)} (h : T = T') :
    Module.Finite C T → Module.Finite C T' := by
  subst h; exact id

theorem isFoliationGoodProjective_congr {C : Subalgebra k E} {P P' : Set E} (h : spanIn C P = spanIn C P')
    (hg : InvariantIdeals.IsFoliationGoodProjective K F C P) : InvariantIdeals.IsFoliationGoodProjective K F C P' := by
  have hT := tsharp_congr (K := K) (F := F) h
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨projective_of_submodule_eq hT h1, finite_of_submodule_eq hT h2, fun μ hμ => ?_⟩
  have hPsub : P ⊆ spanIn C P' := by
    rw [← h]; exact fun x hx => Submodule.subset_span hx
  have := h3 μ (isDivisorialCenteredOver_of_span hPsub hμ)
  show InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆
    InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C (InvariantIdeals.foliationLogDerivations K F C P'))
  rw [← hT]; exact this

theorem pull_principal_of_isFrameOpen_of_isNormalVariety [Desingularization.PerfectBaseField k] (hX : IsNormalVariety X) (ff : FrameData K F X π) {V : Model k K}
    (hV : ff.IsFrameOpen V) : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g} := by
  intro R hR
  obtain ⟨WV, hWV, hVWV, hdom⟩ := exists_ambientVariety_of_isFrameOpen ff hV
  obtain ⟨R₂, hR₂, hd2⟩ := hdom R (hVWV.1 hR)
  obtain ⟨J0, -, -, hWeq, hprinc⟩ := ff.isNormalizedBlowupModel
  obtain ⟨g, hg0, hg⟩ := hprinc R₂ hR₂
  have hR₂' : R₂ ∈ normalizedBlowup X J0 := by rw [← hWeq]; exact hR₂
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd0⟩ := hR₂'
  have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_variety hWV (hVWV.1 hR)
  have hR₂l : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₂ := isLocalSubalgebra_of_mem_variety ff.isNormalVariety hR₂
  have e1 := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_at (J := π) hX hR₀ hRl (dominates_trans hd2 hd0)
  have e2 := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_at (J := π) hX hR₀ hR₂l hd0
  refine ⟨g, hg0, ?_⟩
  rw [e1, ← spanIn_spanIn hd2.1 (π R₀), ← e2, hg, spanIn_spanIn hd2.1]

theorem isIntegrallyClosed_toE [Desingularization.PerfectBaseField k] {A : Subalgebra k K} (hA : IsAffineChart A) :
    IsIntegrallyClosed (Statement.mapToExtension K A) := by
  haveI := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).chart hA).2.2.1
  exact IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).toRingEquiv

def identityEtaleNbhd [Desingularization.PerfectBaseField k] {V : Model k K} {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) :
    InvariantIdeals.EtaleNeighborhood K V where
  piece := A
  etaleRing := Statement.mapToExtension K A
  isChart_piece := hA
  spec_piece_subset := hAV
  piece_le_etaleRing := le_rfl
  etale := InvariantIdeals.isEtaleInclusion_refl _
  isIntegrallyClosed := isIntegrallyClosed_toE hA

theorem goodStarKummerChartLocal_of_goodStarLocal (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) (hKA : KummerChartAwayEq K F X π)
    (hPA : PiGeneratorsAwaySpan K F X π) : GoodStarKummerChartLocal K F X π := by
  intro hS ff V La A h hL hAh hloc
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hadm : InvariantIdeals.IsAdmissibleCover (Statement.mapToExtension K A) (frameKummerChart ff A La h) (piGens K X π A) :=
    KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order
      (hKD hS ff V La A h hL hAh) (piGens_subset K X π A)
  refine (hg0 hS V (pull_principal_of_isFrameOpen_of_isNormalVariety hS.2.2.2.2.1 ff hL.1) (identityEtaleNbhd hAh.1 hAh.2.1) (frameKummerChart ff A La h) hadm).2.1 ?_
  intro P hP
  let e : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
  let p : Ideal A := P.comap e.toRingEquiv.toRingHom
  have hp : p.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨f, hfA, hfR, hgood⟩ := hloc (Desingularization.LogRegularModels.localizationAt A p) ⟨p, hp, rfl⟩
  have hf0 : f ≠ 0 := hfR.2.1
  have hfp : (⟨f, hfA⟩ : A) ∉ p := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨f, hfA⟩).1 hfR
  refine ⟨e ⟨f, hfA⟩, fun hm => hfp (Ideal.mem_comap.2 hm), ?_⟩
  have hcoe : ((e ⟨f, hfA⟩ : Statement.mapToExtension K A) : E) = (f : E) := rfl
  show InvariantIdeals.IsFoliationGoodProjective K F (InvariantIdeals.awayIn (frameKummerChart ff A La h) ((e ⟨f, hfA⟩ : Statement.mapToExtension K A) : E)) (piGens K X π A)
  rw [hcoe, ← hKA hS ff V La A h hL hAh f hfA hf0]
  have hle : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ≤ frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h :=
    fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) _ _ _ _ (mem_of_mem_toE K _) hx
  exact isFoliationGoodProjective_congr (hPA hS ff V La A h hL hAh f hfA hf0 _ hle) hgood

theorem listedPiece_union_of_goodStarLocal_of_away (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) (hKA : KummerChartAwayEq K F X π)
    (hPA : PiGeneratorsAwaySpan K F X π) : ListedPieceUnion K F X π :=
  listedPiece_union_of_goodStarKummerChartLocal K F X π (goodStarKummerChartLocal_of_goodStarLocal K F X π hg0 hKD hKA hPA)

theorem listedPiece_extendByZero_of_goodStarLocal_of_away (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) (hKA : KummerChartAwayEq K F X π)
    (hPA : PiGeneratorsAwaySpan K F X π) (hAdd : KummerChartGoodStarOffBoundary K F X π) : ListedPieceExtendByZero K F X π :=
  listedPiece_extendByZero_of_goodStarKummerChartLocal K F X π (goodStarKummerChartLocal_of_goodStarLocal K F X π hg0 hKD hKA hPA) hAdd

end Foliation.AllRanks.Global.LocalGoodness
