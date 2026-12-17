import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.NormalizedBlowupChartsOfLargePow
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
open Desingularization.SingleBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A := fun z hz =>
  Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 (isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A)))

theorem normalization_mono {A B : Subalgebra k K} (h : A ≤ B) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization B := fun _ hz =>
  Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 (SectionSubalgebras.isIntegral_mono h (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 hz))

theorem normalization_le_of_integrallyClosed {A R : Subalgebra k K} (h : A ≤ R) (hR : ∀ z : K, IsIntegral R z → z ∈ R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization A ≤ R := fun z hz => hR z (SectionSubalgebras.isIntegral_mono h (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 hz))

section
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : FunctionFieldModel X₀ k K)

theorem sectionsSubalgebra_fg {U : X₀.Opens} (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U) : (SectionSubalgebras.sectionsSubalgebra M₀ U hη).FG := by
  obtain ⟨A, hA, hfg⟩ := NormalizationModels.exists_fg_subalgebra_range_sectionsToField M₀ hη hU
  have : SectionSubalgebras.sectionsSubalgebra M₀ U hη = A := by ext y; exact (hA y).symm
  rw [this]; exact hfg

theorem isFractionSubalgebra_sectionsSubalgebra {U : X₀.Opens} (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U) : IsFractionSubalgebra (SectionSubalgebras.sectionsSubalgebra M₀ U hη) := by
  intro z
  obtain ⟨w, rfl⟩ := M₀.bij.2 z
  obtain ⟨a, b, hb, e⟩ := SectionSubalgebras.exists_mul_eq_of_mem_stalkSubalgebra M₀ hU hη (SectionSubalgebras.functionFieldHom_mem_stalkSubalgebra_genericPoint M₀ w)
  exact ⟨SectionSubalgebras.sectionsToField M₀ U hη a, ⟨a, rfl⟩, SectionSubalgebras.sectionsToField M₀ U hη b, ⟨b, rfl⟩, SectionSubalgebras.sectionsToField_ne_zero M₀ _ hb,
      by rw [← e, mul_div_cancel_right₀ _ (SectionSubalgebras.sectionsToField_ne_zero M₀ _ hb)]⟩

theorem spec_normalization_subset_space [QuasiSeparatedSpace X₀] (hNF : NormalizationFinite k) {U : X₀.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint X₀ ∈ U) : spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) ⊆ (NormalizationModels.normalizationModel M₀ hNF).space := by
  intro R hR
  have hch := (hNF (sectionsSubalgebra_fg M₀ hU hη) (isFractionSubalgebra_sectionsSubalgebra M₀ hU hη)).1
  obtain ⟨hRl, hRo⟩ := LocalSubalgebras.mem_spec_iff.1 hR
  have hOR : SectionSubalgebras.sectionsSubalgebra M₀ U hη ≤ R := (le_normalization _).trans hRo.1
  obtain ⟨R₀, ⟨hR₀, hd⟩, -⟩ := LocalSubalgebras.existsUnique_mem_spec_dominates hRl hOR
  obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hU hη hR₀
  have hRn : ∀ z : K, IsIntegral R z → z ∈ R := (LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint ⟨_, hch, hR⟩).2.1
  obtain ⟨x', hx'⟩ := NormalizationModels.exists_normalizationModel_stalkSubalgebra_eq M₀ hNF R ⟨M₀.stalkSubalgebra x, ⟨x, rfl⟩,
    LocalSubalgebras.mem_spec_of_le_of_le hR (normalization_mono (LocalSubalgebras.le_of_mem_spec hR₀)) (normalization_le_of_integrallyClosed hd.1 hRn), hd⟩
  exact ⟨x', hx'⟩

theorem stalkSubalgebra_mem_spec_normalization [Desingularization.LogResolution.FFiniteCharPos k] [QuasiSeparatedSpace X₀] (hNF : NormalizationFinite k)
    (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space)
    {U : X₀.Opens} (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U) (x' : NormalizationModels.normalization X₀) (hx' : NormalizationModels.normalizationMap X₀ x' ∈ U) :
    (NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra x' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) :=
  (StructuralProperties.varietyProperties k).chart_mem hV (spec_normalization_subset_space M₀ hNF hU hη) ⟨x', rfl⟩
    ((normalization_mono (SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra M₀ hx')).trans (LocalSubalgebras.le_of_mem_spec (NormalizationModels.normalizationModel_stalkSubalgebra_mem_spec M₀ hNF x')))

theorem pullback_idealOfSheaf_eq_spanIn (I₀ : X₀.IdealSheafData) {U : X₀.Opens} (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U)
    {c : Set K} (hc : ∀ x ∈ U, M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra x) = spanIn (M₀.stalkSubalgebra x) c)
    {R : Subalgebra k K} (hRl : IsLocalSubalgebra R) (hOR : SectionSubalgebras.sectionsSubalgebra M₀ U hη ≤ R) :
    pullback M₀.space (M₀.idealOfSheaf I₀) R = spanIn R c := by
  obtain ⟨R₀, ⟨hR₀, hd⟩, -⟩ := LocalSubalgebras.existsUnique_mem_spec_dominates hRl hOR
  obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hU hη hR₀
  rw [NormalizedBlowupModels.pullback_eq_spanIn_of_dominates M₀ (modelPointDominatedUnique k) (LocalSubalgebras.mem_spec_self hRl) hd, hc x hx, NormalizedBlowupModels.spanIn_spanIn_of_le hd.1]

end
end NormalizedBlowupCharts

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : FunctionFieldModel X₀ k K)

structure AffineCoverChart (J : IdealSheaf k K) (I₀ : X₀.IdealSheafData) where
  U : X₀.affineOpens
  hη : genericPoint X₀ ∈ (U : X₀.Opens)
  c : Set K
  S : Set K
  s₀ : ℕ
  d₀ : ℕ
  cfin : c.Finite
  csub : c ⊆ SectionSubalgebras.sectionsSubalgebra M₀ U hη
  cgen : ∀ x ∈ (U : X₀.Opens), M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra x) = spanIn (M₀.stalkSubalgebra x) c
  cne : ∃ g ∈ c, g ≠ 0
  Sfin : S.Finite
  Ssub : S ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)
  Sgen : ∀ R ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)), J R = spanIn R S
  cond : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span (SectionSubalgebras.sectionsSubalgebra M₀ U hη) c ^ s : Submodule (SectionSubalgebras.sectionsSubalgebra M₀ U hη) K) : Set K),
    ∀ h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη), x * h ∈ SectionSubalgebras.sectionsSubalgebra M₀ U hη
  npow : ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → normalizedBlowupChart (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) S a =
    Algebra.adjoin k ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη) : Set K) ∪
      (fun f => f / a ^ d) '' integralClosureSpanPow (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) S d)

variable {M₀} {J : IdealSheaf k K} {I₀ : X₀.IdealSheafData}

noncomputable def AffineCoverChart.blowupCenterGenerators (ch : AffineCoverChart M₀ J I₀) (s d : ℕ) : Set K :=
  spanPowMulIntegralClosurePow (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη) (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)) ch.c ch.S s d

theorem integralClosureSpanPow_subset_normalization [Desingularization.LogResolution.FFiniteCharPos k] (ch : AffineCoverChart M₀ J I₀) (d : ℕ) :
    integralClosureSpanPow (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)) ch.S d ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη) := by
  set A := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)
  have hN : IsNormal A := fun z hz => NormalizationModels.mem_normalization_of_isIntegral _ z hz
  have h1 : Submodule.span A ch.S ≤ 1 :=
    Submodule.span_le.2 fun z hz => Submodule.mem_one.2 ⟨⟨z, ch.Ssub hz⟩, rfl⟩
  have hle : ∀ n : ℕ, Submodule.span A ch.S ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h1).trans (by rw [one_mul])
  have hI : ((Submodule.span A ch.S ^ d : Submodule A K) : Set K) ⊆ A := by
    intro z hz
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (hle d hz)
    exact y.2
  exact fun z hz => ((StructuralProperties.integralClosureProperties k).sub hN hI hz).1

theorem blowupCenterGenerators_subset_sectionsSubalgebra [Desingularization.LogResolution.FFiniteCharPos k] (ch : AffineCoverChart M₀ J I₀) {s d : ℕ} (hs : ch.s₀ ≤ s) :
    ch.blowupCenterGenerators s d ⊆ SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη := by
  rintro f ⟨x, hx, h, hh, rfl⟩
  exact ch.cond s hs x hx h (integralClosureSpanPow_subset_normalization ch d hh)

theorem mul_mem_blowupCenterGenerators_of_mem_normalization [Desingularization.LogResolution.FFiniteCharPos k] (ch : AffineCoverChart M₀ J I₀) (s d : ℕ) :
    ∀ h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη), ∀ e ∈ ch.blowupCenterGenerators s d, h * e ∈ ch.blowupCenterGenerators s d := by
  rintro h hh _ ⟨x, hx, h', hh', rfl⟩
  refine ⟨x, hx, h * h', ?_, by ring⟩
  set A := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)
  have h2 : h * h' ∈ spanIn A (integralClosureSpanPow A ch.S d) := by
    have := Submodule.smul_mem (Submodule.span A (integralClosureSpanPow A ch.S d)) (⟨h, hh⟩ : A) (Submodule.subset_span hh')
    rwa [Subalgebra.smul_def] at this
  unfold integralClosureSpanPow at h2 ⊢
  rwa [(StructuralProperties.integralClosureProperties k).span.1] at h2

end NormalizedBlowupCharts

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] [QuasiSeparatedSpace X₀] {M₀ : FunctionFieldModel X₀ k K} {hNF : NormalizationFinite k}
  {J : IdealSheaf k K} {I₀ : X₀.IdealSheafData}

theorem isCoherentIdeal_pullback_idealOfSheaf [Desingularization.LogResolution.FFiniteCharPos k] (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space)
    (hch : ∀ y : X₀, ∃ ch : AffineCoverChart M₀ J I₀, y ∈ (ch.U : X₀.Opens)) :
    IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space (pullback M₀.space (M₀.idealOfSheaf I₀)) := by
  refine (StructuralProperties.idealSheafProperties k).loc fun R hR => ?_
  obtain ⟨x', rfl⟩ := hR
  obtain ⟨ch, hy⟩ := hch (NormalizationModels.normalizationMap X₀ x')
  have hR' := stalkSubalgebra_mem_spec_normalization M₀ hNF hV ch.U.2 ch.hη x' hy
  refine ⟨_, ch.c, (hNF (sectionsSubalgebra_fg M₀ ch.U.2 ch.hη) (isFractionSubalgebra_sectionsSubalgebra M₀ ch.U.2 ch.hη)).1, hR',
    ⟨ch.csub.trans (le_normalization _), fun R hR => ?_⟩, ch.cne⟩
  exact pullback_idealOfSheaf_eq_spanIn M₀ I₀ ch.U.2 ch.hη ch.cgen (LocalSubalgebras.mem_spec_iff.1 hR).1 ((le_normalization _).trans (LocalSubalgebras.le_of_mem_spec hR))

noncomputable def powMulIntegralClosurePowIdeal (M₀ : FunctionFieldModel X₀ k K) (I₀ : X₀.IdealSheafData) (J : IdealSheaf k K) (s d : ℕ) : IdealSheaf k K :=
  mulIdeal (powIdeal (pullback M₀.space (M₀.idealOfSheaf I₀)) s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (powIdeal J d))

theorem isCoherentIdeal_powMulIntegralClosurePowIdeal [Desingularization.LogResolution.FFiniteCharPos k] (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space) (hJ : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space J)
    (hch : ∀ y : X₀, ∃ ch : AffineCoverChart M₀ J I₀, y ∈ (ch.U : X₀.Opens)) (s d : ℕ) :
    IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space (powMulIntegralClosurePowIdeal M₀ I₀ J s d) := by
  have hP := isCoherentIdeal_pullback_idealOfSheaf hV hch
  have hPs := ((StructuralProperties.idealSheafProperties k).ops hP hP).2.2.1 s
  have hJd := ((StructuralProperties.idealSheafProperties k).ops hJ hJ).2.2.1 d
  exact ((StructuralProperties.idealSheafProperties k).ops hPs ((StructuralProperties.integralClosureProperties k).idl hJd)).1

theorem powMulIntegralClosurePowIdeal_eq_spanIn [Desingularization.LogResolution.FFiniteCharPos k] (hBg : PowMulIntegralClosurePowEqSpanAt k) (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space) (ch : AffineCoverChart M₀ J I₀)
    (s d : ℕ) (x' : NormalizationModels.normalization X₀) (hx' : NormalizationModels.normalizationMap X₀ x' ∈ (ch.U : X₀.Opens)) :
    powMulIntegralClosurePowIdeal M₀ I₀ J s d ((NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra x') = spanIn ((NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra x') (ch.blowupCenterGenerators s d) := by
  have hR' := stalkSubalgebra_mem_spec_normalization M₀ hNF hV ch.U.2 ch.hη x' hx'
  exact hBg _ _ _ ch.c ch.S s d _ J (le_normalization _) hR' ch.csub ch.Ssub
    (pullback_idealOfSheaf_eq_spanIn M₀ I₀ ch.U.2 ch.hη ch.cgen (LocalSubalgebras.mem_spec_iff.1 hR').1 ((le_normalization _).trans (LocalSubalgebras.le_of_mem_spec hR')))
    (ch.Sgen _ hR')

theorem idealOfSheaf_map_normalizationMap_eq_spanIn [Desingularization.LogResolution.FFiniteCharPos k] (hBg : PowMulIntegralClosurePowEqSpanAt k) (hMap : IdealOfPushforwardEqSpanOnAffine k) (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space) {s d : ℕ}
    (hJb : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space (powMulIntegralClosurePowIdeal M₀ I₀ J s d)) (ch : AffineCoverChart M₀ J I₀) (hs : ch.s₀ ≤ s)
    {y : X₀} (hy : y ∈ (ch.U : X₀.Opens)) :
    M₀.idealOfSheaf ((SectionSubalgebras.idealSheaf (NormalizationModels.normalizationModel M₀ hNF) hV hJb).map (NormalizationModels.normalizationMap X₀)) (M₀.stalkSubalgebra y) = spanIn (M₀.stalkSubalgebra y) (ch.blowupCenterGenerators s d) :=
  hMap X₀ M₀ hNF _ hV hJb _ ch.U.2 ch.hη _ (blowupCenterGenerators_subset_sectionsSubalgebra ch hs) (mul_mem_blowupCenterGenerators_of_mem_normalization ch s d) (fun x' hx' => powMulIntegralClosurePowIdeal_eq_spanIn hBg hV ch s d x' hx')
    y hy

theorem mem_normalizedBlowup_of_mem_spec_adjoin_div [Desingularization.LogResolution.FFiniteCharPos k] (hRed : BlowupChartOfLocalRingDescendsToAffine k) (hBlowupChartPointNormalized : BlowupChartPointIsNormalizedBlowupChartPoint k) (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space)
    (hPr : ∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsPrincipalAt (pullback M₀.space (M₀.idealOfSheaf I₀)) R')
    (ch : AffineCoverChart M₀ J I₀) {s d : ℕ} (hs : ch.s₀ ≤ s) (hd : ch.d₀ ≤ d) (hd0 : 0 < d) {y : X₀}
    (hy : y ∈ (ch.U : X₀.Opens)) {L : Set K} (hL : L = spanIn (M₀.stalkSubalgebra y) (ch.blowupCenterGenerators s d)) {j : K} {T : Subalgebra k K}
    (hj : j ∈ L) (hj0 : j ≠ 0)
    (hT : T ∈ spec (Algebra.adjoin k ((M₀.stalkSubalgebra y : Set K) ∪ (fun f => f / j) '' L))) :
    T ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J := by
  subst hL
  obtain ⟨j', hj', hj'0, hT'⟩ := hRed (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη) (M₀.stalkSubalgebra y) T (ch.blowupCenterGenerators s d) j
    (SectionSubalgebras.stalkSubalgebra_mem_spec M₀ ch.U.2 hy) (blowupCenterGenerators_subset_sectionsSubalgebra ch hs) hj hj0 hT
  have hgen : IsGeneratedOn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)) J ch.S := ⟨ch.Ssub, ch.Sgen⟩
  have hsub := spec_normalization_subset_space M₀ hNF ch.U.2 ch.hη
  have hpr : ∀ a ∈ ch.S, a ≠ 0 → ∀ T' ∈ spec (normalizedBlowupChart (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)) ch.S a),
      ∃ g ∈ ch.c, g ≠ 0 ∧ spanIn T' ch.c = spanIn T' {g} := by
    intro a ha ha0 T' hT'
    obtain ⟨hT'n, hAT'⟩ := ((StructuralProperties.normalizedBlowupProperties k).charts hV hsub hgen).2 ⟨a, ha, ha0, hT'⟩
    obtain ⟨g, hg⟩ := hPr T' hT'n
    have hloc : IsLocalSubalgebra T' := (LocalSubalgebras.mem_spec_iff.1 hT').1
    rw [pullback_idealOfSheaf_eq_spanIn M₀ I₀ ch.U.2 ch.hη ch.cgen hloc ((le_normalization _).trans hAT')] at hg
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨g₀, hg₀, hg₀0⟩ := ch.cne
      have h0 : g₀ ∈ spanIn T' ({0} : Set K) := hg ▸ Submodule.subset_span hg₀
      simp only [spanIn, Submodule.span_singleton_eq_bot.2 rfl, Submodule.bot_coe,
        Set.mem_singleton_iff] at h0
      exact hg₀0 h0
    exact (StructuralProperties.subalgebraSpecProperties k).gen_of_princ hloc hg0 hg
  obtain ⟨a, ha, ha0, hTa⟩ := hBlowupChartPointNormalized _ _ T ch.S ch.c j' d s (le_normalization _) ch.Sfin ch.Ssub hd0 ch.csub
    (ch.npow d hd) (blowupCenterGenerators_subset_sectionsSubalgebra ch hs) hpr hj' hj'0 hT'
  exact (((StructuralProperties.normalizedBlowupProperties k).charts hV hsub hgen).2 ⟨a, ha, ha0, hTa⟩).1

end NormalizedBlowupCharts

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
