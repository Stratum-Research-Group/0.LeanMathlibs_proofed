import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.HorizontalNormalizedBlowup
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.FormOfVarietyAndIdeal
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormDescent
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdeal
open scoped NNReal Pointwise
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

namespace FiniteChartCover
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B₀ : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mul_subset_image_inclusion {L : FunctionFieldFormOver g B₀ K} {D : Subalgebra L.valuation.integer L.FormField} {S₁ S₂ : Set K} (h1 : S₁ ⊆ L.incl '' (D : Set L.FormField))
    (h2 : S₂ ⊆ L.incl '' (D : Set L.FormField)) : S₁ * S₂ ⊆ L.incl '' (D : Set L.FormField) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨x, hx, rfl⟩ := h1 ha
  obtain ⟨y, hy, rfl⟩ := h2 hb
  exact ⟨x * y, mul_mem hx hy, map_mul _ _ _⟩

theorem pow_subset_image_inclusion {L : FunctionFieldFormOver g B₀ K} {D : Subalgebra L.valuation.integer L.FormField} {S : Set K} (h : S ⊆ L.incl '' (D : Set L.FormField)) :
    ∀ n : ℕ, S ^ n ⊆ L.incl '' (D : Set L.FormField) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, Set.mem_one] at hf
    exact ⟨1, one_mem _, by rw [map_one, hf]⟩
  | succ n ih =>
    rw [pow_succ]
    exact mul_subset_image_inclusion ih h

theorem finite_pow {S : Set K} (h : S.Finite) : ∀ n : ℕ, (S ^ n).Finite := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    exact Set.finite_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h

theorem isOver_normalizedBlowup (X : ModelSpace g.vE K) (I : IdealSheaf g.vE K) : IsOver (normalizedBlowup X I) X := by
  rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩
  exact ⟨R, hR, hd⟩

theorem pullback_groundConstantIdealOnBase_subset (X : ModelSpace g.vE K) (R : Subalgebra g.vE.integer K) : pullback X (groundConstantIdealOnBase g K) R ⊆ groundConstantIdealOnBase g K R := by
  refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
  rintro f ⟨R₀, -, hd, hf⟩
  exact ChartGradings.span_subset_span_of_le_of_subset hd.1 (ChartGradings.subset_span _ _) hf

theorem isCoherentIdealSheaf_groundConstantIdealOnBase (X : ModelSpace g.vE K) : IsCoherentIdealSheaf X (groundConstantIdealOnBase g K) := fun A _ _ =>
  ⟨{algebraMap g.Eb K g.π}, Set.finite_singleton _,
    Set.singleton_subset_iff.2 (A.algebraMap_mem (⟨g.π, le_of_lt g.π_lt⟩ : g.vE.integer)),
    ⟨_, rfl, (map_ne_zero _).2 g.π_ne⟩, fun _ _ => rfl⟩

theorem isCoveredByFiniteChartsAtLevel_idealMul_idealPow (hId : IdealSheafProperties g.vE) {L : FunctionFieldFormOver g B₀ K} {X : ModelSpace g.vE K} {I 𝔨 : IdealSheaf g.vE K} (hV : IsSeparatedVariety X)
    (hXl : IsCoveredByFormCharts L X) (hIl : IdealHasFormOnCharts L X I) (hVl : IsCoveredByFormCharts L (normalizedBlowup X I)) (h𝔨l : IdealHasFormOnCharts L (normalizedBlowup X I) 𝔨) (d : ℕ) :
    IsCoveredByFiniteChartsAtLevel L (normalizedBlowup X I) (idealMul (idealPow (pullback X I) d) 𝔨) := by
  obtain ⟨sx, hsxf, hsx, hXeq⟩ := hXl
  have hk := isCoveredByFiniteChartsAtLevel_of_isCoveredByFormCharts hVl h𝔨l
  have hsubX : ∀ A ∈ sx, spec A ⊆ X := fun A hA => by
    rw [hXeq]; exact fun Q hQ => Set.mem_iUnion₂.2 ⟨A, hA, hQ⟩
  choose! SI hSIf hSIA hSI using fun A (hA : A ∈ sx) => hIl A (hsx A hA).1 (hsx A hA).2 (hsubX A hA)
  choose! sv hsvf hsv hsvc using fun A (hA : A ∈ sx) => hk.exists_finite_chart_cover_over (hsx A hA).1.1 (hsx A hA).2
  refine ⟨⋃ A ∈ sx, sv A, hsxf.biUnion hsvf, ?_, ?_⟩
  · intro D hD
    obtain ⟨A, hA, hDA⟩ := Set.mem_iUnion₂.1 hD
    obtain ⟨hDc, hDl, hAD, hDV, S2, hS2f, hS2D, hS2⟩ := hsv A hA D hDA
    have hSD : SI A ⊆ (L.restrictSubalgebra D : Set L.FormField) := fun y hy => hAD (hSIA A hA hy)
    have hU : (L.incl '' SI A) ^ d * (L.incl '' S2) ⊆ L.incl '' (L.restrictSubalgebra D : Set L.FormField) :=
      mul_subset_image_inclusion (pow_subset_image_inclusion (Set.image_mono hSD) d) (Set.image_mono hS2D)
    have hUf : ((L.incl '' SI A) ^ d * (L.incl '' S2)).Finite :=
      (finite_pow ((hSIf A hA).image _) d).mul (hS2f.image _)
    refine ⟨hDc, hDl, L.incl ⁻¹' ((L.incl '' SI A) ^ d * (L.incl '' S2)), hUf.preimage L.incl.injective.injOn,
      fun y hy => ?_, fun R hR => ?_⟩
    · obtain ⟨z, hz, e⟩ := hU hy
      show L.incl y ∈ D
      rw [← e]; exact hz
    · have hloc : IsLocalSubalgebra R := (LocalSubalgebras.mem_spec_iff.1 hR).1
      obtain ⟨R0, ⟨hR0, hd⟩, -⟩ := LocalSubalgebras.existsUnique_mem_spec_dominates hloc (hAD.trans (LocalSubalgebras.le_of_mem_spec hR))
      have hpull : pullback X I R = span R (L.incl '' SI A) := by
        rw [hId.pull_at hV (hsubX A hA hR0) hloc hd, hSI A hA R0 hR0, ChartGradings.span_span_of_le hd.1]
      rw [Set.image_preimage_eq_of_subset (hU.trans (Set.image_subset_range _ _))]
      exact ChartGradings.idealMul_eq_span_mul (ChartGradings.idealPow_eq_span_pow hpull d) (hS2 R hR)
  · ext R
    constructor
    · intro hR
      obtain ⟨R0, hR0, hd⟩ := isOver_normalizedBlowup X I R hR
      rw [hXeq] at hR0
      obtain ⟨A, hA, hR0A⟩ := Set.mem_iUnion₂.1 hR0
      obtain ⟨D, hD, hRD⟩ := hsvc A hA R hR ((LocalSubalgebras.le_of_mem_spec hR0A).trans hd.1)
      exact Set.mem_iUnion₂.2 ⟨D, Set.mem_iUnion₂.2 ⟨A, hA, hD⟩, hRD⟩
    · intro hR
      obtain ⟨D, hD, hRD⟩ := Set.mem_iUnion₂.1 hR
      obtain ⟨A, hA, hDA⟩ := Set.mem_iUnion₂.1 hD
      exact (hsv A hA D hDA).2.2.2.1 hRD

theorem exists_idealHasFormOnCharts_normalizedBlowup_eq (hId : IdealSheafProperties g.vE) (hCG : ExtendByClosureProperties g.vE) (hBC : NormalizedBlowupCompEq g.vE) {L : FunctionFieldFormOver g B₀ K} {X : ModelSpace g.vE K}
    {I 𝔨 : IdealSheaf g.vE K} (hV : IsSeparatedVariety X) (hI : IsCoherentIdealSheaf X I) (hIc : IsCosupportedIn X I (groundConstantIdealOnBase g K)) (hVv : IsSeparatedVariety (normalizedBlowup X I))
    (h𝔨 : IsCoherentIdealSheaf (normalizedBlowup X I) 𝔨) (h𝔨c : IsCosupportedIn (normalizedBlowup X I) 𝔨 (groundConstantIdealOnBase g K))
    (hXl : IsCoveredByFormCharts L X) (hIl : IdealHasFormOnCharts L X I) (hVl : IsCoveredByFormCharts L (normalizedBlowup X I)) (h𝔨l : IdealHasFormOnCharts L (normalizedBlowup X I) 𝔨) :
    ∃ 𝔱 : IdealSheaf g.vE K, IsCoherentIdealSheaf X 𝔱 ∧ IsCosupportedIn X 𝔱 (groundConstantIdealOnBase g K) ∧ normalizedBlowup X 𝔱 = normalizedBlowup (normalizedBlowup X I) 𝔨 ∧ IdealHasFormOnCharts L X 𝔱 := by
  obtain ⟨d, hd⟩ := hBC hV hI h𝔨
  obtain ⟨-, e2⟩ := hd d le_rfl
  have hVo : IsOpenSubspace (normalizedBlowup X I) (normalizedBlowup X I) := ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hVv
  obtain ⟨hP, hPc, -⟩ := hId.pull_idl hV hVo (isOver_normalizedBlowup X I) hI
  have hPow : IsCoherentIdealSheaf (normalizedBlowup X I) (idealPow (pullback X I) d) := (hId.ops hP hP).2.2.1 d
  have hM : IsCoherentIdealSheaf (normalizedBlowup X I) (idealMul (idealPow (pullback X I) d) 𝔨) := (hId.ops hPow h𝔨).1
  have c2 : IsCosupportedIn (normalizedBlowup X I) (idealPow (pullback X I) d) (pullback X (groundConstantIdealOnBase g K)) :=
    (hId.ops_cos hVo hP hP (hPc _ hIc)).2.2.2.1 d
  have c3 : IsCosupportedIn (normalizedBlowup X I) 𝔨 (pullback X (groundConstantIdealOnBase g K)) := fun R hR => (pullback_groundConstantIdealOnBase_subset X R).trans (h𝔨c R hR)
  have c4 : IsCosupportedIn (normalizedBlowup X I) (idealMul (idealPow (pullback X I) d) 𝔨) (pullback X (groundConstantIdealOnBase g K)) :=
    (hId.ops_cos hVo hPow h𝔨 c2).1 c3
  obtain ⟨a, -, c, -⟩ := hCG hV hVv hM
  have hcov := isCoveredByFiniteChartsAtLevel_idealMul_idealPow hId hV hXl hIl hVl h𝔨l d
  refine ⟨_, a, c (groundConstantIdealOnBase g K) (isCoherentIdealSheaf_groundConstantIdealOnBase X) c4, e2, fun A hAc hAl hAX => ?_⟩
  obtain ⟨T, hTf, hTA, -, hT⟩ := a A hAc hAX
  refine hcov.exists_finite_generators_of_span_eq hAc.1 hAl hTf hT (fun f => ⟨fun hf => ⟨ChartGradings.span_subset_of_subset hTA hf, fun R hR hAR => ?_⟩, ?_⟩)
  · obtain ⟨C, -, hRC, -⟩ := hVo.2 R hR
    obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := LocalSubalgebras.existsUnique_mem_spec_dominates (LocalSubalgebras.mem_spec_iff.1 hRC).1 hAR
    have h1 : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X I) (idealMul (idealPow (pullback X I) d) 𝔨) R0 := by
      rw [hT R0 hR0]; exact LocalSubalgebras.mem_span_iff_forall_mem_spec.1 hf R0 hR0
    exact h1.2 R hR hdom.1
  · rintro ⟨hfA, hf⟩
    refine LocalSubalgebras.mem_span_iff_forall_mem_spec.2 fun R hR => ?_
    rw [← hT R hR]
    exact ⟨LocalSubalgebras.le_of_mem_spec hR hfA, fun R' hR' hRR' => hf R' hR' ((LocalSubalgebras.le_of_mem_spec hR).trans hRR')⟩

end FiniteChartCover

end Desingularization.SemistableReduction.LevelIdeals
