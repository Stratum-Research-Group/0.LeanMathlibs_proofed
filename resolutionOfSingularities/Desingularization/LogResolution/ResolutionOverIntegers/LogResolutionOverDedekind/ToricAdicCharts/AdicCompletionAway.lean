import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AwaySubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricFPairLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicCompletionRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RelativelyPerfectFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FormallyEtaleModNilpotent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChartAway

universe u

section
variable {p r c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {S : Type u} [CommRing S]

noncomputable def completionIdealAway (T : ToricAdicChartPair p Q c S) (h : S) : Ideal (Localization.Away h) :=
  Ideal.span {(p : Localization.Away h), algebraMap S _ T.uniformizerCharacter}

noncomputable def toAdicCompletionAway (T : ToricAdicChartPair p Q c S) (h : S) : S →+* AdicCompletion (completionIdealAway T h) (Localization.Away h) :=
  (algebraMap (Localization.Away h) _).comp (algebraMap S _)

theorem toAdicCompletionAway_apply (T : ToricAdicChartPair p Q c S) (h : S) (x : S) :
    toAdicCompletionAway T h x = algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h))
      (algebraMap S _ x) := rfl

theorem map_completionIdealAway (T : ToricAdicChartPair p Q c S) (h : S) {B : Type u} [CommRing B] (f : Localization.Away h →+* B) :
    (completionIdealAway T h).map f = Ideal.span {(p : B), f (algebraMap S _ T.uniformizerCharacter)} := by
  rw [show completionIdealAway T h = Ideal.span {(p : Localization.Away h), algebraMap S _ T.uniformizerCharacter} from rfl, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton, map_natCast]

theorem completionIdealAway_fg (T : ToricAdicChartPair p Q c S) (h : S) : (completionIdealAway T h).FG := by
  classical
  exact ⟨{(p : Localization.Away h), algebraMap S _ T.uniformizerCharacter}, by rw [Finset.coe_insert, Finset.coe_singleton]; rfl⟩

theorem exists_toricAdicChartPair_adicCompletion (T : ToricAdicChartPair p Q c S) (h : S) :
    ∃ T'' : ToricAdicChartPair p Q c (AdicCompletion (completionIdealAway T h) (Localization.Away h)), T''.α = T.α ∧ T''.g = toAdicCompletionAway T h T.g ∧
      (∀ q, T''.χ q = toAdicCompletionAway T h (T.χ q)) ∧ ∀ i, T''.y i = toAdicCompletionAway T h (T.y i) := by
  have hpc : (p : Localization.Away h) ∈ completionIdealAway T h := Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨T', hχ, hy⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.exists_toricFPair_adicCompletion_localizationAway Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect p)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf p) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent T.toToricFPair h (completionIdealAway T h) hpc
  refine ⟨{ toToricFPair := T', α := T.α, g := toAdicCompletionAway T h T.g, isAdicComplete := ?_ }, rfl, rfl, hχ, hy⟩
  have hmap : (completionIdealAway T h).map (algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h))) =
      Ideal.span {(p : AdicCompletion (completionIdealAway T h) (Localization.Away h)), T'.χ (Multiplicative.ofAdd T.α)} := by
    rw [map_completionIdealAway, hχ]; rfl
  rw [← hmap]; exact AdicCompletion.isAdicComplete_self _ (completionIdealAway_fg T h)

variable (T : ToricAdicChartPair p Q c S) (h : S) (T'' : ToricAdicChartPair p Q c (AdicCompletion (completionIdealAway T h) (Localization.Away h)))
  (hα : T''.α = T.α) (hg : T''.g = toAdicCompletionAway T h T.g) (hχ : ∀ q, T''.χ q = toAdicCompletionAway T h (T.χ q))

include hα hχ in
theorem uniformizerCharacter_eq : T''.uniformizerCharacter = toAdicCompletionAway T h T.uniformizerCharacter := by
  simp only [ToricAdicChartPair.uniformizerCharacter, hα, hχ]

include hα hg hχ in
theorem boundaryEquation_eq : T''.boundaryEquation = toAdicCompletionAway T h T.boundaryEquation := by
  rw [ToricAdicChartPair.boundaryEquation, ToricAdicChartPair.boundaryEquation, uniformizerCharacter_eq T h T'' hα hχ, hg, map_sub, map_mul, map_natCast]

include hα hχ in
theorem map_completionIdealAway_eq_span : (completionIdealAway T h).map (algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h))) =
    Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter} := by
  rw [map_completionIdealAway]
  have e1 : algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h)) (algebraMap S _ T.uniformizerCharacter) =
      T''.uniformizerCharacter := (uniformizerCharacter_eq T h T'' hα hχ).symm
  rw [e1]
  exact span_pair_eq_of_eq_sub_mul _ _ _ T''.g rfl

include hα hχ in
theorem exists_mul_pow_sub_mem_span (m : ℕ) (s' : AdicCompletion (completionIdealAway T h) (Localization.Away h)) :
    ∃ (s : S) (k : ℕ), s' * toAdicCompletionAway T h h ^ k - toAdicCompletionAway T h s ∈ Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} := by
  obtain ⟨ℓ, hℓ⟩ := exists_sub_algebraMap_mem_map_pow (completionIdealAway T h) (completionIdealAway_fg T h) m s'
  obtain ⟨⟨s, ⟨_, k, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) ℓ
  refine ⟨s, k, ?_⟩
  have hle : ((completionIdealAway T h).map (algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h)))) ^ m ≤
      Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} := by
    rw [map_completionIdealAway_eq_span T h T'' hα hχ]; exact span_pair_pow_le_span_pow _ _ m
  have e2 : toAdicCompletionAway T h s = algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h)) ℓ *
      toAdicCompletionAway T h h ^ k := by
    rw [toAdicCompletionAway_apply, ← hs, map_mul, ← map_pow, toAdicCompletionAway_apply, map_pow]
  rw [e2, show s' * toAdicCompletionAway T h h ^ k - algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h)) ℓ *
      toAdicCompletionAway T h h ^ k = (s' - algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h)) ℓ) *
      toAdicCompletionAway T h h ^ k by ring]
  exact Ideal.mul_mem_right _ _ (hle hℓ)

include hα hg hχ in
theorem exists_pow_mul_mem_span_of_mem_span (m : ℕ) (s : S) (hs : toAdicCompletionAway T h s ∈ Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m}) :
    ∃ N : ℕ, h ^ N * s ∈ Ideal.span {T.boundaryEquation, T.uniformizerCharacter ^ m} := by
  set I : Ideal (Localization.Away h) := (Ideal.span {T.boundaryEquation, T.uniformizerCharacter ^ m}).map (algebraMap S _) with hIdef
  have hcc : completionIdealAway T h = (Ideal.span {T.boundaryEquation, T.uniformizerCharacter}).map (algebraMap S (Localization.Away h)) := by
    rw [completionIdealAway, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    exact span_pair_eq_of_eq_sub_mul _ _ _ (algebraMap S (Localization.Away h) T.g)
      (by rw [ToricAdicChartPair.boundaryEquation, map_sub, map_mul, map_natCast])
  have hI : (completionIdealAway T h) ^ m ≤ I := by
    rw [hcc, ← Ideal.map_pow]; exact Ideal.map_mono (span_pair_pow_le_span_pow _ _ m)
  have hmapI : I.map (algebraMap (Localization.Away h) (AdicCompletion (completionIdealAway T h) (Localization.Away h))) =
      Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} := by
    rw [hIdef, Ideal.map_map, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      boundaryEquation_eq T h T'' hα hg hχ, uniformizerCharacter_eq T h T'' hα hχ, map_pow]
    rfl
  have h1 := mem_of_algebraMap_mem_map_of_pow_le (completionIdealAway T h) (completionIdealAway_fg T h) I m hI (algebraMap S _ s) (by rw [hmapI]; exact hs)
  obtain ⟨⟨j, ⟨_, N, rfl⟩⟩, hj⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers h) (S := Localization.Away h)).1 h1
  rw [← map_mul] at hj
  obtain ⟨⟨_, M, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers h) hj
  refine ⟨M + N, ?_⟩
  have e3 : h ^ (M + N) * s = h ^ M * j := by
    have hc' : h ^ M * (s * h ^ N) = h ^ M * j := hc
    rw [pow_add]; linear_combination hc'
  rw [e3]; exact Ideal.mul_mem_left _ _ j.2

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChartAway
