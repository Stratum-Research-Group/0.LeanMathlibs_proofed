import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.CompletionEmbedding
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  (E : IntermediateField k Ω)

noncomputable def henselizationField : Subfield (completion w) := (E.toSubfield.map (inclusion w)).topologicalClosure

theorem embedding_mem (x : Ω) (hx : x ∈ E) : inclusion w x ∈ henselizationField w E :=
  Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)

theorem mem_closure_of_mem {c : Ω} (hc : inclusion w c ∈ henselizationField w E) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ e ∈ E, w (c - e) < ε := by
  intro ε hε
  have hc' : inclusion w c ∈ closure ((E.toSubfield.map (inclusion w) : Subfield (completion w)) : Set (completion w)) := hc
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hc' ε (by exact_mod_cast hε)
  obtain ⟨e, he, rfl⟩ := Subfield.mem_map.1 hy
  refine ⟨e, he, ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_embedding] at hd
  exact_mod_cast hd

noncomputable def comparisonMap : E →+* henselizationField w E :=
  ((inclusion w).comp (algebraMap E Ω)).codRestrict (henselizationField w E) (fun x => embedding_mem w E x x.2)

theorem algebraMap_comp_fieldHom :
    (algebraMap (henselizationField w E) (completion w)).comp (comparisonMap w E) = (inclusion w).comp (algebraMap E Ω) := by
  ext x; rfl

theorem aeval_map_fieldHom (P : E[X]) (x : Ω) : aeval (inclusion w x) (P.map (comparisonMap w E)) = inclusion w (aeval x P) := by
  rw [aeval_def, eval₂_map, algebraMap_comp_fieldHom, ← hom_eval₂, ← aeval_def]

theorem minpoly_eq [IsAlgClosed Ω] (hE : henselization w E = (E : Set Ω)) {a : Ω} (ha : IsSeparable E a) :
    minpoly (henselizationField w E) (inclusion w a) = (minpoly E a).map (comparisonMap w E) := by
  have hai : IsIntegral E a := ha.isIntegral
  have hfm : (minpoly E a).Monic := minpoly.monic hai
  have hroot : aeval (inclusion w a) ((minpoly E a).map (comparisonMap w E)) = 0 := by
    rw [aeval_map_fieldHom, minpoly.aeval, map_zero]
  have hβ : IsIntegral (henselizationField w E) (inclusion w a) := ⟨_, hfm.map _, hroot⟩
  have hgf : minpoly (henselizationField w E) (inclusion w a) ∣ (minpoly E a).map (comparisonMap w E) := minpoly.dvd _ _ hroot
  have hgm : (minpoly (henselizationField w E) (inclusion w a)).Monic := minpoly.monic hβ
  set g := minpoly (henselizationField w E) (inclusion w a) with hg
  set f := minpoly E a with hf
  let ψ : separableClosure E Ω →+* completion w := (inclusion w).comp (algebraMap _ Ω)
  set gK := g.map (algebraMap (henselizationField w E) (completion w)) with hgK
  have hfK : (f.map (comparisonMap w E)).map (algebraMap (henselizationField w E) (completion w)) =
      (f.map (algebraMap E Ω)).map (inclusion w) := by
    rw [Polynomial.map_map, Polynomial.map_map, algebraMap_comp_fieldHom]
  have hsplΩ : (f.map (algebraMap E Ω)).Splits := IsAlgClosed.splits _
  have hdvdK : gK ∣ (f.map (algebraMap E Ω)).map (inclusion w) := hfK ▸ Polynomial.map_dvd _ hgf
  have hne : (f.map (algebraMap E Ω)).map (inclusion w) ≠ 0 := by
    rw [Polynomial.map_map]; exact (hfm.map _).ne_zero
  have hsplK : gK.Splits := (hsplΩ.map (inclusion w)).of_dvd hne hdvdK
  have hlift : gK ∈ lifts ψ := by
    rw [hsplK.eq_prod_roots_of_monic (hgm.map _), lifts_iff_liftsRing]
    refine Subring.multiset_prod_mem _ _ ?_
    intro q hq
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hq
    have hs' : s ∈ ((f.map (algebraMap E Ω)).map (inclusion w)).roots := by
      have h1 := (mem_roots (hgm.map _).ne_zero).1 hs
      obtain ⟨q', hq'⟩ := hdvdK
      rw [mem_roots hne, IsRoot.def, hq', eval_mul, h1.eq_zero, zero_mul]
    rw [hsplΩ.roots_map] at hs'
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hs'
    have hrf : aeval r f = 0 := by
      rw [mem_roots (hfm.map _).ne_zero, IsRoot.def, eval_map_algebraMap] at hr; exact hr
    have hrsep : r ∈ separableClosure E Ω := by
      rw [mem_separableClosure_iff, IsSeparable,
        ← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) hrf hfm]
      exact ha
    have : inclusion w r = ψ ⟨r, hrsep⟩ := rfl
    rw [this]
    exact sub_mem ((lifts_iff_liftsRing ψ _).1 (X_mem_lifts ψ))
      ((lifts_iff_liftsRing ψ _).1 (C_mem_lifts ψ _))
  have hcoef : ∀ n, gK.coeff n ∈ Set.range ((algebraMap (henselizationField w E) (completion w)).comp (comparisonMap w E)) := by
    intro n
    obtain ⟨r, hr⟩ := (lifts_iff_coeff_lifts _).1 hlift n
    have hrE : (r : Ω) ∈ henselization w E := by
      refine ⟨(mem_separableClosure_iff).1 r.2, mem_closure_of_mem w E ?_⟩
      have : inclusion w r = gK.coeff n := hr
      rw [this, hgK, coeff_map]; exact (g.coeff n).2
    rw [hE] at hrE
    exact ⟨⟨r, hrE⟩, by rw [algebraMap_comp_fieldHom]; exact hr⟩
  obtain ⟨H, hH⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 hcoef)
  have hHg : H.map (comparisonMap w E) = g := by
    apply Polynomial.map_injective (algebraMap (henselizationField w E) (completion w))
      (algebraMap (henselizationField w E) (completion w)).injective
    rw [Polynomial.map_map, hH]
  have hHa : aeval a H = 0 := by
    apply (inclusion w).injective
    rw [← aeval_map_fieldHom, hHg, hg, minpoly.aeval, map_zero]
  have hfH : f ∣ H := minpoly.dvd _ _ hHa
  have h2 : f.map (comparisonMap w E) ∣ g := hHg ▸ Polynomial.map_dvd _ hfH
  exact eq_of_monic_of_associated hgm (hfm.map _) (associated_of_dvd_dvd hgf h2)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry
