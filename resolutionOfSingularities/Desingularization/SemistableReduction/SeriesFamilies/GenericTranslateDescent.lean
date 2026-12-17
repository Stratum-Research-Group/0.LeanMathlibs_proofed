import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.IndependentDerivationBound
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

namespace GoodDescendsFromGenericTranslate
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
section
variable {σ : Type} [Finite σ] {τ : SeriesAlgHom k K σ} {z ξ : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem DescentHypotheses.exists_residueBasis_card_le_and_maximalIdeal_span [Desingularization.PerfectBaseField k] (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (H : DescentHypotheses τ z ξ π) (c : Desingularization.LogRegularModels.LogCoordinates ξ (π ξ)) (E : Set K)
    (hEz : E ⊆ Desingularization.LogRegularModels.nonUnits z) (hEs : ∀ f ∈ E, MapsToUnitMultiple z τ f) (hEξ : ∀ a ∈ c.Q, a ≠ 0 → laurentMonomial c.e a ∈ Desingularization.LogRegularModels.spanIn ξ E) :
    ∃ (d' : ℕ) (W' : Fin d' → K), Desingularization.LogRegularModels.IsResidueTranscendenceBasis z W' ∧ IsResidueSeparating z W' ∧ d' ≤ c.c + c.d ∧
      ∃ y' : Fin (c.c + c.d - d') → K, Desingularization.LogRegularModels.nonUnits z = Desingularization.LogRegularModels.spanIn z (E ∪ Set.range y') := by
  classical
  obtain ⟨hloc, -, -, hnoeth, -, -, hess⟩ := hB.pt H.pt
  have : IsLocalRing z := hB.loc_iff.mp hloc
  have : Algebra.FiniteType z (ResidueField z) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId z _) residue_surjective
  have : Algebra.EssFiniteType z (ResidueField z) := Algebra.EssFiniteType.of_finiteType _ _
  have : Algebra.EssFiniteType k (ResidueField z) := Algebra.EssFiniteType.comp k z _
  obtain ⟨d', w, hres, hsep, hwi, hws⟩ := exists_separating_residue_basis k hB z H.pt
  let E' : Set z := {f | (f : K) ∈ E}
  have hmax : ∀ f : z, (f : K) ∈ Desingularization.LogRegularModels.nonUnits z ↔ f ∈ maximalIdeal z := fun f => by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    exact ⟨fun h => h.2, fun h => ⟨f.2, h⟩⟩
  have hE' : E' ⊆ maximalIdeal z := fun f hf => (hmax f).mp (hEz hf)
  obtain ⟨t, D, hP, hkill, hind, y, hy⟩ := exists_independent_derivations_and_maximalIdeal_span (k := k) E' hE' w hwi
  have hbound := H.num_independent_derivations_le hB c E hEs hEz hEξ D hP (fun j f hf => hkill j f hf) hind
  let y' : Fin (c.c + c.d - d') → K := fun i => if h : (i : ℕ) < t then (y ⟨i, h⟩ : K) else 0
  refine ⟨d', fun i => (w i : K), hres, hsep, by omega, y', Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxm : (⟨x, hx.1⟩ : z) ∈ Ideal.span (E' ∪ Set.range y) := by rw [hy]; exact (hmax _).mp hx
    change (⟨x, hx.1⟩ : z) ∈ Submodule.span z (E' ∪ Set.range y) at hxm
    suffices h : ∀ u ∈ Submodule.span z (E' ∪ Set.range y), (u : K) ∈ Desingularization.LogRegularModels.spanIn z (E ∪ Set.range y') from h _ hxm
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with hu | ⟨j, rfl⟩
      · exact subset_span _ _ (Or.inl hu)
      · refine subset_span _ _ (Or.inr ⟨⟨j, by omega⟩, ?_⟩)
        simp [y', j.2]
    | zero => exact zero_mem_span _ _
    | add u v _ _ hu hv => exact add_mem_span hu hv
    | smul r u _ hu => exact mul_mem_span r.2 hu
  · have hsub : E ∪ Set.range y' ⊆ Desingularization.LogRegularModels.nonUnits z := by
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz hf
      · simp only [y']
        split_ifs with h
        · refine (hmax _).mpr ?_
          rw [← hy]; exact Ideal.subset_span (Or.inr ⟨_, rfl⟩)
        · exact ⟨zero_mem z, fun h => h.2.1 rfl⟩
    calc Desingularization.LogRegularModels.spanIn z (E ∪ Set.range y') ⊆ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.nonUnits z) := span_mono hsub
      _ = Desingularization.LogRegularModels.nonUnits z := hB.nonU_add hloc

theorem DescentHypotheses.exists_logCoord_same_cone_of_infinitePerfect [Desingularization.PerfectBaseField k] (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (hQ : MonoidMonomialsAreMonomial k)
    (H : DescentHypotheses τ z ξ π) (c : Desingularization.LogRegularModels.LogCoordinates ξ (π ξ)) :
    ∃ c' : Desingularization.LogRegularModels.LogCoordinates z (π z), ∃ h : c'.r = c.r, ∀ a, a ∈ c'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ c.Q := by
  obtain ⟨e', he'⟩ := H.exists_monomial_coords hB hA hK hQ c
  set E : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)} with hE
  have hEz : E ⊆ Desingularization.LogRegularModels.nonUnits z := by
    rintro f ⟨a, ha, ha0, rfl⟩; exact (he' a ha).2.2 ha0
  have hEs : ∀ f ∈ E, MapsToUnitMultiple z τ f := by
    rintro f ⟨a, ha, -, rfl⟩; exact H.mapsToUnitMultiple_of_mem_monomials hK (he' a ha).1
  have hEξ : ∀ a ∈ c.Q, a ≠ 0 → laurentMonomial c.e a ∈ Desingularization.LogRegularModels.spanIn ξ E := by
    intro a ha ha0
    have h0 : laurentMonomial e' a ≠ 0 := (he' a ha).1.2.1
    have : laurentMonomial c.e a = laurentMonomial c.e a / laurentMonomial e' a * laurentMonomial e' a := by field_simp
    rw [this]; exact mul_mem_span (he' a ha).2.1.1 (subset_span _ _ ⟨a, ha, ha0, rfl⟩)
  obtain ⟨d', W', hres, hsep, hd, y', hmaxl⟩ := H.exists_residueBasis_card_le_and_maximalIdeal_span hB c E hEz hEs hEξ
  obtain ⟨a₀, ha₀, hord, hrad₀⟩ := c.bdry
  have hm₀ := (hQ K π ξ (H.isPoint_localization hB) (H.localization_ideal_subset hB) c a₀ ha₀).1
  have hb : Desingularization.LogRegularModels.radical z (π z) = Desingularization.LogRegularModels.radical z {laurentMonomial e' a₀} :=
    H.radical_eq_radical_singleton hB hK hm₀.1 (he' a₀ ha₀).1 (he' a₀ ha₀).2.1 hrad₀
  refine ⟨(⟨c.r, c.c + c.d - d', d', e', c.Q, y', W', c.fg, c.sat, c.gen, hmaxl, hres, hsep, ?_,
    ⟨a₀, ha₀, hord, hb⟩⟩ : Desingularization.LogRegularModels.LogCoordinates z (π z)), rfl, fun a => Iff.rfl⟩
  rw [c.dim]; congr 1; omega

end
end GoodDescendsFromGenericTranslate

open Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate in
theorem goodDescendsFromGenericTranslate_of_infinitePerfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k)
    (hQ : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) : GoodDescendsFromGenericTranslate k := by
  intro K _ _ σ _ τ z ξ π hmove hpt hkeep hgen hsub hne hext hrad
  have H : DescentHypotheses τ z ξ π := ⟨hmove, hpt, hkeep, hgen, hsub, hne, hext, hrad⟩
  exact ⟨fun m hm => H.exists_monomial_div_isUnit_of_mem_monomials hB hA hK hm, fun m hm => H.mem_monomials_and_isUnit_iff hB hK hm, H.span_nonUnit_monomials_inter_eq hB hA hK,
    fun c => H.exists_logCoord_same_cone_of_infinitePerfect hB hA hK hQ c⟩

end Desingularization.SemistableReduction.BallFamilies
