import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.IndependentDerivations
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisLiftExistence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DerivationCountBound
open MvPowerSeries IsLocalRing
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

namespace GoodnessDescendsFromGenericTranslate
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.exists_isResiduePBasisLift_nonUnitsIn_eq_spanIn [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) (c : LogCoordinates ξ (π ξ)) (E : Set K)
    (hEz : E ⊆ nonUnitsIn z) (hEs : ∀ f ∈ E, IsUnitMultiple z τ f) (hEξ : ∀ a ∈ c.Q, a ≠ 0 → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a ∈ spanIn ξ E) :
    ∃ (d' : ℕ) (W' : Fin d' → K), IsResiduePBasisLift z W' ∧ d' ≤ c.c + c.d ∧
      ∃ y' : Fin (c.c + c.d - d') → K, nonUnitsIn z = spanIn z (E ∪ Set.range y') := by
  classical
  obtain ⟨hloc, -, -, hnoeth, -, -, -⟩ := hB.pt H.pt
  have : IsLocalRing z := hB.loc_iff.mp hloc
  haveI := hnoeth
  obtain ⟨d', w, hres, hpb⟩ := exists_isResiduePBasisLift_isPBasis k hB z H.pt
  obtain ⟨hcz, -, hpr⟩ := charP_ringExpChar_and_prime (k := k) z Empty
  haveI : Fact (ringExpChar K).Prime := ⟨hpr⟩
  haveI := hcz
  let E' : Set z := {f | (f : K) ∈ E}
  have hmax : ∀ f : z, (f : K) ∈ nonUnitsIn z ↔ f ∈ maximalIdeal z := fun f => by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    exact ⟨fun h => h.2, fun h => ⟨f.2, h⟩⟩
  have hE' : E' ⊆ maximalIdeal z := fun f hf => (hmax f).mp (hEz hf)
  obtain ⟨t, D, hadd, hleib, hkill, hind, y, hy⟩ := exists_independent_derivations_of_isPBasis (ringExpChar K) E' hE' w hpb
  have hbound := H.card_derivations_le_numFreeParams_add_numResidueLifts hB c E hEs hEz hEξ D (fun j => ⟨hadd j, hleib j⟩) (fun j f hf => hkill j f hf) hind
  let y' : Fin (c.c + c.d - d') → K := fun i => if h : (i : ℕ) < t then (y ⟨i, h⟩ : K) else 0
  refine ⟨d', fun i => (w i : K), hres, by omega, y', Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxm : (⟨x, hx.1⟩ : z) ∈ Ideal.span (E' ∪ Set.range y) := by rw [hy]; exact (hmax _).mp hx
    change (⟨x, hx.1⟩ : z) ∈ Submodule.span z (E' ∪ Set.range y) at hxm
    suffices h : ∀ u ∈ Submodule.span z (E' ∪ Set.range y), (u : K) ∈ spanIn z (E ∪ Set.range y') from h _ hxm
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with hu | ⟨j, rfl⟩
      · exact subset_spanIn _ _ (Or.inl hu)
      · refine subset_spanIn _ _ (Or.inr ⟨⟨j, by omega⟩, ?_⟩)
        simp [y', j.2]
    | zero => exact zero_mem_spanIn _ _
    | add u v _ _ hu hv => exact add_mem_spanIn hu hv
    | smul r u _ hu => exact mul_mem_spanIn r.2 hu
  · have hsub : E ∪ Set.range y' ⊆ nonUnitsIn z := by
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz hf
      · simp only [y']
        split_ifs with h
        · refine (hmax _).mpr ?_
          rw [← hy]; exact Ideal.subset_span (Or.inr ⟨_, rfl⟩)
        · exact ⟨zero_mem z, fun h => h.2.1 rfl⟩
    calc spanIn z (E ∪ Set.range y') ⊆ spanIn z (nonUnitsIn z) := spanIn_mono hsub
      _ = nonUnitsIn z := hB.nonU_add hloc

theorem DescentHypotheses.exists_logCoordinates_numMonomials_eq_and_monoid_eq [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hQ : MonomialsMemMono k)
    (H : DescentHypotheses τ z ξ π) (c : LogCoordinates ξ (π ξ)) :
    ∃ c' : LogCoordinates z (π z), ∃ h : c'.r = c.r, ∀ a, a ∈ c'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ c.Q := by
  obtain ⟨e', he'⟩ := H.exists_units_laurentMonomial_mem_monomials hB hA hK hQ c
  set E : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)} with hE
  have hEz : E ⊆ nonUnitsIn z := by
    rintro f ⟨a, ha, ha0, rfl⟩; exact (he' a ha).2.2 ha0
  have hEs : ∀ f ∈ E, IsUnitMultiple z τ f := by
    rintro f ⟨a, ha, -, rfl⟩; exact H.isUnitMultiple_of_mem_monomials hK (he' a ha).1
  have hEξ : ∀ a ∈ c.Q, a ≠ 0 → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a ∈ spanIn ξ E := by
    intro a ha ha0
    have h0 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a ≠ 0 := (he' a ha).1.2.1
    have : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a = Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a / Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a * Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a := by field_simp
    rw [this]; exact mul_mem_spanIn (he' a ha).2.1.1 (subset_spanIn _ _ ⟨a, ha, ha0, rfl⟩)
  obtain ⟨d', W', hres, hd, y', hmaxl⟩ := H.exists_isResiduePBasisLift_nonUnitsIn_eq_spanIn hB c E hEz hEs hEξ
  obtain ⟨a₀, ha₀, hord, hrad₀⟩ := c.bdry
  have hm₀ := (hQ K π ξ (H.isPoint_localization hB) (H.ideal_subset_localization hB) c a₀ ha₀).1
  have hb : radicalIn z (π z) = radicalIn z {Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e' a₀} :=
    H.radicalIn_eq_radicalIn_singleton hB hK hm₀.1 (he' a₀ ha₀).1 (he' a₀ ha₀).2.1 hrad₀
  have hdim : c.r + (c.c + c.d - d') + d' = c.r + c.c + c.d := by omega
  refine ⟨(⟨c.r, c.c + c.d - d', d', e', c.Q, y', W', c.fg, c.sat, c.gen, hmaxl, hres, hdim ▸ c.dim,
    ⟨a₀, ha₀, hord, hb⟩⟩ : LogCoordinates z (π z)), rfl, fun a => Iff.rfl⟩

end
end GoodnessDescendsFromGenericTranslate

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate in
theorem goodnessDescendsFromGenericTranslate_of_preservationProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k)
    (hQ : BirationalSubalgebras.LogCharts.MonomialsMemMono k) : GoodnessDescendsFromGenericTranslate k := by
  intro K _ _ σ _ τ z ξ π hmove hpt hkeep hgen hsub hne hext hrad
  have H : DescentHypotheses τ z ξ π := ⟨hmove, hpt, hkeep, hgen, hsub, hne, hext, hrad⟩
  exact ⟨fun m hm => H.exists_monomials_div_isUnitIn hB hA hK hm, fun m hm => H.mem_monomials_and_isUnitIn_iff hB hK hm, H.spanIn_monomials_nonUnitsIn_inter_eq hB hA hK,
    fun c => H.exists_logCoordinates_numMonomials_eq_and_monoid_eq hB hA hK hQ c⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
