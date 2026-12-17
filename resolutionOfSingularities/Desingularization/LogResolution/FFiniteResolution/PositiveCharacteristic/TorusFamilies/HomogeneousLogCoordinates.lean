import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NonUnitGenerators
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogeneousBaseUnits
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisLift
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsHomogeneousLogCoord (hB : SubalgebraSpecProperties k) (hGr : GradedSubalgebraProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) :
    ExistsHomogeneousLogCoord k := by
  intro K _ _ j Gr π A R S hA hGA hR hmax hSA hShom hS0 hπ c
  obtain ⟨hlocR, hloc⟩ := hB.spec_iff.1 hR
  have hAR : A ≤ R := hloc.1
  have : IsLocalRing R := hB.loc_iff.1 hlocR
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have : IsNoetherianRing R := (hB.pt hpt).2.2.2.1
  obtain ⟨e', he'hom, he'u⟩ := exists_isHomogeneous_baseUnits_of_spanIn hB hT hK hMonomialsMemMono Gr π A R S hA hGA hR hSA hShom hS0 hπ c
  set Mk : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)}
  set Mk' : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)}
  have htr : ∀ Y : Set K, spanIn R (Mk ∪ Y) = spanIn R (Mk' ∪ Y) := by
    intro Y
    apply spanIn_eq_of_subset_of_subset
    · rintro f (⟨a, ha, ha0, rfl⟩ | hf)
      · have hmem : LogCharts.laurentMonomial e' a ∈ spanIn R (Mk' ∪ Y) :=
          subset_spanIn R _ (Or.inl ⟨a, ha, ha0, rfl⟩)
        have := mul_mem_spanIn (he'u a).1 hmem
        rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero e' a)] at this
      · exact subset_spanIn R _ (Or.inr hf)
    · rintro f (⟨a, ha, ha0, rfl⟩ | hf)
      · have hmem : LogCharts.laurentMonomial c.e a ∈ spanIn R (Mk ∪ Y) :=
          subset_spanIn R _ (Or.inl ⟨a, ha, ha0, rfl⟩)
        have := mul_mem_spanIn (isUnitIn_inv (he'u a)).1 hmem
        rwa [inv_div, div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a)] at this
      · exact subset_spanIn R _ (Or.inr hf)
  have hmaxl' : nonUnitsIn R = spanIn R (Mk' ∪ Set.range c.y) := c.maxl.trans (htr _)
  set Hk : Set K := {f | f ∈ A ∧ f ∈ nonUnitsIn R ∧ IsHomogeneous Gr f}
  have hM' : Mk' ⊆ nonUnitsIn R := fun f hf => by
    rw [hmaxl']; exact subset_spanIn R _ (Or.inl hf)
  have hy : ∀ i, c.y i ∈ nonUnitsIn R := fun i => by
    rw [hmaxl']; exact subset_spanIn R _ (Or.inr ⟨i, rfl⟩)
  obtain ⟨y', hy'H, hy'span⟩ :=
    exists_nonUnitsIn_eq_spanIn_union_of_mem R Mk' Hk c.y hM' (fun f hf => hf.2.1) hy hmaxl' hmax
  obtain ⟨T, hTfin, hThom, hAT⟩ := hGr.gens hGA hA.1
  set Tf := hTfin.toFinset
  have hTf : (Tf : Set K) = T := hTfin.coe_toFinset
  have hTA : Algebra.adjoin k (Tf : Set K) ≤ R := by
    rw [hTf, ← hAT]; exact hAR
  have hloc' : ∀ x ∈ R, ∃ a ∈ Algebra.adjoin k (Tf : Set K), ∃ b ∈ Algebra.adjoin k (Tf : Set K),
      IsUnitIn R b ∧ x = a / b := by
    rw [hTf, ← hAT]; exact hloc.2
  have hgen := adjoin_residue_generators_eq_top R Tf hTA hloc'
  have hp1 : 1 < ringExpChar K := c.dim.1
  have hkK : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  haveI : Fact (ringExpChar K).Prime := ⟨(Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hp1).1⟩
  haveI : CharP k (ringExpChar k) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos).2
  haveI : CharP (IsLocalRing.ResidueField R) (ringExpChar K) := by
    rw [hkK]
    exact charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField R)).injective _
  have hSR : (Tf : Set K) ⊆ R := fun t ht => hTA (Algebra.subset_adjoin ht)
  have hgenE : ∀ E : Subfield (IsLocalRing.ResidueField R),
      Set.range (algebraMap k (IsLocalRing.ResidueField R)) ⊆ E →
      (∀ s (hs : s ∈ (Tf : Set K)), IsLocalRing.residue R ⟨s, hSR hs⟩ ∈ E) → ∀ x, x ∈ E := by
    intro E hkE hTE x
    let E' : IntermediateField k (IsLocalRing.ResidueField R) :=
      { E with algebraMap_mem' := fun a => hkE ⟨a, rfl⟩ }
    have hle : IntermediateField.adjoin k (Set.range fun t : {x // x ∈ Tf} =>
        IsLocalRing.residue R ⟨t.1, hTA (Algebra.subset_adjoin t.2)⟩) ≤ E' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact hTE t.1 t.2
    rw [hgen] at hle
    exact hle (IntermediateField.mem_top (x := x))
  obtain ⟨W', hW'T, hres'⟩ := exists_isResiduePBasisLift_mem R c.W c.res (Tf : Set K) hSR hgenE
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := c.bdry
  have hrad' : radicalIn R (π R) = radicalIn R {((∏ i, e' i ^ a₀ i : Kˣ) : K)} := by
    rw [hrad]
    have hsp : spanIn R {LogCharts.laurentMonomial c.e a₀} = spanIn R {LogCharts.laurentMonomial e' a₀} := by
      apply spanIn_eq_of_subset_of_subset
      · intro f hf
        rw [Set.mem_singleton_iff.1 hf]
        have := mul_mem_spanIn (he'u a₀).1
          (subset_spanIn R {LogCharts.laurentMonomial e' a₀} (Set.mem_singleton _))
        rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero e' a₀)] at this
      · intro f hf
        rw [Set.mem_singleton_iff.1 hf]
        have := mul_mem_spanIn (isUnitIn_inv (he'u a₀)).1
          (subset_spanIn R {LogCharts.laurentMonomial c.e a₀} (Set.mem_singleton _))
        rwa [inv_div, div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a₀)] at this
    ext f
    exact ⟨fun ⟨hf, n, hn⟩ => ⟨hf, n, (congrArg (f ^ n ∈ ·) hsp).mp hn⟩,
      fun ⟨hf, n, hn⟩ => ⟨hf, n, (congrArg (f ^ n ∈ ·) hsp).mpr hn⟩⟩
  let c' : LogCoordinates R (π R) :=
    { r := c.r, c := c.c, d := c.d, e := e', Q := c.Q, y := y', W := W', fg := c.fg,
      sat := c.sat, gen := c.gen, maxl := hy'span, res := hres', dim := c.dim,
      bdry := ⟨a₀, ha₀, hcof, hrad'⟩ }
  refine ⟨c', he'hom, fun i => ?_, fun i => ?_, rfl, fun a => ?_⟩
  · rcases hy'H i with h | h
    · exact h.2.2
    · show IsHomogeneous Gr (y' i)
      rw [h]
      exact ⟨0, (Gr.pc 0).zero_mem⟩
  · show IsHomogeneous Gr (W' i)
    rcases hW'T i with h | ⟨a, ha⟩
    · exact hThom _ (by rw [← hTf]; exact h)
    · rw [← ha, Algebra.algebraMap_eq_smul_one]
      exact ⟨0, (Gr.pc 0).smul_mem a Gr.one⟩
  · simp [c']

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
