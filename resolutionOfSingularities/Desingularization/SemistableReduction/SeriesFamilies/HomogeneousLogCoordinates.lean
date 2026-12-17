import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
import Desingularization.SemistableReduction.SeriesFamilies.NonUnitsSpanDecomposition
import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousUnits
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.Families.CotangentGenerators
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsHomogeneousLogCoord_of_torusPresentations (hB : SubalgebraSpectrumProperties k) (hGr : GradingProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) :
    ExistsHomogeneousLogCoord k := by
  intro K _ _ j Gr π A R S hA hGA hR hmax hSA hShom hS0 hπ c
  obtain ⟨hlocR, hloc⟩ := hB.spec_iff.1 hR
  have hAR : A ≤ R := hloc.1
  have : IsLocalRing R := hB.loc_iff.1 hlocR
  have hpt : IsPoint R := ⟨A, hA, hR⟩
  have : IsNoetherianRing R := (hB.pt hpt).2.2.2.1
  obtain ⟨e', he'hom, he'u⟩ := exists_homogeneous_units_laurentMonomial_div_isUnitIn hB hT hK hMonoidMonomialsAreMonomial Gr π A R S hA hGA hR hSA hShom hS0 hπ c
  set Mk : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)}
  set Mk' : Set K := {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)}
  have htr : ∀ Y : Set K, Desingularization.LogRegularModels.spanIn R (Mk ∪ Y) = Desingularization.LogRegularModels.spanIn R (Mk' ∪ Y) := by
    intro Y
    apply spanIn_eq_of_subset_of_subset
    · rintro f (⟨a, ha, ha0, rfl⟩ | hf)
      · have hmem : LogCharts.laurentMonomial e' a ∈ Desingularization.LogRegularModels.spanIn R (Mk' ∪ Y) := subset_spanIn R _ (Or.inl ⟨a, ha, ha0, rfl⟩)
        have := mul_mem_spanIn (he'u a).1 hmem
        rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero e' a)] at this
      · exact subset_spanIn R _ (Or.inr hf)
    · rintro f (⟨a, ha, ha0, rfl⟩ | hf)
      · have hmem : LogCharts.laurentMonomial c.e a ∈ Desingularization.LogRegularModels.spanIn R (Mk ∪ Y) := subset_spanIn R _ (Or.inl ⟨a, ha, ha0, rfl⟩)
        have := mul_mem_spanIn (isUnitIn_inv (he'u a)).1 hmem
        rwa [inv_div, div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a)] at this
      · exact subset_spanIn R _ (Or.inr hf)
  have hmaxl' : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Mk' ∪ Set.range c.y) := c.maxl.trans (htr _)
  set Hk : Set K := {f | f ∈ A ∧ f ∈ Desingularization.LogRegularModels.nonUnits R ∧ IsHomogeneous Gr f}
  have hM' : Mk' ⊆ Desingularization.LogRegularModels.nonUnits R := fun f hf => by rw [hmaxl']; exact subset_spanIn R _ (Or.inl hf)
  have hy : ∀ i, c.y i ∈ Desingularization.LogRegularModels.nonUnits R := fun i => by rw [hmaxl']; exact subset_spanIn R _ (Or.inr ⟨i, rfl⟩)
  obtain ⟨y', hy'H, hy'span⟩ := exists_nonUnits_eq_spanIn_union_of_mem_or_zero R Mk' Hk c.y hM' (fun f hf => hf.2.1) hy hmaxl' hmax
  obtain ⟨T, hTfin, hThom, hAT⟩ := hGr.gens hGA hA.1
  set Tf := hTfin.toFinset
  have hTf : (Tf : Set K) = T := hTfin.coe_toFinset
  have hTA : Algebra.adjoin k (Tf : Set K) ≤ R := by rw [hTf, ← hAT]; exact hAR
  have hloc' : ∀ x ∈ R, ∃ a ∈ Algebra.adjoin k (Tf : Set K), ∃ b ∈ Algebra.adjoin k (Tf : Set K),
      Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b := by
    rw [hTf, ← hAT]; exact hloc.2
  have hgen := adjoin_residue_generators_eq_top R Tf hTA hloc'
  obtain ⟨d', W', hW'T, htr', hres', hsep'⟩ :=
    exists_residueBasis_subset_of_adjoin_residue_eq_top R Tf (fun t ht => hTA (Algebra.subset_adjoin ht)) hgen
  have hd : d' = c.d := by
    have h1 := trdeg_residueField_eq_of_isResidueBasis R c.W c.res
    rw [htr'] at h1
    exact_mod_cast h1
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := c.bdry
  have hrad' : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i, e' i ^ a₀ i : Kˣ) : K)} := by
    rw [hrad]
    have hsp : Desingularization.LogRegularModels.spanIn R {LogCharts.laurentMonomial c.e a₀} = Desingularization.LogRegularModels.spanIn R {LogCharts.laurentMonomial e' a₀} := by
      apply spanIn_eq_of_subset_of_subset
      · intro f hf; rw [Set.mem_singleton_iff.1 hf]
        have := mul_mem_spanIn (he'u a₀).1 (subset_spanIn R {LogCharts.laurentMonomial e' a₀} (Set.mem_singleton _))
        rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero e' a₀)] at this
      · intro f hf; rw [Set.mem_singleton_iff.1 hf]
        have := mul_mem_spanIn (isUnitIn_inv (he'u a₀)).1 (subset_spanIn R {LogCharts.laurentMonomial c.e a₀} (Set.mem_singleton _))
        rwa [inv_div, div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a₀)] at this
    ext f
    exact ⟨fun ⟨hf, n, hn⟩ => ⟨hf, n, (congrArg (f ^ n ∈ ·) hsp).mp hn⟩,
      fun ⟨hf, n, hn⟩ => ⟨hf, n, (congrArg (f ^ n ∈ ·) hsp).mpr hn⟩⟩
  let c' : Desingularization.LogRegularModels.LogCoordinates R (π R) :=
    { r := c.r, c := c.c, d := d', e := e', Q := c.Q, y := y', W := W', fg := c.fg, sat := c.sat,
      gen := c.gen, maxl := hy'span, res := hres', sep := hsep', dim := by rw [c.dim, hd],
      bdry := ⟨a₀, ha₀, hcof, hrad'⟩ }
  refine ⟨c', he'hom, fun i => ?_, fun i => ?_, rfl, fun a => ?_⟩
  · rcases hy'H i with h | h
    · exact h.2.2
    · show IsHomogeneous Gr (y' i); rw [h]; exact ⟨0, (Gr.pc 0).zero_mem⟩
  · show IsHomogeneous Gr (W' i)
    exact hThom _ (by rw [← hTf]; exact hW'T i)
  · simp [c']

end Desingularization.SemistableReduction.BallFamilies
