import Mathlib
import Desingularization.SemistableReduction.LogChartAlgebra.KrullAkizuki
import Desingularization.Statements
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ArcLifting

open IsLocalRing

variable {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D]

theorem exists_discreteValuationRing_dominating (M : Ideal D) [M.IsMaximal] (T : D) (hT0 : T ≠ 0) (hT : T ∈ M) :
    ∃ V : ValuationSubring (FractionRing D), IsDiscreteValuationRing V ∧
      (∀ d, algebraMap D (FractionRing D) d ∈ V) ∧
      ∀ d ∈ M, V.valuation (algebraMap D (FractionRing D) d) < 1 := by
  classical
  set f : D →+* FractionRing D := algebraMap D (FractionRing D) with hf
  have hinj : Function.Injective f := IsFractionRing.injective D (FractionRing D)
  let A : Subring (FractionRing D) := f.range
  have hbij : Function.Bijective f.rangeRestrict :=
    ⟨fun x y h => hinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let e : D ≃+* A := RingEquiv.ofBijective f.rangeRestrict hbij
  haveI : IsNoetherianRing A := isNoetherianRing_of_ringEquiv D e
  have hA : Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion.GeneratesFractionField A := by
    intro z
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors D) z
    refine ⟨f c, ⟨c, rfl⟩, f d, ⟨d, rfl⟩, ?_, ?_⟩
    · exact (map_ne_zero_iff f hinj).mpr (nonZeroDivisors.coe_ne_zero d)
    · rw [mul_comm]; exact hcd
  have hI : M.map (e : D →+* A) ≠ ⊤ := (Ideal.map_isMaximal_of_equiv e (p := M)).ne_top
  obtain ⟨V₀, hAV₀, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (M.map (e : D →+* A)) hI
  have hM0 : ∀ d ∈ M, V₀.valuation (f d) < 1 := fun d hd =>
    (V₀.mem_nonunits_iff).mp (hsub ⟨e d, Ideal.mem_map_of_mem _ hd, rfl⟩)
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian M : M.FG)
  have hTS : ∀ t ∈ insert (f T) (S.image f), V₀.valuation t < 1 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hM0 T hT
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact hM0 s (hS ▸ Submodule.subset_span hs)
  obtain ⟨V, hV, hAV, hVT⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion.exists_dvr_valuation_lt_one_of_finset
      A hA V₀ hAV₀ _ hTS (f T) (Finset.mem_insert_self _ _) ((map_ne_zero_iff f hinj).mpr hT0)
  refine ⟨V, hV, fun d => hAV ⟨d, rfl⟩, ?_⟩
  intro d hd
  rw [← hS] at hd
  induction hd using Submodule.span_induction with
  | mem x hx => exact hVT _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hx))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Valuation.map_add_lt _ hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, Valuation.map_mul]
    calc V.valuation (f a) * V.valuation (f x) ≤ 1 * V.valuation (f x) :=
          by gcongr; exact V.valuation_le_one ⟨f a, hAV ⟨a, rfl⟩⟩
      _ < 1 := by rw [one_mul]; exact hx

end Desingularization.FunctorialResolution.FormalTubes.ArcLifting
