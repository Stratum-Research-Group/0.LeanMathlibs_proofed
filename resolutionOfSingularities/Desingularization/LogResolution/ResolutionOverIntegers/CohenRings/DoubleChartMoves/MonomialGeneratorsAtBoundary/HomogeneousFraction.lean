import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.UntiltFields.HomogeneousFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness.HomogeneousFraction (exists_mul_eq_of_mem_localizationAt isUnitIn_localizationAt_of_not_mem eq_zero_of_sum_eq_zero_of_iSupIndep)

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsHomogeneousFraction : ExistsHomogeneousFraction Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ F₀ j X' V R D w h hR hw
  classical
  obtain ⟨𝔭, h𝔭, hRe⟩ := D.mem
  obtain ⟨x, y, hy, hxy⟩ := exists_mul_eq_of_mem_localizationAt _ _ h𝔭 (hRe ▸ hR)
  have hx' : ((x : D.c.A) : K') ∈ ⨆ l, X'.F.G.pc l ⊓ Subalgebra.toSubmodule D.c.A := D.inv x.2
  have hy' : ((y : D.c.A) : K') ∈ ⨆ l, X'.F.G.pc l ⊓ Subalgebra.toSubmodule D.c.A := D.inv y.2
  obtain ⟨f, hf, hfx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx'
  obtain ⟨g, hg, hgy⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hy'
  have hfA : ∀ i, f i ∈ D.c.A := fun i => (hf i).2
  have hgA : ∀ i, g i ∈ D.c.A := fun i => (hg i).2
  obtain ⟨w', hw'⟩ : ∃ w', (⟨g w', hgA w'⟩ : D.c.A) ∉ 𝔭 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hy
    have hys : y = ∑ i ∈ g.support, (⟨g i, hgA i⟩ : D.c.A) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum, ← hgy]; rfl)
    rw [hys]
    exact Ideal.sum_mem _ (fun i _ => hne i)
  have hU := isUnitIn_localizationAt_of_not_mem _ _ hw'
  rw [← hRe] at hU
  refine ⟨w', ⟨f (w + w'), hfA _⟩, ⟨g w', hgA w'⟩, (hf _).1, (hg w').1, hU, ?_⟩
  set d : (Fin (j + 1) → ℤ) → K' := fun m => f m - h * g (m - w) with hd
  have hdm : ∀ m, d m ∈ X'.F.G.pc m := by
    intro m
    refine Submodule.sub_mem _ (hf m).1 ?_
    have := X'.F.G.mul w (m - w) h _ hw (hg (m - w)).1
    rwa [add_sub_cancel] at this
  set F : Finset (Fin (j + 1) → ℤ) := insert (w + w') (f.support ∪ g.support.image (· + w)) with hF
  have hsf : ∑ m ∈ F, f m = ((x : D.c.A) : K') := by
    rw [← hfx, Finsupp.sum]
    symm
    refine Finset.sum_subset (fun m hm => Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
      (fun m _ hm => ?_)
    rw [Finsupp.notMem_support_iff.mp hm]
  have hsg : ∑ m ∈ F, g (m - w) = ((y : D.c.A) : K') := by
    have himg : ∑ m ∈ g.support.image (· + w), g (m - w) = ∑ l ∈ g.support, g l := by
      rw [Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy)]
      exact Finset.sum_congr rfl fun x _ => by rw [add_sub_cancel_right]
    rw [← hgy, Finsupp.sum, ← himg]
    symm
    refine Finset.sum_subset (fun m hm => Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))
      (fun m _ hm => ?_)
    have : m - w ∉ g.support := fun h' => hm (Finset.mem_image.mpr ⟨m - w, h', sub_add_cancel m w⟩)
    rw [Finsupp.notMem_support_iff.mp this]
  have hsum : ∑ m ∈ F, d m = 0 := by
    simp only [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsf, hsg, hxy, sub_self]
  have key := eq_zero_of_sum_eq_zero_of_iSupIndep X'.F.G.indep F d hdm hsum (Finset.mem_insert_self _ _)
  simp only [hd, sub_eq_zero, add_sub_cancel_left] at key
  show h = f (w + w') / g w'
  rw [key, mul_div_cancel_right₀ _ hU.2.1]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
