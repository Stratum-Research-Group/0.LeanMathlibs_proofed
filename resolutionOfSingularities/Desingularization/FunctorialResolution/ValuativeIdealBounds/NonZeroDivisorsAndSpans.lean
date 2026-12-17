import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NonZeroDivisorGenerators
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma adjoin_union_adjoin (X₀ s : Set K) :
    Algebra.adjoin A (X₀ ∪ s) = Algebra.adjoin A ((Algebra.adjoin A X₀ : Set K) ∪ s) := by
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.union_subset_union_left s Algebra.subset_adjoin)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact Algebra.adjoin_mono Set.subset_union_left
    · exact Set.subset_union_right.trans Algebra.subset_adjoin

lemma adjoin_union_finite_fg {X₀ s : Set K} (h : (Algebra.adjoin A X₀).FG) (hs : s.Finite) :
    (Algebra.adjoin A (X₀ ∪ s)).FG := by
  rw [Algebra.adjoin_union]
  exact h.sup (Subalgebra.fg_def.2 ⟨s, hs, rfl⟩)

lemma blowupChart_fg (hFG : IntegralClosureFiniteType.{u}) (k : Type u) [Field k] [PerfectField k] [Algebra k A]
    [IsLocalization (nonZeroDivisors A) K] (hft : Algebra.FiniteType k A) (hred : IsReduced A) (X₀ G : Set K) (g : K)
    (hX : (Algebra.adjoin A X₀).FG) (hG : G.Finite) : (integralClosureOfBlowupAlgebra X₀ G g : Subalgebra A K).FG := by
  unfold integralClosureOfBlowupAlgebra
  exact hFG k A K hft hred _ (adjoin_union_finite_fg hX (hG.image _))

lemma chart_fg (hFG : IntegralClosureFiniteType.{u}) (k : Type u) [Field k] [PerfectField k] [Algebra k A]
    [IsLocalization (nonZeroDivisors A) K] (hft : Algebra.FiniteType k A) (hred : IsReduced A) {mc : ℕ}
    (cc : Fin mc → A) (b : A) : (centerChart (K := K) cc b).FG := by
  have hbot : Algebra.adjoin A (Set.range (algebraMap A K)) = ⊥ :=
    le_antisymm (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Subalgebra.algebraMap_mem ⊥ a)) bot_le
  have hX : (Algebra.adjoin A (Set.range (algebraMap A K))).FG := hbot ▸ Subalgebra.fg_bot
  exact blowupChart_fg hFG k hft hred _ _ _ hX (Set.finite_range _)

lemma refinedChart_fg (hFG : IntegralClosureFiniteType.{u}) (k : Type u) [Field k] [PerfectField k] [Algebra k A]
    [IsLocalization (nonZeroDivisors A) K] (hft : Algebra.FiniteType k A) (hred : IsReduced A) {mc : ℕ}
    (cc : Fin mc → A) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) (i : Fin mc) (l : Fin (mn i)) :
    (secondChart (K := K) cc nnG i l).FG := by
  have hX : (Algebra.adjoin A (centerChart (K := K) cc (cc i) : Set K)).FG := by
    rw [Algebra.adjoin_eq]
    exact chart_fg hFG k hft hred cc (cc i)
  exact blowupChart_fg hFG k hft hred _ _ _ hX (Set.finite_range _)

lemma isNoetherianRing_of_fg (k : Type u) [Field k] [Algebra k A] (hft : Algebra.FiniteType k A) (X : Subalgebra A K)
    (hX : X.FG) : IsNoetherianRing X := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.FiniteType A X := (Subalgebra.fg_iff_finiteType X).1 hX
  exact Algebra.FiniteType.isNoetherianRing A X

lemma isReduced_subalgebra [IsLocalization (nonZeroDivisors A) K] (hred : IsReduced A) (X : Subalgebra A K) : IsReduced X := by
  haveI : IsReduced K := isReduced_localizationPreserves (nonZeroDivisors A) K hred
  exact isReduced_of_injective X.val Subtype.val_injective

lemma mem_nonZeroDivisors_of_forall_mul {R : Type*} [CommRing R] {x : R} (key : ∀ y, y * x = 0 → y = 0) : x ∈ nonZeroDivisors R := by
  exact mem_nonZeroDivisors_iff_right.2 key

lemma mem_nonZeroDivisors_fraction_of_subalgebra [IsLocalization (nonZeroDivisors A) K] (X : Subalgebra A K) {x : X}
    (hx : x ∈ nonZeroDivisors X) : (x : K) ∈ nonZeroDivisors K := by
  refine mem_nonZeroDivisors_iff_right.2 fun y hy => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) y
  have ha : algebraMap A K a * (x : K) = 0 := by
    have := congrArg (· * algebraMap A K (s : A)) hy
    simp only [zero_mul] at this
    rw [← this, mul_right_comm, IsLocalization.mk'_spec]
  have hax : (⟨algebraMap A K a, X.algebraMap_mem a⟩ : X) * x = 0 := Subtype.ext (by simpa using ha)
  have h0 := mem_nonZeroDivisors_iff_right.1 hx _ hax
  have ha0 : algebraMap A K a = 0 := congrArg Subtype.val h0
  show IsLocalization.mk' K a s = 0
  rw [IsLocalization.mk'_eq_mul_mk'_one, ha0, zero_mul]

lemma algebraMap_mem_nonZeroDivisors_subalgebra [IsLocalization (nonZeroDivisors A) K] (X : Subalgebra A K) {a : A}
    (ha : a ∈ nonZeroDivisors A) : (⟨algebraMap A K a, X.algebraMap_mem a⟩ : X) ∈ nonZeroDivisors X := by
  refine mem_nonZeroDivisors_iff_right.2 fun y hy => ?_
  have hu : IsUnit (algebraMap A K a) := IsLocalization.map_units K (⟨a, ha⟩ : nonZeroDivisors A)
  have hy' : (y : K) * algebraMap A K a = 0 := congrArg Subtype.val hy
  exact Subtype.ext ((hu.mul_left_eq_zero).1 hy')

lemma span_image_ideal_span (X R : Subalgebra A K) (hXR : X ≤ R) (s : Set X) :
    Submodule.span R (Subtype.val '' (Ideal.span s : Set X)) = Submodule.span R (Subtype.val '' s) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c w _ hw =>
      have : ((c • w : X) : K) = (⟨(c : K), hXR c.2⟩ : R) • (w : K) := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hw
  · exact Submodule.span_mono (Set.image_mono Ideal.subset_span)

lemma mem_span_image_val_iff (X : Subalgebra A K) (s : Set X) {f : K} (hf : f ∈ X) :
    f ∈ Submodule.span X (Subtype.val '' s) ↔ (⟨f, hf⟩ : X) ∈ Ideal.span s := by
  have himg : (Subtype.val '' s : Set K) = (Algebra.linearMap X K) '' s := rfl
  rw [himg, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyf⟩
    have : y = ⟨f, hf⟩ := Subtype.ext hyf
    exact this ▸ hy
  · intro h
    exact ⟨⟨f, hf⟩, h, rfl⟩

end

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds
