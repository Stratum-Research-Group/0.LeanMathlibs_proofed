import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ProjectiveChartCoordinates
open MvPolynomial Cardinal

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {N : ℕ} (s : Fin (N + 1) → KY)

noncomputable def chartZeroCoord : Fin N → KY := fun i => s i.succ / s 0

noncomputable def chartCoord (a : Fin (N + 1)) : Fin N → KY :=
  fun j => s (Equiv.swap (0 : Fin (N + 1)) a j.succ) / s a

variable {s}

theorem div_mem_adjoin_chartCoord (hs : ∀ a, s a ≠ 0) (a i : Fin (N + 1)) :
    s i / s a ∈ Algebra.adjoin Λ (Set.range (chartCoord s a)) := by
  by_cases h : i = a
  · subst h; rw [div_self (hs i)]; exact Subalgebra.one_mem _
  · have h' : Equiv.swap (0 : Fin (N + 1)) a i ≠ 0 := by
      intro h0
      apply h
      have := congrArg (Equiv.swap (0 : Fin (N + 1)) a) h0
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    refine Algebra.subset_adjoin ⟨(Equiv.swap 0 a i).pred h', ?_⟩
    simp [chartCoord, Fin.succ_pred, Equiv.swap_apply_self]

theorem isAlgebraic_of_mul_eq {A : Type*} [CommRing A] [Algebra Λ A] (B : Subalgebra Λ A) {b c z : A} (hb : b ∈ B) (hc : c ∈ B)
    (hb0 : b ≠ 0) (h : b * z = c) : IsAlgebraic B z := by
  refine ⟨Polynomial.C (⟨b, hb⟩ : B) * Polynomial.X - Polynomial.C ⟨c, hc⟩, ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => Polynomial.coeff q 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    exact hb0 (congrArg Subtype.val this)
  · simp [Polynomial.aeval_def, h]

theorem mem_adjoin_preimage_of_mem_adjoin (C : Subalgebra Λ KY) {T : Set KY} (hT : T ⊆ (C : Set KY)) (y : C)
    (hy : (y : KY) ∈ Algebra.adjoin Λ T) : y ∈ Algebra.adjoin Λ (((↑) : C → KY) ⁻¹' T) := by
  have hm := AlgHom.map_adjoin C.val (((↑) : C → KY) ⁻¹' T)
  have himg : (C.val : C → KY) '' (((↑) : C → KY) ⁻¹' T) = T := by
    apply Set.image_preimage_eq_of_subset
    intro x hx; exact ⟨⟨x, hT hx⟩, rfl⟩
  rw [himg] at hm
  rw [← hm] at hy
  obtain ⟨y', hy', he⟩ := hy
  have : y' = y := Subtype.ext he
  rwa [← this]

end ProjectiveChartCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ProjectiveChartCoordinates
open MvPolynomial Cardinal

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {N : ℕ} {s : Fin (N + 1) → KY}

noncomputable def twoChartSubalgebra (s : Fin (N + 1) → KY) (a : Fin (N + 1)) : Subalgebra Λ KY :=
  Algebra.adjoin Λ (Set.range (chartZeroCoord s) ∪ Set.range (chartCoord s a))

theorem chartZeroCoord_mem_twoChartSubalgebra (a : Fin (N + 1)) (i : Fin N) : chartZeroCoord s i ∈ twoChartSubalgebra (Λ := Λ) s a :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)

theorem chartCoord_mem_twoChartSubalgebra (a : Fin (N + 1)) (i : Fin N) : chartCoord s a i ∈ twoChartSubalgebra (Λ := Λ) s a :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def chartZeroCoordInSubalgebra (s : Fin (N + 1) → KY) (a : Fin (N + 1)) : Fin N → twoChartSubalgebra (Λ := Λ) s a := fun i => ⟨chartZeroCoord s i, chartZeroCoord_mem_twoChartSubalgebra a i⟩

noncomputable def chartCoordInSubalgebra (s : Fin (N + 1) → KY) (a : Fin (N + 1)) : Fin N → twoChartSubalgebra (Λ := Λ) s a := fun i => ⟨chartCoord s a i, chartCoord_mem_twoChartSubalgebra a i⟩

theorem range_chartCoordInSubalgebra (a : Fin (N + 1)) :
    Set.range (chartCoordInSubalgebra (Λ := Λ) s a) = ((↑) : twoChartSubalgebra (Λ := Λ) s a → KY) ⁻¹' Set.range (chartCoord s a) := by
  ext y; constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩

theorem faithfulSMul_twoChartSubalgebra (a : Fin (N + 1)) : FaithfulSMul Λ (twoChartSubalgebra (Λ := Λ) s a) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro x y h
  apply FaithfulSMul.algebraMap_injective Λ KY
  have := congrArg Subtype.val h
  simpa using this

theorem isAlgebraic_twoChartSubalgebra (hs : ∀ a, s a ≠ 0) (a : Fin (N + 1)) :
    Algebra.IsAlgebraic (Algebra.adjoin Λ (Set.range (chartCoordInSubalgebra (Λ := Λ) s a))) (twoChartSubalgebra (Λ := Λ) s a) := by
  refine ⟨fun z => ?_⟩
  rw [range_chartCoordInSubalgebra]
  have htop : z ∈ Algebra.adjoin Λ (((↑) : twoChartSubalgebra (Λ := Λ) s a → KY) ⁻¹' (Set.range (chartZeroCoord s) ∪ Set.range (chartCoord s a))) := by
    have h : Algebra.adjoin Λ (((↑) : twoChartSubalgebra (Λ := Λ) s a → KY) ⁻¹' (Set.range (chartZeroCoord s) ∪ Set.range (chartCoord s a))) = ⊤ :=
      Algebra.adjoin_adjoin_coe_preimage
    rw [h]; trivial
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic
    (s := ((↑) : twoChartSubalgebra (Λ := Λ) s a → KY) ⁻¹' (Set.range (chartZeroCoord s) ∪ Set.range (chartCoord s a))) (fun x hx => ?_)
    (isAlgebraic_algebraMap (⟨z, htop⟩ : Algebra.adjoin Λ _))
  obtain ⟨hx1, hx2⟩ := hx
  rcases hx1 with ⟨i, hi⟩ | h2
  · have hsub : Set.range (chartCoord s a) ⊆ (twoChartSubalgebra (Λ := Λ) s a : Set KY) := by
      rintro _ ⟨j, rfl⟩; exact chartCoord_mem_twoChartSubalgebra a j
    have hle : Algebra.adjoin Λ (Set.range (chartCoord s a)) ≤ twoChartSubalgebra (Λ := Λ) s a := Algebra.adjoin_le hsub
    refine isAlgebraic_of_mul_eq _ (b := ⟨s 0 / s a, hle (div_mem_adjoin_chartCoord hs a 0)⟩) (c := ⟨s i.succ / s a, hle (div_mem_adjoin_chartCoord hs a i.succ)⟩)
      (mem_adjoin_preimage_of_mem_adjoin _ hsub _ (div_mem_adjoin_chartCoord hs a 0)) (mem_adjoin_preimage_of_mem_adjoin _ hsub _ (div_mem_adjoin_chartCoord hs a i.succ)) ?_ ?_
    · intro h0; exact div_ne_zero (hs 0) (hs a) (congrArg Subtype.val h0)
    · apply Subtype.ext
      simp only [Subalgebra.coe_mul]
      rw [← hi, chartZeroCoord]
      field_simp [hs 0, hs a]
  · exact absurd h2 hx2

theorem algebraicIndependent_chartCoord (hs : ∀ a, s a ≠ 0) (hx : AlgebraicIndependent Λ (chartZeroCoord s)) (a : Fin (N + 1)) :
    AlgebraicIndependent Λ (chartCoord s a) := by
  have := faithfulSMul_twoChartSubalgebra (Λ := Λ) (s := s) a
  have := isAlgebraic_twoChartSubalgebra (Λ := Λ) hs a
  have h0 : AlgebraicIndependent Λ (chartZeroCoordInSubalgebra (Λ := Λ) s a) := AlgebraicIndependent.of_comp (twoChartSubalgebra s a).val hx
  have hT := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite Λ (chartCoordInSubalgebra (Λ := Λ) s a)
    h0.lift_cardinalMk_le_trdeg
  exact hT.1.map' (f := (twoChartSubalgebra (Λ := Λ) s a).val) Subtype.val_injective

theorem projectiveChart_eq_adjoin_chartCoord (hs : ∀ a, s a ≠ 0) (a : Fin (N + 1)) :
    projectiveChart (k := Λ) s a = Algebra.adjoin Λ (Set.range (chartCoord s a)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨i, rfl⟩; exact div_mem_adjoin_chartCoord hs a i
  · rintro _ ⟨j, rfl⟩; exact Algebra.subset_adjoin ⟨_, rfl⟩

end ProjectiveChartCoordinates

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
