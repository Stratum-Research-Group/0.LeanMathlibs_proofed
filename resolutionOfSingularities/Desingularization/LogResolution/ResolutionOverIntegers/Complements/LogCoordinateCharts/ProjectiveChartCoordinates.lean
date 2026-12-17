import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.HomogeneousCoordinates
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient
universe u

variable {Λ : Type u} [CommRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY]

theorem isAlgebraic_of_mul_eq_of_mem (B : Subalgebra Λ KY) {b c z : KY} (hb : b ∈ B) (hc : c ∈ B) (hb0 : b ≠ 0)
    (h : b * z = c) : IsAlgebraic B z := by
  refine ⟨Polynomial.C (⟨b, hb⟩ : B) * Polynomial.X - Polynomial.C ⟨c, hc⟩, ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => Polynomial.coeff q 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    exact hb0 (congrArg Subtype.val this)
  · simp [Polynomial.aeval_def, h]

variable {N : ℕ}

noncomputable def chartCoords (s : Fin (N + 1) → KY) (a : Fin (N + 1)) : Fin N → KY :=
  fun j => s (Equiv.swap (0 : Fin (N + 1)) a j.succ) / s a

noncomputable def chartZeroCoords (s : Fin (N + 1) → KY) : Fin N → KY := fun i => s i.succ / s 0

theorem div_mem_adjoin_chartCoords {s : Fin (N + 1) → KY} (hs : ∀ a, s a ≠ 0) (a i : Fin (N + 1)) :
    s i / s a ∈ Algebra.adjoin Λ (Set.range (chartCoords s a)) := by
  by_cases h : i = a
  · subst h; rw [div_self (hs i)]; exact Subalgebra.one_mem _
  · have h' : Equiv.swap (0 : Fin (N + 1)) a i ≠ 0 := by
      intro h0
      apply h
      have := congrArg (Equiv.swap (0 : Fin (N + 1)) a) h0
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    refine Algebra.subset_adjoin ⟨(Equiv.swap 0 a i).pred h', ?_⟩
    simp [chartCoords, Fin.succ_pred, Equiv.swap_apply_self]

theorem projectiveChart_eq_adjoin_chartCoords {s : Fin (N + 1) → KY} (hs : ∀ a, s a ≠ 0) (a : Fin (N + 1)) :
    projectiveChart (k := Λ) s a = Algebra.adjoin Λ (Set.range (chartCoords s a)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨i, rfl⟩; exact div_mem_adjoin_chartCoords hs a i
  · rintro _ ⟨j, rfl⟩; exact Algebra.subset_adjoin ⟨_, rfl⟩

theorem div_mem_adjoin_chartZeroCoords {s : Fin (N + 1) → KY} (hs : ∀ a, s a ≠ 0) (a : Fin (N + 1)) :
    s a / s 0 ∈ Algebra.adjoin Λ (Set.range (chartZeroCoords s)) := by
  refine Fin.cases ?_ (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) a
  rw [div_self (hs 0)]; exact Subalgebra.one_mem _

theorem isAlgebraic_adjoin_chartZeroCoords {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) :
    Algebra.IsAlgebraic (Algebra.adjoin Λ (Set.range (chartZeroCoords s))) KY := by
  obtain ⟨hs, -, -, hfr⟩ := h
  have hle : projectiveChart (k := Λ) s 0 ≤ Algebra.adjoin Λ (Set.range (chartZeroCoords s)) :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact div_mem_adjoin_chartZeroCoords hs a)
  refine ⟨fun z => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr z
  exact isAlgebraic_of_mul_eq_of_mem _ (hle hb) (hle ha) hb0 (by field_simp)

theorem isAlgebraic_adjoin_chartCoords {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) (a : Fin (N + 1)) :
    Algebra.IsAlgebraic (Algebra.adjoin Λ (Set.range (chartCoords s a))) KY := by
  have hs := h.1
  refine ⟨fun z => ?_⟩
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range (chartZeroCoords s))
    (fun x hx => ?_) ((isAlgebraic_adjoin_chartZeroCoords h).isAlgebraic z)
  obtain ⟨⟨i, rfl⟩, -⟩ := hx
  refine isAlgebraic_of_mul_eq_of_mem _ (div_mem_adjoin_chartCoords hs a 0) (div_mem_adjoin_chartCoords hs a i.succ) (div_ne_zero (hs 0) (hs a)) ?_
  simp only [chartZeroCoords]
  field_simp [hs a, hs 0]

variable [IsDomain Λ] [FaithfulSMul Λ KY]

theorem algebraicIndependent_chartCoords {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) (a : Fin (N + 1)) :
    AlgebraicIndependent Λ (chartCoords s a) := by
  have htb : IsTranscendenceBasis Λ (chartZeroCoords s) := h.2.2.1.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_chartZeroCoords h)
  have := isAlgebraic_adjoin_chartCoords h a
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite Λ (chartCoords s a) ?_).1
  rw [← htb.lift_cardinalMk_eq_trdeg]

noncomputable def chartEquivMvPolynomial {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) (a : Fin (N + 1)) :
    MvPolynomial (Fin N) Λ ≃ₐ[Λ] projectiveChart (k := Λ) s a :=
  (algebraicIndependent_chartCoords h a).aevalEquiv.trans (Subalgebra.equivOfEq _ _ (projectiveChart_eq_adjoin_chartCoords h.1 a).symm)

theorem isFractionField_projectiveChart {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) (a : Fin (N + 1)) :
    IsFractionField (projectiveChart (k := Λ) s a) :=
  isFractionField_projectiveChart_of_isFractionField h.1 (b := 0) (fun x => h.2.2.2 x) a

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure
