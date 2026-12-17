import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.SupremumNorms
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.ValuativeBounds
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms

open Desingularization.FunctorialResolution.FormalTubes

section

variable {ι : Type} [Finite ι] {R : ι → Type u} [∀ o, CommRing (R o)] {κ : Type u} [Field κ]

theorem ringHom_pi_factors_through_eval (f : (∀ o, R o) →+* HahnRing κ) : ∃ o, ∃ g : R o →+* HahnRing κ, ∀ x, f x = g (x o) := by
  classical
  have := Fintype.ofFinite ι
  have hidem : ∀ o, f (Pi.single o 1) = 0 ∨ f (Pi.single o 1) = 1 := fun o =>
    IsIdempotentElem.iff_eq_zero_or_one.mp (by
      show f (Pi.single o 1) * f (Pi.single o 1) = f (Pi.single o 1)
      rw [← map_mul, ← Pi.single_mul, one_mul])
  have hone : ∑ o, (Pi.single o (1 : R o) : ∀ o, R o) = 1 := Finset.univ_sum_single (1 : ∀ o, R o)
  have hsum : ∑ o, f (Pi.single o (1 : R o)) = 1 := by
    rw [← map_sum, hone, map_one]
  obtain ⟨o, ho⟩ : ∃ o, f (Pi.single o 1) = 1 := by
    by_contra h
    simp only [not_exists] at h
    have h0 : ∑ o, f (Pi.single o (1 : R o)) = 0 :=
      Finset.sum_eq_zero fun o _ => (hidem o).resolve_right (h o)
    rw [hsum] at h0
    exact one_ne_zero h0
  refine ⟨o,
    { toFun := fun y => f (Pi.single o y)
      map_one' := ho
      map_mul' := fun y z => by simp only [Pi.single_mul, map_mul]
      map_zero' := by simp only [Pi.single_zero, map_zero]
      map_add' := fun y z => by simp only [Pi.single_add, map_add] }, fun x => ?_⟩
  show f x = f (Pi.single o (x o))
  have hx : (Pi.single o (x o) : ∀ o, R o) = Pi.single o 1 * x := by
    funext j
    by_cases hj : j = o
    · subst hj
      simp
    · simp [hj]
  rw [hx, map_mul, ho, one_mul]

omit [Finite ι] in
theorem sSup_norm_pi_ideal (f : (∀ o, R o) →+* HahnRing κ) (o : ι) (g : R o →+* HahnRing κ) (hfg : ∀ x, f x = g (x o))
    (I : ∀ o, Ideal (R o)) :
    sSup ((fun x => hahnNorm (f x)) '' (Ideal.pi I : Set (∀ o, R o))) = sSup ((fun y => hahnNorm (g y)) '' (I o : Set (R o))) := by
  classical
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x o, (Ideal.mem_pi I x).mp hx o, ?_⟩
    show hahnNorm (g (x o)) = hahnNorm (f x)
    rw [hfg]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Pi.single o y, (Ideal.mem_pi I _).mpr fun j => ?_, ?_⟩
    · by_cases hj : j = o
      · subst hj
        simpa using hy
      · simp [hj]
    · show hahnNorm (f (Pi.single o y)) = hahnNorm (g y)
      rw [hfg, Pi.single_eq_same]

end

theorem integralClosure_integralClosureIdeal {R : Type u} [CommRing R] (I : Ideal R) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal I) = (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal I : Set R) := by
  exact Set.Subset.antisymm
    (Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosure_integralClosureIdeal_subset I)
    (fun x hx => Desingularization.FunctorialResolution.IntegralClosurePowers.le_integralClosureIdeal _ hx)

end Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms
