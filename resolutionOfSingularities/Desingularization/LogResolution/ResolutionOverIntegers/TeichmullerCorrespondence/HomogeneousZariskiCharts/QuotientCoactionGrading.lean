import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GradedRingOfCoaction
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded
open AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction

section
variable {S : Type*} [CommRing S] {M : Type*} [AddCommMonoid M]

theorem sum_coeff_mapRingHom {T : Type*} [CommRing T] (g : S →+* T) (z : AddMonoidAlgebra S M) :
    (mapRingHom M g z).coeff.sum (fun _ a => a) = g (z.coeff.sum fun _ a => a) := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, coeff_add, coeff_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ha, hb, map_add]
  | single m a =>
    rw [mapRingHom_single, coeff_single, coeff_single, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]

variable (I : Ideal S) (ψ : S →+* AddMonoidAlgebra S M)

noncomputable def quotientCoaction (hI : I ≤ RingHom.ker ((mapRingHom M (Ideal.Quotient.mk I)).comp ψ)) :
    S ⧸ I →+* AddMonoidAlgebra (S ⧸ I) M :=
  Ideal.Quotient.lift I ((mapRingHom M (Ideal.Quotient.mk I)).comp ψ) (fun _ hx => hI hx)

variable {I ψ}

theorem quotientCoaction_mk (hI : I ≤ RingHom.ker ((mapRingHom M (Ideal.Quotient.mk I)).comp ψ)) (x : S) :
    quotientCoaction I ψ hI (Ideal.Quotient.mk I x) = mapRingHom M (Ideal.Quotient.mk I) (ψ x) :=
  Ideal.Quotient.lift_mk _ _ _

theorem quotientCoaction_counit (hI : I ≤ RingHom.ker ((mapRingHom M (Ideal.Quotient.mk I)).comp ψ))
    (hε : ∀ x, (ψ x).coeff.sum (fun _ a => a) = x) (y : S ⧸ I) :
    (quotientCoaction I ψ hI y).coeff.sum (fun _ a => a) = y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [quotientCoaction_mk, sum_coeff_mapRingHom, hε]

theorem quotientCoaction_coassoc (hI : I ≤ RingHom.ker ((mapRingHom M (Ideal.Quotient.mk I)).comp ψ))
    (hΔ : ∀ x m, ψ ((ψ x).coeff m) = single m ((ψ x).coeff m)) (y : S ⧸ I) (m : M) :
    quotientCoaction I ψ hI ((quotientCoaction I ψ hI y).coeff m) = single m ((quotientCoaction I ψ hI y).coeff m) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [quotientCoaction_mk, coeff_mapRingHom, quotientCoaction_mk, hΔ, mapRingHom_single]

theorem span_le_ker_of_forall_mem {s : Set S} (hs : ∀ g ∈ s, mapRingHom M (Ideal.Quotient.mk (Ideal.span s)) (ψ g) = 0) :
    Ideal.span s ≤ RingHom.ker ((mapRingHom M (Ideal.Quotient.mk (Ideal.span s))).comp ψ) :=
  Ideal.span_le.2 fun g hg => by simpa using hs g hg
end

section
variable {S : Type*} [CommRing S] {M : Type*} [AddCommMonoid M] {kb : Type*} [CommRing kb] [Algebra kb S]
  (ψ : S →+* AddMonoidAlgebra S M)

def coactionComponent (hC : ∀ c, ψ (algebraMap kb S c) = single 0 (algebraMap kb S c)) (m : M) : Submodule kb S where
  carrier := {x | ψ x = single m x}
  add_mem' := (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction.coactionComponent ψ m).add_mem
  zero_mem' := (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction.coactionComponent ψ m).zero_mem
  smul_mem' := fun c x hx => by
    show ψ (c • x) = single m (c • x)
    have hx' : ψ x = single m x := hx
    rw [Algebra.smul_def, map_mul, hC, hx', single_mul_single, zero_add]

variable {ψ}

theorem mem_coactionComponent_iff (hC : ∀ c, ψ (algebraMap kb S c) = single 0 (algebraMap kb S c)) (m : M) (x : S) :
    x ∈ coactionComponent ψ hC m ↔ ψ x = single m x := Iff.rfl

instance instGradedMonoidCoactionComponent (hC : ∀ c, ψ (algebraMap kb S c) = single 0 (algebraMap kb S c)) :
    SetLike.GradedMonoid (coactionComponent ψ hC) where
  one_mem := by
    show ψ 1 = single 0 1
    rw [map_one]; rfl
  mul_mem := fun i j a b ha hb => by
    show ψ (a * b) = single (i + j) (a * b)
    rw [map_mul, (mem_coactionComponent_iff hC i a).1 ha, (mem_coactionComponent_iff hC j b).1 hb, single_mul_single]

variable [DecidableEq M]

theorem coeff_coeAddMonoidHom_coactionComponent (hC : ∀ c, ψ (algebraMap kb S c) = single 0 (algebraMap kb S c))
    (y : DirectSum M fun m => coactionComponent ψ hC m) (m : M) :
    (ψ (DirectSum.coeAddMonoidHom (coactionComponent ψ hC) y)).coeff m = ((y m : coactionComponent ψ hC m) : S) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of, (mem_coactionComponent_iff hC i x).1 x.2, coeff_single]
    by_cases h : i = m
    · subst h; simp
    · rw [Finsupp.single_apply, if_neg h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; rfl
  | add y z hy hz =>
    rw [map_add, map_add, coeff_add, Finsupp.add_apply, hy, hz, DirectSum.add_apply, Submodule.coe_add]

theorem isInternal_coactionComponent (hC : ∀ c, ψ (algebraMap kb S c) = single 0 (algebraMap kb S c))
    (hε : ∀ x, (ψ x).coeff.sum (fun _ a => a) = x)
    (hΔ : ∀ x m, ψ ((ψ x).coeff m) = single m ((ψ x).coeff m)) :
    DirectSum.IsInternal (coactionComponent ψ hC) := by
  constructor
  · refine (injective_iff_map_eq_zero (DirectSum.coeAddMonoidHom (coactionComponent ψ hC))).2 fun y hy => ?_
    ext m
    have := coeff_coeAddMonoidHom_coactionComponent hC y m
    rw [hy, map_zero, coeff_zero, Finsupp.zero_apply] at this
    simp [← this]
  · intro x
    refine ⟨∑ m ∈ (ψ x).coeff.support, DirectSum.of (fun m => coactionComponent ψ hC m) m ⟨(ψ x).coeff m, hΔ x m⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact hε x

noncomputable def gradedAlgebraCoaction (hC : ∀ c, ψ (algebraMap kb S c) = single 0 (algebraMap kb S c))
    (hε : ∀ x, (ψ x).coeff.sum (fun _ a => a) = x)
    (hΔ : ∀ x m, ψ ((ψ x).coeff m) = single m ((ψ x).coeff m)) : GradedAlgebra (coactionComponent ψ hC) :=
  { instGradedMonoidCoactionComponent hC, (isInternal_coactionComponent hC hε hΔ).chooseDecomposition with }
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded
