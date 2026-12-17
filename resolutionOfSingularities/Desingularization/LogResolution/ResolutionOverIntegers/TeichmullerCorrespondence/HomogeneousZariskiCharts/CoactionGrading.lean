import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
open AddMonoidAlgebra

section
variable {Γ : Type*} [AddCommGroup Γ]

noncomputable def mapCoeffRingHom {T T' : Type*} [CommRing T] [CommRing T'] (φ : T →+* T') :
    AddMonoidAlgebra T Γ →+* AddMonoidAlgebra T' Γ :=
  liftNCRingHom ((singleZeroRingHom).comp φ) (of T' Γ) (fun _ _ => Commute.all _ _)

theorem mapCoeffRingHom_single {T T' : Type*} [CommRing T] [CommRing T'] (φ : T →+* T') (a : Γ) (b : T) :
    mapCoeffRingHom φ (single a b) = single a (φ b) := by
  simp [mapCoeffRingHom, liftNCRingHom_single, single_mul_single]

noncomputable def counit (T : Type*) [CommRing T] : AddMonoidAlgebra T Γ →+* T :=
  liftNCRingHom (RingHom.id T) 1 (fun _ _ => Commute.all _ _)

theorem counit_single {T : Type*} [CommRing T] (a : Γ) (b : T) : counit T (single a b) = b := by
  simp [counit, liftNCRingHom_single]

noncomputable def diagonalSingle (T : Type*) [CommRing T] : Multiplicative Γ →* AddMonoidAlgebra (AddMonoidAlgebra T Γ) Γ where
  toFun a := single a.toAdd (single a.toAdd 1)
  map_one' := by simp [one_def]
  map_mul' a b := by simp [single_mul_single]

noncomputable def comul (T : Type*) [CommRing T] : AddMonoidAlgebra T Γ →+* AddMonoidAlgebra (AddMonoidAlgebra T Γ) Γ :=
  liftNCRingHom ((singleZeroRingHom).comp (singleZeroRingHom)) (diagonalSingle T) (fun _ _ => Commute.all _ _)

theorem comul_single {T : Type*} [CommRing T] (a : Γ) (b : T) : comul T (single a b) = single a (single a b) := by
  simp [comul, diagonalSingle, liftNCRingHom_single, single_mul_single]

end

section
variable {Γ : Type*} [AddCommGroup Γ]

theorem coeff_mapCoeffRingHom {T T' : Type*} [CommRing T] [CommRing T'] (φ : T →+* T') (y : AddMonoidAlgebra T Γ) (l : Γ) :
    (mapCoeffRingHom φ y).coeff l = φ (y.coeff l) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, map_add]
  | single m r =>
    rw [mapCoeffRingHom_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

theorem coeff_comul {T : Type*} [CommRing T] (y : AddMonoidAlgebra T Γ) (l : Γ) :
    (comul T y).coeff l = single l (y.coeff l) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, single_add]
  | single m r =>
    rw [comul_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · simp

theorem counit_eq_sum {T : Type*} [CommRing T] (y : AddMonoidAlgebra T Γ) :
    counit T y = ∑ l ∈ y.coeff.support, y.coeff l := by
  conv_lhs => rw [← sum_coeff_single y]
  rw [Finsupp.sum, map_sum]
  simp only [counit_single]

variable [DecidableEq Γ] {T : Type*} [CommRing T] (ρ : T →+* AddMonoidAlgebra T Γ)

def coactionGrading (l : Γ) : AddSubgroup T where
  carrier := {x | ρ x = single l x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, single_add]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, single_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, ha, single_neg]

theorem mem_coactionGrading {l : Γ} {x : T} : x ∈ coactionGrading ρ l ↔ ρ x = single l x := Iff.rfl

instance instGradedMonoidCoactionGrading : SetLike.GradedMonoid (coactionGrading ρ) where
  one_mem := by rw [mem_coactionGrading, map_one]; rfl
  mul_mem i j a b ha hb := by
    rw [mem_coactionGrading] at *
    rw [map_mul, ha, hb, single_mul_single]

variable {ρ}

theorem coeff_mem_coactionGrading (hco : (mapCoeffRingHom ρ).comp ρ = (comul T).comp ρ) (x : T) (l : Γ) : (ρ x).coeff l ∈ coactionGrading ρ l := by
  have h := congrArg (fun y => y.coeff l) (RingHom.congr_fun hco x)
  simp only [RingHom.comp_apply, coeff_mapCoeffRingHom, coeff_comul] at h
  exact h

theorem coeff_coactionGrading_coeAddMonoidHom (d : DirectSum Γ (fun l => coactionGrading ρ l)) (l : Γ) :
    (ρ (DirectSum.coeAddMonoidHom (coactionGrading ρ) d)).coeff l = (d l : T) := by
  induction d using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of, show ρ (x : T) = single i (x : T) from x.2, coeff_single,
      Finsupp.single_apply]
    by_cases h : i = l
    · subst h; rw [if_pos rfl, DirectSum.of_eq_same]
    · rw [if_neg h, DirectSum.of_eq_of_ne]
      · rfl
      · exact Ne.symm h
  | add a b ha hb =>
    rw [map_add, map_add, coeff_add, Finsupp.add_apply, ha, hb, DirectSum.add_apply, AddSubgroup.coe_add]

theorem coactionGrading_isInternal (hcnt : (counit T).comp ρ = RingHom.id T) (hco : (mapCoeffRingHom ρ).comp ρ = (comul T).comp ρ) :
    DirectSum.IsInternal (coactionGrading ρ) := by
  constructor
  · intro d1 d2 h
    ext l
    have := coeff_coactionGrading_coeAddMonoidHom d1 l
    rw [h, coeff_coactionGrading_coeAddMonoidHom] at this
    exact this.symm
  · intro x
    refine ⟨∑ l ∈ (ρ x).coeff.support, DirectSum.of (fun l => coactionGrading ρ l) l ⟨_, coeff_mem_coactionGrading hco x l⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← counit_eq_sum]
    exact RingHom.congr_fun hcnt x

@[instance_reducible] noncomputable def coactionGradedRing (hcnt : (counit T).comp ρ = RingHom.id T)
    (hco : (mapCoeffRingHom ρ).comp ρ = (comul T).comp ρ) : GradedRing (coactionGrading ρ) :=
  { instGradedMonoidCoactionGrading ρ, (coactionGrading_isInternal hcnt hco).chooseDecomposition with }

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
