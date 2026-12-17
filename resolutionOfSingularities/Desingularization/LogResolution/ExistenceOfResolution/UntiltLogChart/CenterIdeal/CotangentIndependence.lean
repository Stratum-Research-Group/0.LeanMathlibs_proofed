import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianCriterionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
section

universe w

open IsLocalRing

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.logChart_instances (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) :
    let _ := C.τ.toAlgebra
    Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S ∧ Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S ∧
      IsNoetherianRing S ∧ Module.Flat (MvPolynomial (Fin n) ℤ) S := by
  letI := C.τ.toAlgebra
  have h1 : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have h2 : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  have h3 : IsNoetherianRing S := Algebra.EssFiniteType.isNoetherianRing (MvPolynomial (Fin n) ℤ) S
  exact ⟨h1, h2, h3, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.flat_of_formallySmooth_of_essFiniteType _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isRegularLocalRing_localization (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (z : Ideal S) [z.IsPrime] : IsRegularLocalRing (Localization.AtPrime z) := by
  letI := C.τ.toAlgebra
  obtain ⟨h1, h2, h3, h4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.logChart_instances C
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isRegularLocalRing_localization_of_unramified (MvPolynomial (Fin n) ℤ) S z inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isCotangentLinearIndependent_intMvPolynomial (p : ℕ) [Fact p.Prime] (w : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n)) [w.IsPrime] {k : ℕ} (e : Fin k → Fin n)
    (he : Function.Injective e) (hp : (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) ∈ w) (ht : ∀ j, (MvPolynomial.X (e j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) ∈ w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCotangentLinearIndependent (Fin.cases (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) (fun j => MvPolynomial.X (e j)) : Fin (k + 1) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) w := by
  classical
  set F : Fin (k + 1) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n := Fin.cases (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) (fun j => MvPolynomial.X (e j)) with hFdef
  set G : Fin (k + 1) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n := Fin.cases (1 - (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) ^ (p - 1)) (fun _ => 0) with hGdef
  have hF : ∀ j, F j ∈ w := fun j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [hFdef] using hp
    · simpa [hFdef] using ht j
  have hG : ∀ j, (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) * G j = MvPolynomial.expand p (F j) - F j ^ p := fun j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [hFdef, hGdef, Fin.cases_zero, map_natCast]
      have hp1 : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm
      conv_rhs => rw [hp1]
      conv_lhs => rw [hp1]
      push_cast
      ring
    · simp [hFdef, hGdef]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianCriterion_of_charP p n (k + 1) F G w hF hG hp).mpr ?_
  let s : Fin (k + 1) ↪ Fin (n + 1) := ⟨Fin.cases 0 (fun j => (e j).succ), by
    intro a b hab
    induction a using Fin.cases <;> induction b using Fin.cases
    · rfl
    · simp at hab; exact absurd hab.symm (Fin.succ_ne_zero _)
    · simp at hab
    · simp at hab; rw [he hab]⟩
  refine ⟨s, ?_⟩
  have hs0 : s 0 = 0 := rfl
  have hss : ∀ j, s j.succ = (e j).succ := fun j => rfl
  have hM : (Matrix.of fun j k' => Fin.cases (G j) (fun i => MvPolynomial.pderiv i (F j) ^ p) (s k')) =
      Matrix.diagonal (Fin.cases (1 - (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) ^ (p - 1)) (fun _ => 1)) := by
    refine Matrix.ext fun a b => ?_
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    induction a using Fin.cases <;> induction b using Fin.cases
    · rw [hs0]; simp [hGdef]
    · rw [hss]; simp [hFdef, hp0]; intro h; exact absurd h.symm (Fin.succ_ne_zero _)
    · rw [hs0]; simp [hGdef]
    · rename_i a b
      rw [hss]
      simp only [hFdef, Fin.cases_succ, MvPolynomial.pderiv_X, Fin.succ_inj]
      by_cases hab : a = b
      · subst hab; simp
      · have : e a ≠ e b := fun h => hab (he h)
        simp [hab, this, hp0]
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Finset.prod_const_one, mul_one]
  intro hmem
  have hpp : (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) ^ (p - 1) ∈ w :=
    Ideal.pow_mem_of_mem _ hp _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr (by simpa using w.add_mem hmem hpp))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.linearIndependent_cotangent_congr {B : Type*} [CommRing B] [IsLocalRing B] {ι : Type*} (x x' : ι → B)
    (hx : ∀ i, x i ∈ maximalIdeal B) (hx' : ∀ i, x' i ∈ maximalIdeal B) (h : ∀ i, x i = x' i)
    (hli : LinearIndependent (ResidueField B) (fun i => (maximalIdeal B).toCotangent ⟨x i, hx i⟩)) :
    LinearIndependent (ResidueField B) (fun i => (maximalIdeal B).toCotangent ⟨x' i, hx' i⟩) := by
  have : x = x' := funext h
  subst this
  exact hli

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.cotangent_linearIndependent_localization (p : ℕ) [Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (z : Ideal S) [z.IsPrime] {k : ℕ} (e : Fin k → Fin n)
    (he : Function.Injective e) (hp : (p : S) ∈ z) (ht : ∀ j, C.coord (e j) ∈ z) :
    ∃ hy : ∀ j, algebraMap S (Localization.AtPrime z) ((Fin.cases (p : S) (fun j => C.coord (e j)) :
        Fin (k + 1) → S) j) ∈ maximalIdeal (Localization.AtPrime z),
      LinearIndependent (ResidueField (Localization.AtPrime z))
        (fun j => (maximalIdeal (Localization.AtPrime z)).toCotangent ⟨_, hy j⟩) := by
  let _ := C.τ.toAlgebra
  obtain ⟨h1, h2, h3, h4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.logChart_instances C
  set y : Fin (k + 1) → S := Fin.cases (p : S) (fun j => C.coord (e j)) with hydef
  have hyz : ∀ j, y j ∈ z := fun j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [hydef] using hp
    · simpa [hydef] using ht j
  have hy : ∀ j, algebraMap S (Localization.AtPrime z) (y j) ∈ maximalIdeal (Localization.AtPrime z) := by
    intro j
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hyz j)
  refine ⟨hy, ?_⟩
  set w := z.comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) S) with hw
  have hpw : (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) ∈ w := by
    rw [hw, Ideal.mem_comap, map_natCast]; exact hp
  have htw : ∀ j, (MvPolynomial.X (e j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) ∈ w := fun j => by
    rw [hw, Ideal.mem_comap]; exact ht j
  obtain ⟨hmem, hli⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isCotangentLinearIndependent_intMvPolynomial p w e he hpw htw
  have : IsRegularLocalRing (Localization.AtPrime z) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isRegularLocalRing_localization C z
  have hz : z.LiesOver w := ⟨rfl⟩
  let f := Localization.localRingHom w z (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) S) rfl
  have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime w)).map f =
      IsLocalRing.maximalIdeal (Localization.AtPrime z) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.map_comap_eq_maximalIdeal_of_unramified (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) S z, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  have hdim : ringKrullDim (Localization.AtPrime w) = ringKrullDim (Localization.AtPrime z) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height z (Localization.AtPrime z), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.height_eq_height_comap_of_unramified (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) S z,
      ← IsLocalization.AtPrime.ringKrullDim_eq_height w (Localization.AtPrime w)]
  have hfy : ∀ j, f (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) (Localization.AtPrime w)
      ((Fin.cases (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) (fun j => MvPolynomial.X (e j)) : Fin (k + 1) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) j)) =
      algebraMap S (Localization.AtPrime z) (y j) := by
    intro j
    rw [Localization.localRingHom_to_map]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [hydef]
    · simp [hydef]; rfl
  have hmem' : ∀ j, f (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) (Localization.AtPrime w)
      ((Fin.cases (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) (fun j => MvPolynomial.X (e j)) : Fin (k + 1) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IntMvPolynomial n) j)) ∈
        maximalIdeal (Localization.AtPrime z) := fun j => by rw [hfy]; exact hy j
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.linearIndependent_cotangent_congr _ _ hmem' hy hfy (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.linearIndependent_cotangent_map f hmax hdim _ hmem hmem' hli)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
