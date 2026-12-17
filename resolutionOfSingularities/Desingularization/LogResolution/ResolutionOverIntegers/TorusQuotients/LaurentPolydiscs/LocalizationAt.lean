import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_div_iff {R : Subalgebra k K} {a b : K} (hb : IsUnitIn R b) :
    IsUnitIn R (a / b) ↔ IsUnitIn R a := by
  constructor
  · intro h
    have e : a = a / b * b := by rw [div_mul_cancel₀ _ hb.2.1]
    rw [e]; exact NormalAffineChart.IsUnitIn.mul h hb
  · intro h
    rw [div_eq_mul_inv]; exact NormalAffineChart.IsUnitIn.mul h (NormalAffineChart.IsUnitIn.inv hb)

theorem exists_algHom_localizationAt_ker {A : Subalgebra k K} {L : Type u} [Field L] [Algebra k L] (f : A →ₐ[k] L) :
    ∃ η : localizationAt A (RingHom.ker f) →ₐ[k] L,
      (∀ (x : localizationAt A (RingHom.ker f)) (a b : A), f b ≠ 0 → (x : K) = a / b → η x = f a / f b) ∧
      (∀ x, η x = 0 ↔ ¬ IsUnitIn (localizationAt A (RingHom.ker f)) (x : K)) := by
  set p := RingHom.ker f with hpdef
  have hp : p.IsPrime := RingHom.ker_isPrime f
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have hL : IsLocalization p.primeCompl (localizationAt A p) := NormalAffineChart.isLocalization_atPrime_localizationAt hp (le_localizationAt A p)
  have hu : ∀ y : p.primeCompl, IsUnit (f.toRingHom y) := fun y => by
    have : f y ≠ 0 := fun h => y.2 (RingHom.mem_ker.2 h)
    exact isUnit_iff_ne_zero.2 this
  let g : localizationAt A p →+* L := IsLocalization.lift (M := p.primeCompl) (S := localizationAt A p) hu
  have hg : ∀ a : A, g (algebraMap A (localizationAt A p) a) = f a := fun a =>
    IsLocalization.lift_eq (M := p.primeCompl) (S := localizationAt A p) hu a
  let η : localizationAt A p →ₐ[k] L :=
    { g with
      commutes' := fun r => by
        have e : algebraMap k (localizationAt A p) r = algebraMap A (localizationAt A p) (algebraMap k A r) := rfl
        show g (algebraMap k (localizationAt A p) r) = _
        rw [e, hg, AlgHom.commutes] }
  have hηg : ∀ x, η x = g x := fun _ => rfl
  have hval : ∀ (x : localizationAt A p) (a b : A), f b ≠ 0 → (x : K) = a / b → η x = f a / f b := by
    intro x a b hb hx
    have hb0 : (b : K) ≠ 0 := by
      intro h; apply hb
      have : b = 0 := Subtype.ext h
      rw [this, map_zero]
    have hm : x * algebraMap A (localizationAt A p) b = algebraMap A (localizationAt A p) a := Subtype.ext (by
      show (x : K) * b = a
      rw [hx, div_mul_cancel₀ _ hb0])
    rw [eq_div_iff hb, hηg, ← hg b, ← map_mul, hm, hg]
  refine ⟨η, hval, fun x => ?_⟩
  obtain ⟨a, b, hb, hx⟩ := (mem_localizationAt hp).1 x.2
  have hfb : f b ≠ 0 := fun h => hb (RingHom.mem_ker.2 h)
  rw [hval x a b hfb hx, hx, isUnitIn_div_iff (isUnitIn_localizationAt hb), AwayLocalization.isUnitIn_localizationAt_iff hp, div_eq_zero_iff,
    or_iff_left hfb, hpdef, RingHom.mem_ker, not_not]

theorem localizationAt_bot_eq_top {A : Subalgebra k K} {p : Ideal A} (hfr : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (hp : p = ⊥) : localizationAt A p = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
  have hp' : p.IsPrime := by rw [hp]; exact Ideal.isPrime_bot
  refine (mem_localizationAt hp').2 ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hb0 ?_, rfl⟩
  rw [hp, Ideal.mem_bot] at h
  exact congrArg Subtype.val h

theorem localizationAt_le_localizationAt_of_le {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q := by
  refine Algebra.adjoin_le fun x hx => ?_
  rcases hx with hx | ⟨b, hb, rfl⟩
  · exact le_localizationAt A q hx
  · exact (isUnitIn_localizationAt (fun h' => hb (h h'))).2.2

theorem le_normalization (A : Subalgebra k K) : A ≤ normalization A := fun x hx => by
  apply Algebra.subset_adjoin
  show IsIntegral A x
  exact isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩)
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints
