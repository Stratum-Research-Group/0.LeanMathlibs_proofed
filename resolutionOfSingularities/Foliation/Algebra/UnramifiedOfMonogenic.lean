import Mathlib

namespace Foliation.Algebra

section

open Polynomial

theorem formallyUnramified_localization_of_monogenic {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : Ideal A) [q.IsPrime] (θ : A) (g : R[X]) (hg : aeval θ g = 0)
    (hδ : aeval θ (derivative g) ∉ q)
    (hcond : ∀ a : A, aeval θ (derivative g) * a ∈ Algebra.adjoin R {θ}) :
    Algebra.FormallyUnramified R (Localization.AtPrime q) := by
  let Aq := Localization.AtPrime q
  let D := KaehlerDifferential.D R Aq
  have hunit : ∀ s : A, s ∉ q → IsUnit (algebraMap A Aq s) := fun s hs =>
    (IsLocalization.AtPrime.isUnit_to_map_iff Aq q s).2 hs
  have cancel : ∀ (s : A), s ∉ q → ∀ ω : Ω[Aq⁄R], algebraMap A Aq s • ω = 0 → ω = 0 := by
    intro s hs ω h
    obtain ⟨u, hu⟩ := hunit s hs
    have : (u⁻¹ : Aqˣ) • (algebraMap A Aq s • ω) = 0 := by rw [h, smul_zero]
    rwa [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul] at this
  have hθ : D (algebraMap A Aq θ) = 0 := by
    refine cancel _ hδ _ ?_
    have h1 := D.map_aeval g (algebraMap A Aq θ)
    rw [aeval_algebraMap_apply, hg, _root_.map_zero, _root_.map_zero, aeval_algebraMap_apply] at h1
    exact h1.symm
  have hadj : ∀ r ∈ Algebra.adjoin R {θ}, D (algebraMap A Aq r) = 0 := by
    intro r hr
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨f, rfl⟩ := hr
    change D (algebraMap A Aq (aeval θ f)) = 0
    rw [← aeval_algebraMap_apply, D.map_aeval, hθ, smul_zero]
  have hA : ∀ a : A, D (algebraMap A Aq a) = 0 := by
    intro a
    refine cancel _ hδ _ ?_
    have h1 := hadj _ (hcond a)
    have h2 := hadj _ (Algebra.adjoin_singleton_eq_range_aeval R θ ▸ ⟨derivative g, rfl⟩ :
      aeval θ (derivative g) ∈ Algebra.adjoin R {θ})
    rw [_root_.map_mul, D.leibniz, h2, smul_zero, add_zero] at h1
    exact h1
  have hall : ∀ x : Aq, D x = 0 := by
    intro x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    refine cancel _ s.2 _ ?_
    have h1 : IsLocalization.mk' Aq a s * algebraMap A Aq s = algebraMap A Aq a :=
      IsLocalization.mk'_spec Aq a s
    have h2 := congrArg D h1
    rw [D.leibniz, hA, hA, smul_zero, zero_add] at h2
    exact h2
  constructor
  have htop := KaehlerDifferential.span_range_derivation R Aq
  have hbot : Submodule.span Aq (Set.range D) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact hall x
  rw [hbot] at htop
  exact subsingleton_of_forall_eq 0 (fun ω => by
    have : ω ∈ (⊥ : Submodule Aq (Ω[Aq⁄R])) := htop ▸ Submodule.mem_top
    simpa using this)

end

end Foliation.Algebra
