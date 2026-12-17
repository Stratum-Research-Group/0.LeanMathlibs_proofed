import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LiftingSubringConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
open WittVector Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
variable {A : Type*} [CommRing A] [CharP A p] [Algebra A R]
variable {e : ℕ}

abbrev algebraMapGenerators (R : Type*) [CommRing R] [Algebra A R] (m : Fin e → A) : Fin e → R := fun i => algebraMap A R (m i)

structure IsTeichmullerGeneratingSet (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p] [Algebra A R] (m : Fin e → A) (M : Set A) :
    Prop where
  gen : Subring.closure M = ⊤
  mem : ∀ i, m i ∈ M
  teich : ∀ n, ∀ a ∈ M, teichmuller p (algebraMap A R a) ∈ frobeniusTeichmullerSubring p (algebraMapGenerators R m) n
  iota : ∀ n, ∃ ι : A →+* (frobeniusTeichmullerSubring p (algebraMapGenerators R m) n ⧸ Ideal.span {(p : frobeniusTeichmullerSubring p (algebraMapGenerators R m) n)}), ∀ a (ha : a ∈ M),
    ι a = Ideal.Quotient.mk _ ⟨teichmuller p (algebraMap A R a), teich n a ha⟩

variable {m : Fin e → A} {M : Set A}

theorem constantCoeffSurjectiveOnSubrings_of_isTeichmullerGeneratingSet (hG : IsTeichmullerGeneratingSet p R m M) (hR : IsRelativelyPerfect p A R) : ConstantCoeffSurjectiveOnSubrings (p := p) (algebraMapGenerators R m) := by
  intro L
  induction L with
  | zero => intro c; exact ⟨teichmuller p c, Subring.mem_top _, teichmuller_coeff_zero p c⟩
  | succ L ih =>
    intro c
    let K : Subring R := (frobeniusTeichmullerSubring p (algebraMapGenerators R m) (L + 1)).map WittVector.constantCoeff
    suffices h : c ∈ K by
      obtain ⟨b, hb, hbc⟩ := h
      exact ⟨b, hb, by rw [← hbc, WittVector.constantCoeff_apply]⟩
    have hA : ∀ a : A, algebraMap A R a ∈ K := by
      have hM : M ⊆ (K.comap (algebraMap A R) : Set A) := fun a ha =>
        ⟨_, hG.teich (L + 1) a ha, by rw [WittVector.constantCoeff_apply, teichmuller_coeff_zero]⟩
      intro a
      have h2 : Subring.closure M ≤ K.comap (algebraMap A R) := Subring.closure_le.2 hM
      rw [hG.gen] at h2
      exact h2 (Subring.mem_top a)
    obtain ⟨ρ, hρ, hbij⟩ := hR
    obtain ⟨t, rfl⟩ := hbij.2 c
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact K.zero_mem
    | tmul b a =>
      have key : ∀ a : A, ρ (b ⊗ₜ[A] (a : FrobeniusTwist p A)) ∈ K := by
        intro a
        rw [hρ b a]
        refine K.mul_mem ?_ (hA a)
        obtain ⟨b', hb', hb0⟩ := ih b
        exact ⟨frobenius b', frobenius_mem_frobeniusTeichmullerSubring_succ _ hb', by rw [constantCoeff_frobenius, WittVector.constantCoeff_apply, hb0]⟩
      exact key a
    | add x y hx hy => rw [map_add]; exact K.add_mem hx hy

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift
