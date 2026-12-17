import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.ToricMonomialSet
universe u

open WittVector Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ToricFormallyEtale

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift

variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c : ℕ}
variable {B : Type u} [CommRing B] [CharP B p] [Algebra (ToricPolynomialRing (ZMod p) Q c) B]

noncomputable def toricGenerators {k : ℕ} (g : Fin k → Q) : Fin (k + c) → ToricPolynomialRing (ZMod p) Q c :=
  Fin.append (fun j => toricMonomial (ZMod p) Q c (g j)) (fun i => MvPolynomial.X i)

theorem teichmuller_algebraMap_toricMonomial_mem_frobeniusTeichmullerSubring {k : ℕ} (g : Fin k → Q) (hg : AddSubmonoid.closure (Set.range g) = ⊤) (n : ℕ) (q : Q) :
    teichmuller p (algebraMap (ToricPolynomialRing (ZMod p) Q c) B (toricMonomial (ZMod p) Q c q)) ∈
      frobeniusTeichmullerSubring p (algebraMapGenerators B (toricGenerators (p := p) (c := c) g)) n := by
  have hq : q ∈ AddSubmonoid.closure (Set.range g) := by rw [hg]; trivial
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have := teichmuller_mem_frobeniusTeichmullerSubring (p := p) (algebraMapGenerators B (toricGenerators (p := p) (c := c) g)) n (Fin.castAdd c j)
    simpa [algebraMapGenerators, toricGenerators] using this
  | zero => rw [toricMonomial_zero, map_one, map_one]; exact Subring.one_mem _
  | add x y _ _ hx hy => rw [toricMonomial_add, map_mul, map_mul]; exact Subring.mul_mem _ hx hy

theorem teichmuller_algebraMap_X_mem_frobeniusTeichmullerSubring {k : ℕ} (g : Fin k → Q) (n : ℕ) (i : Fin c) :
    teichmuller p (algebraMap (ToricPolynomialRing (ZMod p) Q c) B (MvPolynomial.X i)) ∈
      frobeniusTeichmullerSubring p (algebraMapGenerators B (toricGenerators (p := p) (c := c) g)) n := by
  have := teichmuller_mem_frobeniusTeichmullerSubring (p := p) (algebraMapGenerators B (toricGenerators (p := p) (c := c) g)) n (Fin.natAdd k i)
  simpa [algebraMapGenerators, toricGenerators] using this

variable [CharP (ToricPolynomialRing (ZMod p) Q c) p]

theorem isTeichmullerGeneratingSet_monomialSet {k : ℕ} (g : Fin k → Q) (hg : AddSubmonoid.closure (Set.range g) = ⊤) :
    IsTeichmullerGeneratingSet p B (toricGenerators (p := p) (c := c) g) (monomialSet Q c) where
  gen := closure_monomialSet_eq_top Q c
  mem := fun i => by
    refine Fin.addCases (fun j => ?_) (fun i => ?_) i
    · exact Or.inl ⟨g j, by simp [toricGenerators]⟩
    · exact Or.inr ⟨i, by simp [toricGenerators]⟩
  teich := fun n a ha => by
    rcases ha with ⟨q, rfl⟩ | ⟨i, rfl⟩
    · exact teichmuller_algebraMap_toricMonomial_mem_frobeniusTeichmullerSubring g hg n q
    · exact teichmuller_algebraMap_X_mem_frobeniusTeichmullerSubring g n i
  iota := fun n => by
    set s := algebraMapGenerators B (toricGenerators (p := p) (c := c) g) with hs
    have hpD : ((p : ℕ) : frobeniusTeichmullerSubring p s n ⧸ Ideal.span {(p : frobeniusTeichmullerSubring p s n)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    let χD : Multiplicative Q →* frobeniusTeichmullerSubring p s n ⧸ Ideal.span {(p : frobeniusTeichmullerSubring p s n)} :=
      { toFun := fun x => Ideal.Quotient.mk _
          ⟨teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd x))), teichmuller_algebraMap_toricMonomial_mem_frobeniusTeichmullerSubring g hg n _⟩
        map_one' := by
          have : (⟨teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd (1 : Multiplicative Q)))),
              teichmuller_algebraMap_toricMonomial_mem_frobeniusTeichmullerSubring g hg n _⟩ : frobeniusTeichmullerSubring p s n) = 1 :=
            Subtype.ext (show teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd (1 : Multiplicative Q)))) = 1 by
              rw [toAdd_one, toricMonomial_zero, map_one, map_one])
          rw [this, map_one]
        map_mul' := fun x y => by
          have : (⟨teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd (x * y)))),
              teichmuller_algebraMap_toricMonomial_mem_frobeniusTeichmullerSubring g hg n _⟩ : frobeniusTeichmullerSubring p s n) =
              ⟨teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd x))), teichmuller_algebraMap_toricMonomial_mem_frobeniusTeichmullerSubring g hg n _⟩ *
              ⟨teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd y))), teichmuller_algebraMap_toricMonomial_mem_frobeniusTeichmullerSubring g hg n _⟩ :=
            Subtype.ext (show teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd (x * y)))) =
              teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd x))) *
              teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd y))) by
              rw [toAdd_mul, toricMonomial_add, map_mul, map_mul])
          rw [this, map_mul] }
    obtain ⟨f, hf1, hf2⟩ := exists_ringHom_toricMonomial_X Q c p hpD χD (fun i => Ideal.Quotient.mk _
      ⟨teichmuller p (algebraMap _ B (MvPolynomial.X i)), teichmuller_algebraMap_X_mem_frobeniusTeichmullerSubring g n i⟩)
    refine ⟨f, fun a ha => ?_⟩
    rcases ha with ⟨q, rfl⟩ | ⟨i, rfl⟩
    · rw [hf1]; rfl
    · rw [hf2]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift
