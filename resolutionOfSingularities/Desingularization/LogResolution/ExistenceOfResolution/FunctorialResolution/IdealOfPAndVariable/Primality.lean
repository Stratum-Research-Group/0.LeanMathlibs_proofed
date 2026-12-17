import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.Primality
open Algebra MvPolynomial

section

variable {n : ℕ} (p : ℕ) [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable (l : Fin n) : Ideal (MvPolynomial (Fin n) ℤ) :=
  Ideal.span {MvPolynomial.C ((p : ℕ) : ℤ), MvPolynomial.X l}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable_isPrime (l : Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable p l).IsPrime := by
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p))
  have hK : (Ideal.span {(X l : MvPolynomial (Fin n) (ZMod p))}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero l)).2 MvPolynomial.X_prime
  suffices h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable p l = (Ideal.span {(X l : MvPolynomial (Fin n) (ZMod p))}).comap φ by
    rw [h]
    exact Ideal.comap_isPrime _ _
  apply le_antisymm
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable, Ideal.span_le]
    rintro x (rfl | rfl)
    · simp [φ]
    · simp only [SetLike.mem_coe, Ideal.mem_comap, φ, MvPolynomial.map_X]
      exact Ideal.subset_span rfl
  · intro f hf
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hf
    obtain ⟨g, hg⟩ := hf
    obtain ⟨g', rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
      (fun x => ZMod.intCast_surjective x) g
    have hker : f - g' * X l ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul]
      simp only [φ, MvPolynomial.map_X] at hg ⊢
      rw [hg]
      simp
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span,
      Set.image_singleton] at hker
    have h1 : Ideal.span {MvPolynomial.C ((p : ℕ) : ℤ)} ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable p l :=
      Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    have h2 : g' * X l ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable p l :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have := Ideal.add_mem _ (h1 hker) h2
    simpa using this

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.instIsDomainQuotientSpanPAndVariable (l : Fin n) :
    IsDomain (MvPolynomial (Fin n) ℤ ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable p l) :=
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.spanPAndVariable_isPrime p l; Ideal.Quotient.isDomain _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealOfPAndVariable.Primality
