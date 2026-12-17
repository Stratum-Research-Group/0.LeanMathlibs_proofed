import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RelativelyPerfectFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SplitToricFPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
import Mathlib.RingTheory.TensorProduct.Free
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricPBasis
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasisOfRing_fin_zero_of_pow_eq_self {A : Type*} [CommRing A] (h : ∀ x : A, x ^ p = x) (t : Fin 0 → A) : IsPBasisOfRing p t := by
  intro a
  refine ⟨fun _ => a, ?_, ?_⟩
  · simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, h]
  · intro c hc
    funext α
    have h1 : a = c α ^ p := by
      rw [hc]; simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, Subsingleton.elim _ α]
    rw [h1, h]

theorem isPBasisOfRing_cast {A : Type*} [CommRing A] {d d' : ℕ} (e : d = d') (t : Fin d → A) (ht : IsPBasisOfRing p t) :
    IsPBasisOfRing p (fun i : Fin d' => t (Fin.cast e.symm i)) := by
  subst e; simpa using ht

instance instCharPAddMonoidAlgebraZModTrivialMonoid : CharP (AddMonoidAlgebra (ZMod p) trivialMonoid) p := by
  refine charP_of_injective_algebraMap (R := ZMod p) ?_ p
  intro a b h
  simpa [AddMonoidAlgebra.coe_algebraMap] using h

theorem pow_char_monoidAlgebra_trivialMonoid : ∀ x : AddMonoidAlgebra (ZMod p) trivialMonoid, x ^ p = x := by
  have e : frobenius (AddMonoidAlgebra (ZMod p) trivialMonoid) p = RingHom.id _ := by
    refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) (fun q => ?_)
    · simp [frobenius_def, AddMonoidAlgebra.single_pow, ZMod.pow_card]
    · have hq : q = 0 := Subsingleton.elim _ _
      subst hq
      simp [frobenius_def, AddMonoidAlgebra.of_apply, ← AddMonoidAlgebra.one_def]
  intro x
  simpa [frobenius_def] using RingHom.congr_fun e x

theorem isPBasisOfRing_X (c : ℕ) : IsPBasisOfRing p (fun i : Fin c => (MvPolynomial.X i : ToricPolynomialRing (ZMod p) trivialMonoid c)) := by
  have h := PBasisPair.isPBasisOfRing_mvPolynomial (p := p) (N := c)
    (isPBasisOfRing_fin_zero_of_pow_eq_self (p := p) pow_char_monoidAlgebra_trivialMonoid (Fin.elim0 : Fin 0 → AddMonoidAlgebra (ZMod p) trivialMonoid))
  have h2 := isPBasisOfRing_cast (p := p) (zero_add c) _ h
  convert h2 using 1
  funext i
  have e0 : (fun i : Fin 0 => (MvPolynomial.C ((Fin.elim0 : Fin 0 → AddMonoidAlgebra (ZMod p) trivialMonoid) i) :
      MvPolynomial (Fin c) (AddMonoidAlgebra (ZMod p) trivialMonoid))) = Fin.elim0 := funext fun i => i.elim0
  rw [e0, Fin.elim0_append]
  simp

theorem frobeniusTwist_smul_eq (c : ℕ) (g : ToricPolynomialRing (ZMod p) trivialMonoid c) (f : FrobeniusTwist p (ToricPolynomialRing (ZMod p) trivialMonoid c)) :
    haveI : CharP (ToricPolynomialRing (ZMod p) trivialMonoid c) p := ToricRelativeFrobenius.charP_toricPolynomialRing trivialMonoid c
    g • f = (show FrobeniusTwist p (ToricPolynomialRing (ZMod p) trivialMonoid c) from g ^ p) * f := by
  rw [Algebra.smul_def]
  show (show FrobeniusTwist p (ToricPolynomialRing (ZMod p) trivialMonoid c) from
    (frobenius (ToricPolynomialRing (ZMod p) trivialMonoid c) p) (algebraMap (ToricPolynomialRing (ZMod p) trivialMonoid c) (ToricPolynomialRing (ZMod p) trivialMonoid c) g)) * f = _
  rw [Algebra.algebraMap_self, RingHom.id_apply, frobenius_def]

noncomputable def frobeniusMonomialBasis (c : ℕ) :
    haveI : CharP (ToricPolynomialRing (ZMod p) trivialMonoid c) p := ToricRelativeFrobenius.charP_toricPolynomialRing trivialMonoid c
    Module.Basis (Fin c → Fin p) (ToricPolynomialRing (ZMod p) trivialMonoid c) (FrobeniusTwist p (ToricPolynomialRing (ZMod p) trivialMonoid c)) :=
  haveI : CharP (ToricPolynomialRing (ZMod p) trivialMonoid c) p := ToricRelativeFrobenius.charP_toricPolynomialRing trivialMonoid c
  Module.Basis.mk (v := fun α => (show FrobeniusTwist p (ToricPolynomialRing (ZMod p) trivialMonoid c) from
      NilpotentLifting.monomial (fun i => (MvPolynomial.X i : ToricPolynomialRing (ZMod p) trivialMonoid c)) α))
    (Fintype.linearIndependent_iff.mpr fun g hg α => by
      simp only [frobeniusTwist_smul_eq] at hg
      have hg' : (0 : ToricPolynomialRing (ZMod p) trivialMonoid c) =
          ∑ α, g α ^ p * NilpotentLifting.monomial (fun i => (MvPolynomial.X i : ToricPolynomialRing (ZMod p) trivialMonoid c)) α := hg.symm
      have h0 : (0 : ToricPolynomialRing (ZMod p) trivialMonoid c) =
          ∑ α : Fin c → Fin p, (fun _ => (0 : ToricPolynomialRing (ZMod p) trivialMonoid c)) α ^ p *
            NilpotentLifting.monomial (fun i => (MvPolynomial.X i : ToricPolynomialRing (ZMod p) trivialMonoid c)) α := by
        simp [zero_pow hp.out.ne_zero]
      exact congrFun (((isPBasisOfRing_X (p := p) c) 0).unique hg' h0) α)
    (fun f _ => by
      obtain ⟨cf, hcf, -⟩ := (isPBasisOfRing_X (p := p) c) f
      refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨cf, ?_⟩
      simp only [frobeniusTwist_smul_eq]
      exact hcf.symm)

theorem isPBasisOfRing_of_isRelativelyPerfect (c : ℕ) {B : Type*} [CommRing B] [CharP B p] [Algebra (ToricPolynomialRing (ZMod p) trivialMonoid c) B]
    [CharP (ToricPolynomialRing (ZMod p) trivialMonoid c) p] (h : IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) trivialMonoid c) B) :
    IsPBasisOfRing p (fun i => algebraMap (ToricPolynomialRing (ZMod p) trivialMonoid c) B (MvPolynomial.X i)) := by
  obtain ⟨ρ, hρ, hbij⟩ := h
  let TB := Algebra.TensorProduct.basis B (frobeniusMonomialBasis (p := p) c)
  have hResidueSmulBasis : ∀ (γ : B) α, ρ (γ • TB α) =
      γ ^ p * NilpotentLifting.monomial (fun i => algebraMap (ToricPolynomialRing (ZMod p) trivialMonoid c) B (MvPolynomial.X i)) α := by
    intro γ α
    rw [Algebra.TensorProduct.basis_repr_symm_apply', frobeniusMonomialBasis, Module.Basis.mk_apply]
    refine (hρ γ (NilpotentLifting.monomial (fun i => (MvPolynomial.X i : ToricPolynomialRing (ZMod p) trivialMonoid c)) α)).trans ?_
    congr 1
    simp [NilpotentLifting.monomial, map_prod, map_pow]
  have hsum : ∀ γ : (Fin c → Fin p) → B, ρ (∑ α, γ α • TB α) =
      ∑ α, γ α ^ p * NilpotentLifting.monomial (fun i => algebraMap (ToricPolynomialRing (ZMod p) trivialMonoid c) B (MvPolynomial.X i)) α := by
    intro γ
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => hResidueSmulBasis (γ α) α
  intro b
  obtain ⟨z, rfl⟩ := hbij.2 b
  refine ⟨fun α => TB.repr z α, ?_, ?_⟩
  · show ρ z = _
    rw [← hsum]
    congr 1
    exact (TB.sum_repr z).symm
  · intro γ hγ
    have hz : ∑ α, γ α • TB α = z := hbij.1 (by rw [hsum]; exact hγ.symm)
    funext α
    rw [← hz]
    exact (congrFun (TB.repr_sum_self γ) α).symm

end ToricPBasis
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
