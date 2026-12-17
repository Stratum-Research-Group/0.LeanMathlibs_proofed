import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FontaineThetaExtension
import Mathlib.RingTheory.Perfectoid.FontaineTheta
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace FontaineTheta

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω]

def preTiltOfCompatibleRoots (a : ℕ → Ω) (ha : ∀ k, a (k + 1) ^ p = a k) : PreTilt Ω p :=
  ⟨fun n => Ideal.Quotient.mk _ (a n), fun n => by rw [← map_pow, ha]⟩

theorem pow_prime_pow_eq_of_pow_succ_eq (a : ℕ → Ω) (ha : ∀ k, a (k + 1) ^ p = a k) (n : ℕ) : a n ^ p ^ n = a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, ha, ih]

theorem untilt_mk_eq [Fact ¬IsUnit (p : Ω)] [IsAdicComplete (Ideal.span {(p : Ω)}) Ω]
    (a : ℕ → Ω) (ha : ∀ k, a (k + 1) ^ p = a k) : (preTiltOfCompatibleRoots a ha).untilt = a 0 := by
  show Perfection.teichmuller p _ (preTiltOfCompatibleRoots a ha) = a 0
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨a n, rfl, ?_⟩
  rw [pow_prime_pow_eq_of_pow_succ_eq a ha n]

theorem subsingleton_of_isUnit_natCast (hc : IsAdicComplete (Ideal.span {(p : Ω)}) Ω)
    (hu : IsUnit (p : Ω)) : Subsingleton Ω := by
  have htop : Ideal.span {(p : Ω)} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : Ω, x = 0 := fun x => by
    apply hc.toIsHausdorff.haus' x
    intro n
    rw [htop, Ideal.top_pow, Submodule.top_smul]
    exact SModEq.top
  rw [h0 a, h0 b]

def ringHomToSubsingleton (A : Type) [Semiring A] (hΩ : Subsingleton Ω) : A →+* Ω where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

end FontaineTheta

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FontaineTheta in
theorem fontaineTheta_of_prime (p : ℕ) [Fact p.Prime] : HasFontaineTheta p := by
  intro N Ω _ hc π y hπ hy
  by_cases hu : IsUnit (p : Ω)
  · have hs := subsingleton_of_isUnit_natCast hc hu
    exact ⟨ringHomToSubsingleton _ hs, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  have : Fact ¬IsUnit (p : Ω) := ⟨hu⟩
  have : IsAdicComplete (Ideal.span {(p : Ω)}) Ω := hc
  let f : MvPolynomial (Fin (N + 1)) (ZMod p) →+* PreTilt Ω p :=
    MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) _)
      (Fin.cases (preTiltOfCompatibleRoots π hπ) (fun i => preTiltOfCompatibleRoots (y i) (hy i)))
  let g : PerfectClosureMvPolynomial p N →+* PreTilt Ω p := PerfectClosure.lift _ _ _ f
  have hg : ∀ j, g (perfectClosureX p N j) = f (MvPolynomial.X j) := fun j => rfl
  refine ⟨(WittVector.fontaineTheta Ω p).comp (WittVector.map g), ?_, fun i => ?_⟩
  · rw [RingHom.comp_apply, WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller, hg]
    simp only [f, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Fin.cases_zero]
    exact untilt_mk_eq π hπ
  · rw [RingHom.comp_apply, WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller, hg]
    simp only [f, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Fin.cases_succ]
    exact untilt_mk_eq (y i) (hy i)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
