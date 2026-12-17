import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompletedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Mathlib.RingTheory.AdicCompletion.LocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
universe u

section
variable {p n : ℕ} {S : Type u} [CommRing S]

noncomputable abbrev adicIdealPolynomial (C : StrictLogChart p n S) (e : ℕ) : Ideal (MvPolynomial (Fin e) S) := C.completionIdeal.map MvPolynomial.C

structure IsCompletedPolynomialRing (C : StrictLogChart p n S) (e : ℕ) (T : Type u) [CommRing T] (ι : MvPolynomial (Fin e) S →+* T) : Prop where
  complete : IsAdicComplete (Ideal.span {(p : T), ι (MvPolynomial.C C.monomial)}) T
  surj : ∀ (m : ℕ) (a : T), ∃ f : MvPolynomial (Fin e) S, a - ι f ∈ Ideal.span {(p : T), ι (MvPolynomial.C C.monomial)} ^ m
  inj : ∀ (m : ℕ) (f : MvPolynomial (Fin e) S), ι f ∈ Ideal.span {(p : T), ι (MvPolynomial.C C.monomial)} ^ m → f ∈ adicIdealPolynomial C e ^ m

end

def ExistsChartOnCompletedPolynomial (p : ℕ) : Prop :=
  ∀ (n e : ℕ) (S T : Type u) [CommRing S] [CommRing T] (C : StrictLogChart p n S) (ι : MvPolynomial (Fin e) S →+* T),
    IsCompletedPolynomialRing C e T ι → IsNoetherianRing T →
    ∃ C' : StrictLogChart p (n + e) T, (∀ i, C'.coord (Fin.castAdd e i) = ι (MvPolynomial.C (C.coord i))) ∧
      (∀ k, C'.coord (Fin.natAdd n k) = ι (MvPolynomial.X k)) ∧ C'.xs = C.xs.map (Fin.castAddEmb e) ∧
      (∀ i, C'.α (Fin.castAdd e i) = C.α i) ∧ (∀ k, C'.α (Fin.natAdd n k) = 0) ∧ C'.g = ι (MvPolynomial.C C.g)

section
variable {p n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (e : ℕ)

abbrev CompletedPolynomialRing : Type u := AdicCompletion (adicIdealPolynomial C e) (MvPolynomial (Fin e) S)

noncomputable def toCompletion : MvPolynomial (Fin e) S →+* CompletedPolynomialRing C e := algebraMap (MvPolynomial (Fin e) S) (CompletedPolynomialRing C e)

theorem span_p_monomial_eq_map_adicIdealPolynomial : Ideal.span {(p : CompletedPolynomialRing C e), toCompletion C e (MvPolynomial.C C.monomial)} = (adicIdealPolynomial C e).map (toCompletion C e) := by
  show _ = (C.completionIdeal.map MvPolynomial.C).map (toCompletion C e)
  rw [Ideal.map_map, StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]
  rfl

theorem adicCompletionEval_toCompletion (m : ℕ) (r : MvPolynomial (Fin e) S) :
    AdicCompletion.evalₐ (adicIdealPolynomial C e) m (toCompletion C e r) = Ideal.Quotient.mk _ r := by
  rw [toCompletion, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]

theorem mem_span_pow_of_adicCompletionEval_eq_zero (hS : IsNoetherianRing S) (m : ℕ) (x : CompletedPolynomialRing C e)
    (hx : AdicCompletion.evalₐ (adicIdealPolynomial C e) m x = 0) :
    x ∈ Ideal.span {(p : CompletedPolynomialRing C e), toCompletion C e (MvPolynomial.C C.monomial)} ^ m := by
  have fg : (adicIdealPolynomial C e).FG := IsNoetherian.noetherian _
  have hle : (adicIdealPolynomial C e) ^ m ≤ (adicIdealPolynomial C e) ^ m • (⊤ : Ideal (MvPolynomial (Fin e) S)) := by
    rw [smul_eq_mul, Ideal.mul_top]
  have h1 : AdicCompletion.eval (adicIdealPolynomial C e) (MvPolynomial (Fin e) S) m x = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval (adicIdealPolynomial C e) x hle, hx, map_zero]
  have h2 : x ∈ ((adicIdealPolynomial C e) ^ m • ⊤ : Submodule (MvPolynomial (Fin e) S) (CompletedPolynomialRing C e)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (M := MvPolynomial (Fin e) S) (n := m) fg]
    exact LinearMap.mem_ker.mpr h1
  rw [Ideal.smul_top_eq_map] at h2
  rw [span_p_monomial_eq_map_adicIdealPolynomial, ← Ideal.map_pow]
  exact h2

theorem adicCompletionEval_eq_zero_of_mem_span_pow (m : ℕ) (x : CompletedPolynomialRing C e)
    (hx : x ∈ Ideal.span {(p : CompletedPolynomialRing C e), toCompletion C e (MvPolynomial.C C.monomial)} ^ m) :
    AdicCompletion.evalₐ (adicIdealPolynomial C e) m x = 0 := by
  rw [span_p_monomial_eq_map_adicIdealPolynomial, ← Ideal.map_pow] at hx
  let f : CompletedPolynomialRing C e →+* MvPolynomial (Fin e) S ⧸ adicIdealPolynomial C e ^ m := (AdicCompletion.evalₐ (adicIdealPolynomial C e) m).toRingHom
  have h1 := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_map] at h1
  have hc : f.comp (toCompletion C e) = Ideal.Quotient.mk _ := RingHom.ext fun r => adicCompletionEval_toCompletion C e m r
  rw [hc, Ideal.map_quotient_self, Ideal.mem_bot] at h1
  exact h1

theorem isCompletedPolynomialRing_completedPolynomialRing : IsCompletedPolynomialRing C e (CompletedPolynomialRing C e) (toCompletion C e) := by
  haveI := C.noeth
  have fg : (adicIdealPolynomial C e).FG := IsNoetherian.noetherian _
  refine ⟨?_, fun m a => ?_, fun m f hf => ?_⟩
  · rw [span_p_monomial_eq_map_adicIdealPolynomial]; exact AdicCompletion.isAdicComplete_self (adicIdealPolynomial C e) fg
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (adicIdealPolynomial C e) m a)
    refine ⟨r, mem_span_pow_of_adicCompletionEval_eq_zero C e C.noeth m _ ?_⟩
    rw [map_sub, adicCompletionEval_toCompletion, hr, sub_self]
  · have h1 := adicCompletionEval_eq_zero_of_mem_span_pow C e m _ hf
    rw [adicCompletionEval_toCompletion, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1

instance instIsNoetherianRingCompletedPolynomialRing : IsNoetherianRing (CompletedPolynomialRing C e) := by
  haveI := C.noeth
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian.{u} (MvPolynomial (Fin e) S) (adicIdealPolynomial C e)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
