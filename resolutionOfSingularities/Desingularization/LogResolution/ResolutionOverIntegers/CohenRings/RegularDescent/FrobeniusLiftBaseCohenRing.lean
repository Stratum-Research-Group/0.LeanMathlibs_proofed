import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace WeightedFiltrationFrobeniusLift

theorem mk_add_pow_prime (p : ℕ) [hp : Fact p.Prime] (Λ : Type*) [CommRing Λ] (x y : Λ) :
    Ideal.Quotient.mk (Ideal.span {(p : Λ)}) ((x + y) ^ p) =
      Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (x ^ p) + Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (y ^ p) := by
  rcases subsingleton_or_nontrivial (Λ ⧸ Ideal.span {(p : Λ)}) with h | h
  · exact Subsingleton.elim _ _
  · have h0 : ((p : ℕ) : Λ ⧸ Ideal.span {(p : Λ)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have : CharP (Λ ⧸ Ideal.span {(p : Λ)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 h0
    simp only [map_pow, map_add]
    exact add_pow_char _ _ _

noncomputable def frobeniusModP (p : ℕ) [hp : Fact p.Prime] (Λ : Type*) [CommRing Λ] : Λ →+* Λ ⧸ Ideal.span {(p : Λ)} where
  toFun x := Ideal.Quotient.mk _ (x ^ p)
  map_one' := by simp
  map_mul' x y := by simp [mul_pow]
  map_zero' := by simp [hp.out.ne_zero]
  map_add' x y := mk_add_pow_prime p Λ x y

theorem formalEtaleTarget_span_natCast_of_isAdicComplete (p : ℕ) {S : Type*} [CommRing S] (h : IsAdicComplete (Ideal.span {(p : S)}) S) :
    FormalEtaleTarget p (Ideal.span {(p : S)}) (Ideal.span {(p : S)}) := by
  refine ⟨⟨{(p : S)}, by simp⟩, h, ⟨1, by simp⟩, le_rfl, ?_⟩
  apply le_antisymm
  · exact (iInf_le _ 1).trans (by simp)
  · exact le_iInf fun _ => le_sup_left

theorem existsUnique_frobeniusLift_of_isPBasisPair (p : ℕ) [hp : Fact p.Prime] {Λ : Type u} [CommRing Λ] {d : ℕ} {u : Fin d → Λ}
    (h : IsPBasisPair p u) :
    ∃! φ : Λ →+* Λ, (∀ i, φ (u i) = u i ^ p) ∧ ∀ x, (p : Λ) ∣ φ x - x ^ p := by
  have hT := formalEtaleTarget_span_natCast_of_isAdicComplete p h.2.1
  obtain ⟨f, hf1, hf2⟩ := formalEtaleLiftExists p Λ d u h Λ _ _ hT (frobeniusModP p Λ) (fun i => u i ^ p) (fun i => rfl)
  have hf3 : ∀ x, (p : Λ) ∣ f x - x ^ p := by
    intro x
    have hx : Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (f x) = Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (x ^ p) :=
      congrArg (fun g => g x) hf1
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    exact hx
  refine ⟨f, ⟨hf2, hf3⟩, ?_⟩
  rintro g ⟨hg1, hg2⟩
  refine FormalEtaleLiftUniqueness.formalEtaleLiftUnique p Λ d u h Λ _ _ hT g f (fun i => by rw [hg1, hf2]) (fun x => ?_)
  rw [Ideal.mem_span_singleton]
  have : g x - f x = (g x - x ^ p) - (f x - x ^ p) := by ring
  rw [this]
  exact dvd_sub (hg2 x) (hf3 x)

theorem isPBasisPair_of_isCohenRing (p : ℕ) [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {O : Type u} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (hO : IsCohenRing p κ O) (red : O →+* κ) (hred : Function.Surjective red)
    (hker : RingHom.ker red = IsLocalRing.maximalIdeal O) {e : ℕ} (s : Fin e → O)
    (hs : IsPBasis p (fun i => red (s i))) : IsPBasisPair p s := by
  have hp0 : (p : O) ≠ 0 := by
    intro h0
    have hm := hO.maxl
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hm
    exact IsDiscreteValuationRing.not_a_field O hm
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    exact mul_left_cancel₀ hp0 (by simpa [smul_eq_mul] using hab)
  · rw [← hO.maxl]; exact hO.complete
  · exact PBasisPair.isPBasis_mk_of_ker_eq_span red hred (hker.trans hO.maxl) s ((isPBasis_iff_isPBasisOfRing _).1 hs)

end WeightedFiltrationFrobeniusLift

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightedFiltrationFrobeniusLift in
theorem existsFrobeniusLiftBaseCohenRing : ExistsFrobeniusLiftBaseCohenRing.{u} := by
  intro p hp κ _ _ e sb hsb O _ _ _ hO
  obtain ⟨ε⟩ := hO.res
  let red : O →+* κ := ε.toRingHom.comp (IsLocalRing.residue O)
  have hred : Function.Surjective red := ε.surjective.comp IsLocalRing.residue_surjective
  have hker : RingHom.ker red = IsLocalRing.maximalIdeal O := by
    ext x
    simp [red, RingHom.mem_ker, IsLocalRing.residue_eq_zero_iff]
  choose s hs using fun i => hred (sb i)
  have hpb : IsPBasis p (fun i => red (s i)) := by simpa [hs] using hsb
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := existsUnique_frobeniusLift_of_isPBasisPair p (isPBasisPair_of_isCohenRing p hO red hred hker s hpb)
  refine ⟨red, s, φ, hs, ?_⟩
  exact {
    noeth := inferInstance
    maxl := by rw [hO.maxl]; simp
    dim := by rw [IsDiscreteValuationRing.ringKrullDim_eq_one O]; rfl
    complete := hO.complete
    red_surj := hred
    red_ker := hker
    pbasis := hpb
    frob_s := hφ1
    frob_t := fun i => i.elim0
    frob_lift := hφ2 }

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
