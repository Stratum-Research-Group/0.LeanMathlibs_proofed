import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PolynomialLocalizationCandidate
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenStructureTheorem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
open IsLocalRing Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing

attribute [local instance] ZMod.algebra

theorem existsCohenRing : ExistsCohenRing.{u} := by
  intro p _ κ _ _ _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ZMod p) κ
  let j : MvPolynomial s ℤ →+* AlgebraicClosure (FractionRing (MvPolynomial s ℤ)) :=
    (algebraMap (FractionRing (MvPolynomial s ℤ)) (AlgebraicClosure (FractionRing (MvPolynomial s ℤ)))).comp
      (algebraMap (MvPolynomial s ℤ) (FractionRing (MvPolynomial s ℤ)))
  have hj : Function.Injective j :=
    (algebraMap (FractionRing (MvPolynomial s ℤ)) _).injective.comp (IsFractionRing.injective _ _)
  have : CharZero (AlgebraicClosure (FractionRing (MvPolynomial s ℤ))) :=
    (RingHom.charZero_iff hj).1 inferInstance
  let c0 : PartialCohenSubring p (AlgebraicClosure (FractionRing (MvPolynomial s ℤ))) κ s := polynomialLocalizationCandidate j hs.1 hj
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ Set.univ
    (fun c _ hc y hy => ⟨chainUpperBound c hc y hy, trivial, fun z hz => le_chainUpperBound c hc y hy hz⟩) c0 trivial
  have hle : ∀ z ∈ Algebra.adjoin (ZMod p) (Set.range ((↑) : s → κ)), z ∈ m.residueSubfield := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨b, hb⟩, rfl⟩ := hx
      obtain ⟨x, hx, hxb⟩ := m.base b hb
      exact (m.mem_residueSubfield _).2 ⟨⟨x, hx⟩, hxb⟩
    | algebraMap r =>
      rw [← ZMod.natCast_zmod_val r, map_natCast]
      exact natCast_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hsurj : Function.Surjective m.toRingHom := by
    intro α
    by_contra hα
    have halg := (hs.isAlgebraic).isAlgebraic α
    obtain ⟨q, hq0, hqα⟩ := halg
    let incl : Algebra.adjoin (ZMod p) (Set.range ((↑) : s → κ)) →+* m.residueSubfield :=
      { toFun := fun z => ⟨(z : κ), hle z z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hincl : Function.Injective incl := fun x y h =>
      Subtype.ext (congrArg (fun z : m.residueSubfield => (z : κ)) h)
    have hk : IsAlgebraic m.residueSubfield α := by
      refine ⟨q.map incl, (Polynomial.map_ne_zero_iff hincl).2 hq0, ?_⟩
      rw [aeval_def, eval₂_map]
      rw [aeval_def] at hqα
      have hcomp : (algebraMap m.residueSubfield κ).comp incl =
          algebraMap (Algebra.adjoin (ZMod p) (Set.range ((↑) : s → κ))) κ := RingHom.ext fun _ => rfl
      rw [hcomp]
      exact hqα
    obtain ⟨b, hmb, x, hx, hxα⟩ := m.exists_ge_residueMap_eq_of_isIntegral α hk.isIntegral
    have hbm : b ≤ m := hm.2 trivial hmb
    exact hα ⟨⟨x, hbm.1 hx⟩, by rw [PartialCohenSubring.toRingHom_apply, hbm.2 x hx, hxα]⟩
  have := m.isDiscreteValuationRing_subring
  have hmax : maximalIdeal m.S = Ideal.span {((p : ℕ) : m.S)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 m.irreducible_natCast_prime
  have hker : RingHom.ker m.toRingHom = maximalIdeal m.S := by
    ext y; rw [RingHom.mem_ker, m.toRingHom_eq_zero_iff, hmax]
  exact exists_isCohenRing_adicCompletion_of_dvr p κ m.S hmax
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
