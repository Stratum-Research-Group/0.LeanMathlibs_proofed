import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.QuotientPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
universe u w
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

noncomputable def factorToModPMonomial (p : ℕ) {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) :
    S ⧸ Ideal.span {C.definingEquation p} →+* QuotientPMonomial p C :=
  Ideal.Quotient.factor (by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

noncomputable def reductionModPMonomial (c : ZariskiChart p π U) : c.A →+* QuotientPMonomial p c.C := (factorToModPMonomial p c.C).comp c.fch.ι

def homogeneousModPMonomial {j : ℕ} (G : TorusGrading Λ K j) (c : ZariskiChart p π U) (l : Fin j → ℤ) : AddSubgroup c.S where
  carrier := {s | ∃ a : c.A, (a : K) ∈ G.pc l ∧ Ideal.Quotient.mk _ s = reductionModPMonomial c a}
  zero_mem' := ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨a + b, add_mem ha hb, by rw [map_add, map_add, h, h']⟩
  neg_mem' := by
    rintro _ ⟨a, ha, h⟩
    exact ⟨-a, neg_mem ha, by rw [map_neg, map_neg, h]⟩

def KerLeKerReduction {κ : Type u} [CommRing κ] (red : Λ →+* κ) (c : ZariskiChart p π U) : Prop :=
  RingHom.ker red ≤ RingHom.ker ((reductionModPMonomial c).comp (algebraMap Λ c.A))
end

def ExistsWittBase (p : ℕ) [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [Field κ] (red : Λ →+* κ) {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∃ (_ : IsLocalRing Λ) (_ : CharP κ p) (e : ℕ) (s : Fin e → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
