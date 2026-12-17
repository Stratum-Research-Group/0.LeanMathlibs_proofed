import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.EtalePointProperty
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O)

def valuationMaximalIdeal : Ideal O where
  carrier := {c | V.v c < 1}
  add_mem' := fun ha hb => lt_of_le_of_lt (V.v.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left bot_le (V.le_one c)) hx

theorem mem_valuationMaximalIdeal (c : O) : c ∈ valuationMaximalIdeal V ↔ V.v c < 1 := Iff.rfl

instance instIsPrimeValuationMaximalIdeal : (valuationMaximalIdeal V).IsPrime where
  ne_top' := fun h => by
    have : (1 : O) ∈ valuationMaximalIdeal V := h ▸ Submodule.mem_top
    rw [mem_valuationMaximalIdeal, map_one] at this
    exact lt_irrefl _ this
  mem_or_mem' := by
    intro a b h
    rw [mem_valuationMaximalIdeal, mem_valuationMaximalIdeal]
    rw [mem_valuationMaximalIdeal, map_mul] at h
    by_contra hn
    push_neg at hn
    have ha : V.v a = 1 := le_antisymm (V.le_one a) hn.1
    have hb : V.v b = 1 := le_antisymm (V.le_one b) hn.2
    rw [ha, hb, mul_one] at h
    exact lt_irrefl _ h

noncomputable def untiltResidueMap {ξ : WittVector p O} (hd : IsDistinguished V ξ) : UntiltRing V ξ →+* O ⧸ valuationMaximalIdeal V :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (valuationMaximalIdeal V)).comp WittVector.constantCoeff) (fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (valuation_constantCoeff_lt_one_of_mem_span V hd ha))

theorem untiltResidueMap_mk {ξ : WittVector p O} (hd : IsDistinguished V ξ) (a : WittVector p O) :
    untiltResidueMap V hd (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk (valuationMaximalIdeal V) (WittVector.constantCoeff a) := rfl

end

section

theorem exists_ringHom_comp_eq_of_localization {Bp R L : Type*} [CommRing Bp] [CommRing R] [Field L] (ψ : Bp →+* R)
    (hinj : Function.Injective ψ) (g : Bp) (hgu : IsUnit (ψ g))
    (hsurj : ∀ z : R, ∃ (F : Bp) (k : ℕ), z * ψ g ^ k = ψ F) (Φ : Bp →+* L) (hΦg : Φ g ≠ 0) :
    ∃ η : R →+* L, η.comp ψ = Φ := by
  letI : Algebra Bp R := ψ.toAlgebra
  have hloc : IsLocalization (Submonoid.powers g) R := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨y, k, rfl⟩
      show IsUnit (ψ (g ^ k))
      rw [map_pow]
      exact hgu.pow k
    · intro z
      obtain ⟨F, k, e⟩ := hsurj z
      exact ⟨⟨F, ⟨g ^ k, k, rfl⟩⟩, by show z * ψ (g ^ k) = ψ F; rw [map_pow]; exact e⟩
    · intro x y hxy
      exact ⟨1, by rw [hinj hxy]⟩
  have hu : ∀ y : Submonoid.powers g, IsUnit (Φ y) := by
    rintro ⟨y, k, rfl⟩
    show IsUnit (Φ (g ^ k))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.2 hΦg).pow k
  exact ⟨IsLocalization.lift hu, IsLocalization.lift_comp hu⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent
