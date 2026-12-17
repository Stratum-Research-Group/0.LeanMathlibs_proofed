import Foliation.AllRanks.Local.Slicing.Defs
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian
import Foliation.Curves.LocalToGlobal.HenselizationAlongValuation

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts

section Hens

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {κ : IntermediateField k E} {R : Subalgebra k E} {W : Type} {y : W → R}

def coeffFieldToSubringHom (hk : ∀ c ∈ κ, c ∈ R) : κ →+* R where
  toFun c := ⟨c, hk c c.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

theorem isLocalRing_of_isHenselizationAtOrigin (h : IsHenselizationAtOrigin κ R y) : IsLocalRing R := by
  obtain ⟨-, hHL, -⟩ := h
  exact hHL.toIsLocalRing

theorem exists_residue_retraction (h : IsHenselizationAtOrigin κ R y) [IsLocalRing R] :
    ∃ π : R →+* κ, (∀ (c : κ) (hc : (c : E) ∈ R), π ⟨c, hc⟩ = c) ∧ (∀ v, π (y v) = 0) ∧
      ∀ z : R, z ∈ maximalIdeal R ↔ π z = 0 := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := h
  obtain ⟨π, hπ, -⟩ := hUP κ (fun _ => (0 : κ)) (fun _ => Ideal.zero_mem _)
  refine ⟨π, fun c hc => hπ.1 c hc, hπ.2, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have hle : Ideal.span (Set.range y) ≤ RingHom.ker π := by
      rw [Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      exact (RingHom.mem_ker).2 (hπ.2 v)
    rw [← hspan] at hz
    exact (RingHom.mem_ker).1 (hle hz)
  · rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map π
    rw [hz] at this
    exact not_isUnit_zero this

theorem algebraicIndependent_vars_of_isHenselizationAtOrigin [Finite W] (h : IsHenselizationAtOrigin κ R y) :
    AlgebraicIndependent κ (fun v => ((y v : R) : E)) := by
  classical
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := h
  have : HenselianLocalRing (MvPowerSeries W κ) := Curves.Local.Derivations.mvPowerSeries_henselian W κ
  have hX : ∀ v, (MvPowerSeries.X v : MvPowerSeries W κ) ∈ maximalIdeal (MvPowerSeries W κ) := by
    intro v
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  obtain ⟨ψ, hψ, -⟩ := hUP (MvPowerSeries W κ) (fun v => MvPowerSeries.X v) hX
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have e1 : ((R.val : R →+* E)).comp (MvPolynomial.eval₂Hom (coeffFieldToSubringHom hk) y) =
      (MvPolynomial.aeval (fun v => ((y v : R) : E)) : MvPolynomial W κ →ₐ[κ] E).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [coeffFieldToSubringHom]
    · intro v
      simp
  have hp' : MvPolynomial.eval₂Hom (coeffFieldToSubringHom hk) y p = 0 := by
    apply Subtype.ext
    have := congrArg (fun f => f p) e1
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [ZeroMemClass.coe_zero, ← hp]
    exact this
  have e2 : ψ.comp (MvPolynomial.eval₂Hom (coeffFieldToSubringHom hk) y) = MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_C]
      exact hψ.1 a (hk a a.2)
    · intro v
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X]
      exact hψ.2 v
  have := congrArg (fun f => f p) e2
  simp only [RingHom.comp_apply, hp', map_zero, MvPolynomial.coeToMvPowerSeries.ringHom_apply] at this
  exact MvPolynomial.coe_injective W κ (by rw [← this]; rfl)

end Hens

section Dom

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (V : ValuationSubring E)

theorem valuation_le_one_of_mem_valuationSubring {z : E} (hz : z ∈ V) : V.valuation z ≤ 1 := (V.valuation_le_one_iff z).2 hz

theorem valuation_eq_one_of_isUnit_subalgebra {S : Subalgebra k E} (hSV : ∀ s ∈ S, s ∈ V) {z : S} (hz : IsUnit z) :
    V.valuation (z : E) = 1 := by
  obtain ⟨u, rfl⟩ := hz
  have e : V.valuation ((u : S) : E) * V.valuation (((u⁻¹ : Sˣ) : S) : E) = 1 := by
    rw [← map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, map_one]
  exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V (valuation_le_one_of_mem_valuationSubring V (hSV _ (u : S).2))
    (valuation_le_one_of_mem_valuationSubring V (hSV _ ((u⁻¹ : Sˣ) : S).2)) e

theorem valuation_lt_one_of_mem_maximalIdeal {S : Subalgebra k E} [IsLocalRing S] (hSV : ∀ s ∈ S, s ∈ V)
    (hdom : ∀ s ∈ S, V.valuation s = 1 → s⁻¹ ∈ S) {z : S} (hz : z ∈ maximalIdeal S) :
    V.valuation (z : E) < 1 := by
  rcases lt_or_eq_of_le (valuation_le_one_of_mem_valuationSubring V (hSV _ z.2)) with h | h
  · exact h
  · exfalso
    have hz0 : (z : E) ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h
    have hu : IsUnit z := IsUnit.of_mul_eq_one (⟨(z : E)⁻¹, hdom _ z.2 h⟩ : S)
      (Subtype.ext (mul_inv_cancel₀ hz0))
    exact (mem_maximalIdeal _ |>.1 hz) hu

theorem mem_maximalIdeal_iff_valuation_lt_one {S : Subalgebra k E} [IsLocalRing S] (hSV : ∀ s ∈ S, s ∈ V)
    (hdom : ∀ s ∈ S, V.valuation s = 1 → s⁻¹ ∈ S) (z : S) :
    z ∈ maximalIdeal S ↔ V.valuation (z : E) < 1 := by
  refine ⟨valuation_lt_one_of_mem_maximalIdeal V hSV hdom, fun h => ?_⟩
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact absurd (valuation_eq_one_of_isUnit_subalgebra V hSV hu) (ne_of_lt h)

end Dom

section Poly

variable {E : Type u} [Field E] {W : Type*}

theorem aeval_sub_algebraMap_constantCoeff_mem {K B : Type*} [CommRing K] [CommRing B] [Algebra K B] (I : Ideal B) (b : W → B)
    (hb : ∀ v, b v ∈ I) (p : MvPolynomial W K) :
    MvPolynomial.aeval b p - algebraMap K B (MvPolynomial.constantCoeff p) ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := I.add_mem hp hq
    simp only [map_add]
    convert this using 1
    ring
  | mul_X p v _ =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact I.mul_mem_left _ (hb v)

variable (V : ValuationSubring E)

theorem valuation_aeval_sub_constantCoeff_lt_one {K : Type*} [CommRing K] [Algebra K E] (hK : ∀ c : K, V.valuation (algebraMap K E c) ≤ 1)
    (x : W → E) (hx : ∀ v, V.valuation (x v) < 1) (p : MvPolynomial W K) :
    V.valuation (MvPolynomial.aeval x p - algebraMap K E (MvPolynomial.constantCoeff p)) < 1 ∧
      V.valuation (MvPolynomial.aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hK a]
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · have e : MvPolynomial.aeval x (p + q) - algebraMap K E (MvPolynomial.constantCoeff (p + q)) =
          (MvPolynomial.aeval x p - algebraMap K E (MvPolynomial.constantCoeff p)) +
          (MvPolynomial.aeval x q - algebraMap K E (MvPolynomial.constantCoeff q)) := by
        simp only [map_add]; ring
      rw [e]
      exact Valuation.map_add_lt _ hp.1 hq.1
    · rw [map_add]
      exact Valuation.map_add_le _ hp.2 hq.2
  | mul_X p v hp =>
    have e : MvPolynomial.aeval x (p * MvPolynomial.X v) -
        algebraMap K E (MvPolynomial.constantCoeff (p * MvPolynomial.X v)) = MvPolynomial.aeval x p * x v := by
      simp
    have hlt : V.valuation (MvPolynomial.aeval x p * x v) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hp.2) (hx v)
    refine ⟨by rw [e]; exact hlt, ?_⟩
    have e' : MvPolynomial.aeval x (p * MvPolynomial.X v) = MvPolynomial.aeval x p * x v := by simp
    rw [e']
    exact le_of_lt hlt

theorem valuation_aeval_eq_one_iff {K : Type*} [Field K] [Algebra K E]
    (hK1 : ∀ c : K, c ≠ 0 → V.valuation (algebraMap K E c) = 1)
    (x : W → E) (hx : ∀ v, V.valuation (x v) < 1) (p : MvPolynomial W K) :
    V.valuation (MvPolynomial.aeval x p) = 1 ↔ MvPolynomial.constantCoeff p ≠ 0 := by
  have hK : ∀ c : K, V.valuation (algebraMap K E c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hK1 c hc).le
  obtain ⟨h1, -⟩ := valuation_aeval_sub_constantCoeff_lt_one V hK x hx p
  constructor
  · intro h h0
    rw [h0, map_zero, sub_zero, h] at h1
    exact lt_irrefl _ h1
  · intro h0
    have e : MvPolynomial.aeval x p = algebraMap K E (MvPolynomial.constantCoeff p) +
        (MvPolynomial.aeval x p - algebraMap K E (MvPolynomial.constantCoeff p)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hK1 _ h0]; exact h1), hK1 _ h0]

theorem valuation_aeval_lt_one_iff {K : Type*} [Field K] [Algebra K E]
    (hK1 : ∀ c : K, c ≠ 0 → V.valuation (algebraMap K E c) = 1)
    (x : W → E) (hx : ∀ v, V.valuation (x v) < 1) (p : MvPolynomial W K) :
    V.valuation (MvPolynomial.aeval x p) < 1 ↔ MvPolynomial.constantCoeff p = 0 := by
  have hK : ∀ c : K, V.valuation (algebraMap K E c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hK1 c hc).le
  obtain ⟨-, h2⟩ := valuation_aeval_sub_constantCoeff_lt_one V hK x hx p
  have key := valuation_aeval_eq_one_iff V hK1 x hx p
  constructor
  · intro h
    by_contra h0
    rw [key.2 h0] at h
    exact lt_irrefl _ h
  · intro h0
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · exact absurd h0 (key.1 h)

end Poly

end Foliation.AllRanks.Local.Slicing
