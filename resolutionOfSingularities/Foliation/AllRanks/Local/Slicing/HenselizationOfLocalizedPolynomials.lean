import Foliation.AllRanks.Local.Slicing.LocalizedPolynomialsAtOrigin
import Foliation.Curves.LocalToGlobal.HenselizationAlongValuationUniversal
import Foliation.Curves.LocalToGlobal.StrictHenselizationValuation
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodEtaleInvariance
import Foliation.Algebra.HenselianValuationRing

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal

section Val

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (V : ValuationSubring E)
variable {K : IntermediateField k E} {W : Type} {x : W → E}

theorem valuation_algebraMap_eq_one_of_ne_zero (hK1 : ∀ c ∈ K, c ≠ 0 → V.valuation c = 1) :
    ∀ c : K, c ≠ 0 → V.valuation (algebraMap K E c) = 1 := fun c hc =>
  hK1 c c.2 (fun h => hc (Subtype.ext h))

variable (hK1 : ∀ c ∈ K, c ≠ 0 → V.valuation c = 1) (hx : ∀ v, V.valuation (x v) < 1)
include hK1 hx

theorem valuation_aeval_eq_one_of_constantCoeff_ne_zero {q : MvPolynomial W K} (hq : MvPolynomial.constantCoeff q ≠ 0) :
    V.valuation (MvPolynomial.aeval x q) = 1 :=
  (valuation_aeval_eq_one_iff V (valuation_algebraMap_eq_one_of_ne_zero V hK1) x hx q).2 hq

theorem localPolyAtOrigin_le_valuationSubring : ∀ s ∈ localPolyAtOrigin K x, s ∈ V := by
  rintro _ ⟨p, q, hq0, hq1, rfl⟩
  have hK : ∀ c : K, V.valuation (algebraMap K E c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (valuation_algebraMap_eq_one_of_ne_zero V hK1 c hc).le
  rw [← V.valuation_le_one_iff, map_div₀, valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1 hx hq0, div_one]
  exact (valuation_aeval_sub_constantCoeff_lt_one V hK x hx p).2

theorem inv_mem_localPolyAtOrigin_of_valuation_eq_one : ∀ s ∈ localPolyAtOrigin K x, V.valuation s = 1 → s⁻¹ ∈ localPolyAtOrigin K x := by
  rintro _ ⟨p, q, hq0, hq1, rfl⟩ h1
  rw [map_div₀, valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1 hx hq0, div_one] at h1
  have hp0 : MvPolynomial.constantCoeff p ≠ 0 := (valuation_aeval_eq_one_iff V (valuation_algebraMap_eq_one_of_ne_zero V hK1) x hx p).1 h1
  have hp1 : MvPolynomial.aeval x p ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
  exact ⟨q, p, hp0, hp1, by rw [inv_div]⟩

end Val

section Lift

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {W : Type} {x : W → E}
variable {B : Type*} [CommRing B] [IsLocalRing B] [Algebra K B] (b : W → B) (hb : ∀ v, b v ∈ maximalIdeal B)
include hb

theorem isUnit_aeval_of_constantCoeff_ne_zero {q : MvPolynomial W K} (hq : MvPolynomial.constantCoeff q ≠ 0) :
    IsUnit (MvPolynomial.aeval b q) := by
  by_contra hu
  have hm : MvPolynomial.aeval b q ∈ maximalIdeal B := (mem_maximalIdeal _).2 hu
  have hd := aeval_sub_algebraMap_constantCoeff_mem (maximalIdeal B) b hb q
  have hc : algebraMap K B (MvPolynomial.constantCoeff q) ∈ maximalIdeal B := by
    have := (maximalIdeal B).sub_mem hm hd
    simpa using this
  have hcu : IsUnit (algebraMap K B (MvPolynomial.constantCoeff q)) :=
    (IsUnit.mk0 _ hq).map (algebraMap K B)
  exact (mem_maximalIdeal _).1 hc hcu

theorem aeval_mem_maximalIdeal_of_constantCoeff_eq_zero {p : MvPolynomial W K} (hp : MvPolynomial.constantCoeff p = 0) :
    MvPolynomial.aeval b p ∈ maximalIdeal B := by
  have hd := aeval_sub_algebraMap_constantCoeff_mem (maximalIdeal B) b hb p
  rw [hp, map_zero, sub_zero] at hd
  exact hd

variable (hind : AlgebraicIndependent K x)

noncomputable def liftLocalPolyAtOrigin : localPolyAtOrigin K x →+* B :=
  @IsLocalization.lift _ _ (originIdeal (W := W) K).primeCompl (localPolyAtOrigin K x) _ (localPolyAtOriginAlgebra K x) B _ (isLocalization_localPolyAtOrigin hind)
    (MvPolynomial.aeval b).toRingHom (fun q => isUnit_aeval_of_constantCoeff_ne_zero b hb (fun h => q.2 ((RingHom.mem_ker).2 h)))

theorem liftLocalPolyAtOrigin_toLocalPolyAtOrigin (p : MvPolynomial W K) : liftLocalPolyAtOrigin b hb hind (toLocalPolyAtOrigin K x p) = MvPolynomial.aeval b p := by
  letI := localPolyAtOriginAlgebra K x
  haveI := isLocalization_localPolyAtOrigin hind
  exact IsLocalization.lift_eq (M := (originIdeal (W := W) K).primeCompl) (S := localPolyAtOrigin K x) _ p

theorem liftLocalPolyAtOrigin_coeffField (c : E) (hc : c ∈ K) :
    liftLocalPolyAtOrigin b hb hind ⟨c, mem_localPolyAtOrigin_of_mem hc⟩ = algebraMap K B ⟨c, hc⟩ := by
  have e : (⟨c, mem_localPolyAtOrigin_of_mem hc⟩ : localPolyAtOrigin K x) = toLocalPolyAtOrigin K x (MvPolynomial.C ⟨c, hc⟩) :=
    Subtype.ext (by simp [toLocalPolyAtOrigin_apply])
  rw [e, liftLocalPolyAtOrigin_toLocalPolyAtOrigin, MvPolynomial.aeval_C]

theorem liftLocalPolyAtOrigin_var (v : W) : liftLocalPolyAtOrigin b hb hind (localPolyAtOriginVar v) = b v := by
  have e : (localPolyAtOriginVar v : localPolyAtOrigin K x) = toLocalPolyAtOrigin K x (MvPolynomial.X v) := Subtype.ext (by simp [toLocalPolyAtOrigin_apply, localPolyAtOriginVar])
  rw [e, liftLocalPolyAtOrigin_toLocalPolyAtOrigin, MvPolynomial.aeval_X]

theorem liftLocalPolyAtOrigin_mul_aeval_denom {s : localPolyAtOrigin K x} {p q : MvPolynomial W K} (hq0 : MvPolynomial.constantCoeff q ≠ 0)
    (hq1 : MvPolynomial.aeval x q ≠ 0) (hs : (s : E) = MvPolynomial.aeval x p / MvPolynomial.aeval x q) :
    liftLocalPolyAtOrigin b hb hind s * MvPolynomial.aeval b q = MvPolynomial.aeval b p := by
  have e : s * toLocalPolyAtOrigin K x q = toLocalPolyAtOrigin K x p := Subtype.ext (by
    rw [Subalgebra.coe_mul, toLocalPolyAtOrigin_apply, toLocalPolyAtOrigin_apply, hs]
    field_simp)
  have := congrArg (liftLocalPolyAtOrigin b hb hind) e
  rwa [map_mul, liftLocalPolyAtOrigin_toLocalPolyAtOrigin, liftLocalPolyAtOrigin_toLocalPolyAtOrigin] at this

theorem isLocalForValuation_liftLocalPolyAtOrigin (V : ValuationSubring E) (hK1 : ∀ c ∈ K, c ≠ 0 → V.valuation c = 1)
    (hx : ∀ v, V.valuation (x v) < 1) : IsLocalForValuation V (liftLocalPolyAtOrigin b hb hind) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨p, q, hq0, hq1, he⟩ := s.2
    have key := liftLocalPolyAtOrigin_mul_aeval_denom b hb hind hq0 hq1 he
    have hvp : V.valuation (MvPolynomial.aeval x p) < 1 := by
      have : MvPolynomial.aeval x p = (s : E) * MvPolynomial.aeval x q := by rw [he]; field_simp
      rw [this, map_mul, valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1 hx hq0, mul_one]; exact hs
    have hp0 := (valuation_aeval_lt_one_iff V (valuation_algebraMap_eq_one_of_ne_zero V hK1) x hx p).1 hvp
    have hpm := aeval_mem_maximalIdeal_of_constantCoeff_eq_zero b hb hp0
    by_contra hns
    have hu : IsUnit (liftLocalPolyAtOrigin b hb hind s) := by
      by_contra h'; exact hns ((mem_maximalIdeal _).2 h')
    rw [← key] at hpm
    exact (mem_maximalIdeal _).1 hpm (hu.mul (isUnit_aeval_of_constantCoeff_ne_zero b hb hq0))
  · obtain ⟨p, q, hq0, hq1, he⟩ := s.2
    have key := liftLocalPolyAtOrigin_mul_aeval_denom b hb hind hq0 hq1 he
    have hvp : V.valuation (MvPolynomial.aeval x p) = 1 := by
      have : MvPolynomial.aeval x p = (s : E) * MvPolynomial.aeval x q := by rw [he]; field_simp
      rw [this, map_mul, valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1 hx hq0, mul_one]; exact hs
    have hp0 := (valuation_aeval_eq_one_iff V (valuation_algebraMap_eq_one_of_ne_zero V hK1) x hx p).1 hvp
    have hpu := isUnit_aeval_of_constantCoeff_ne_zero b hb hp0
    rw [← key] at hpu
    exact isUnit_of_mul_isUnit_left hpu

end Lift

section NF

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] (V : ValuationSubring E)
  (hac : IsAlgClosed E) (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
variable {K : IntermediateField k E} {W : Type} {x : W → E}
  (hK1 : ∀ c ∈ K, c ≠ 0 → V.valuation c = 1) (hx : ∀ v, V.valuation (x v) < 1)
  (hind : AlgebraicIndependent K x)

noncomputable abbrev hensLocalPolyAtOrigin : Subalgebra k E :=
  henselizationAlongValuation hac htriv (localPolyAtOrigin K x) (localPolyAtOrigin_le_valuationSubring V hK1 hx) (isIntegrallyClosed_localPolyAtOrigin hind)

variable {V hac htriv hK1 hx hind}

theorem localPolyAtOrigin_le_hensLocalPolyAtOrigin : localPolyAtOrigin K x ≤ hensLocalPolyAtOrigin V hac htriv hK1 hx hind := le_henselizationAlongValuation

theorem mem_hensLocalPolyAtOrigin_of_mem_coeffField {c : E} (hc : c ∈ K) : c ∈ hensLocalPolyAtOrigin V hac htriv hK1 hx hind := localPolyAtOrigin_le_hensLocalPolyAtOrigin (mem_localPolyAtOrigin_of_mem hc)

theorem var_mem_hensLocalPolyAtOrigin (v : W) : x v ∈ hensLocalPolyAtOrigin V hac htriv hK1 hx hind := localPolyAtOrigin_le_hensLocalPolyAtOrigin (var_mem_localPolyAtOrigin v)

def hensLocalPolyAtOriginVar (v : W) : hensLocalPolyAtOrigin V hac htriv hK1 hx hind := ⟨x v, var_mem_hensLocalPolyAtOrigin v⟩

instance instHenselianLocalRingHensLocalPolyAtOrigin : HenselianLocalRing (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := henselianLocalRing_henselizationAlongValuation

instance instIsLocalRingHensLocalPolyAtOrigin : IsLocalRing (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := isLocalRing_henselizationAlongValuation

theorem hensLocalPolyAtOrigin_le_valuationSubring : ∀ z ∈ hensLocalPolyAtOrigin V hac htriv hK1 hx hind, z ∈ V := fun _ hz => mem_valuationSubring_of_mem_henselizationAlongValuation hz

theorem inv_mem_hensLocalPolyAtOrigin_of_valuation_eq_one : ∀ z ∈ hensLocalPolyAtOrigin V hac htriv hK1 hx hind, V.valuation z = 1 → z⁻¹ ∈ hensLocalPolyAtOrigin V hac htriv hK1 hx hind :=
  fun _ hz h1 => inv_mem_henselizationAlongValuation hz h1

theorem mem_maximalIdeal_hensLocalPolyAtOrigin_iff (z : hensLocalPolyAtOrigin V hac htriv hK1 hx hind) :
    z ∈ maximalIdeal (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) ↔ V.valuation (z : E) < 1 := mem_maximalIdeal_henselizationAlongValuation z

variable [Finite W]

theorem maximalIdeal_hensLocalPolyAtOrigin_eq_span_vars : maximalIdeal (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) =
    Ideal.span (Set.range (hensLocalPolyAtOriginVar (V := V) (hac := hac) (htriv := htriv) (hK1 := hK1) (hx := hx) (hind := hind))) := by
  haveI : IsLocalRing (localPolyAtOrigin K x) := isLocalRing_localPolyAtOrigin hind
  letI : Algebra (localPolyAtOrigin K x) (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) :=
    (Subalgebra.inclusion (localPolyAtOrigin_le_hensLocalPolyAtOrigin (V := V) (hac := hac) (htriv := htriv) (hK1 := hK1) (hx := hx)
      (hind := hind))).toRingHom.toAlgebra
  have hie := localIndEtale_henselizationAlongValuation (hac := hac) (htriv := htriv) (S := localPolyAtOrigin K x) (hS := localPolyAtOrigin_le_valuationSubring V hK1 hx)
    (hSn := isIntegrallyClosed_localPolyAtOrigin hind) (inv_mem_localPolyAtOrigin_of_valuation_eq_one V hK1 hx)
  have hm := GoodLocus.map_maximalIdeal_eq_of_localIndEtale hie
  rw [← hm, maximalIdeal_localPolyAtOrigin hind, Ideal.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩

theorem isHenselizationAtOrigin_hensLocalPolyAtOrigin :
    IsHenselizationAtOrigin K (hensLocalPolyAtOrigin V hac htriv hK1 hx hind)
      (hensLocalPolyAtOriginVar (V := V) (hac := hac) (htriv := htriv) (hK1 := hK1) (hx := hx) (hind := hind)) := by
  refine ⟨fun c hc => mem_hensLocalPolyAtOrigin_of_mem_coeffField hc, instHenselianLocalRingHensLocalPolyAtOrigin, fun v => (mem_maximalIdeal_hensLocalPolyAtOrigin_iff _).2 (hx v), maximalIdeal_hensLocalPolyAtOrigin_eq_span_vars.symm,
    ?_⟩
  intro B _ _ _ b hb
  have hφ := isLocalForValuation_liftLocalPolyAtOrigin b hb hind V hK1 hx
  obtain ⟨ψ, hψS, hψloc, huniq⟩ := henselizationAlongValuation_universal (hac := hac) (htriv := htriv) (hS := localPolyAtOrigin_le_valuationSubring V hK1 hx)
    (hSn := isIntegrallyClosed_localPolyAtOrigin hind) hφ
  refine ⟨ψ, ⟨fun c hc => ?_, fun v => ?_⟩, fun ψ' hψ' => ?_⟩
  · have := hψS ⟨c, mem_localPolyAtOrigin_of_mem c.2⟩
    rw [liftLocalPolyAtOrigin_coeffField] at this
    exact this
  · have := hψS (localPolyAtOriginVar v)
    rw [liftLocalPolyAtOrigin_var] at this
    exact this
  · apply huniq ψ'
    · intro s
      have hext := localPolyAtOrigin_ringHom_ext hind (ψ'.comp (Subalgebra.inclusion (localPolyAtOrigin_le_hensLocalPolyAtOrigin (V := V) (hac := hac)
        (htriv := htriv) (hK1 := hK1) (hx := hx) (hind := hind))).toRingHom) (liftLocalPolyAtOrigin b hb hind)
        (fun c hc => by
          simp only [RingHom.comp_apply]
          rw [liftLocalPolyAtOrigin_coeffField]
          exact hψ'.1 ⟨c, hc⟩ _)
        (fun v => by
          simp only [RingHom.comp_apply]
          rw [liftLocalPolyAtOrigin_var]
          exact hψ'.2 v)
      exact congrArg (fun f => f s) hext
    · intro z hz
      have hzm : z ∈ maximalIdeal (hensLocalPolyAtOrigin V hac htriv hK1 hx hind) := (mem_maximalIdeal_hensLocalPolyAtOrigin_iff z).2 hz
      rw [maximalIdeal_hensLocalPolyAtOrigin_eq_span_vars] at hzm
      have h1 := Ideal.mem_map_of_mem ψ' hzm
      rw [Ideal.map_span] at h1
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rw [hψ'.2 v]
      exact hb v

end NF

end Foliation.AllRanks.Local.Slicing
