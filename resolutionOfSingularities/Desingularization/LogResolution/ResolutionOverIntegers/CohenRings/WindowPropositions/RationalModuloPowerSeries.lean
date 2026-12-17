import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.AdaptedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.RationalMixedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.RationalModulo
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (A : Subalgebra k K)

noncomputable def powerSeriesMap : MvPowerSeries σ A →+* MvPowerSeries σ K := MvPowerSeries.map (A.val : A →+* K)

noncomputable def coeToPowerSeries : MvPolynomial σ A →+* MvPowerSeries σ A := MvPolynomial.coeToMvPowerSeries.ringHom

theorem powerSeriesMap_C (a : A) : powerSeriesMap A (C a : MvPowerSeries σ A) = C (a : K) := MvPowerSeries.map_C _ _

theorem coeToPowerSeries_C (a : A) : coeToPowerSeries A (MvPolynomial.C a : MvPolynomial σ A) = C a := MvPolynomial.coe_C a

theorem powerSeriesMap_coeToPowerSeries_X (v : σ) : powerSeriesMap A (coeToPowerSeries A (MvPolynomial.X v)) = X v := by
  rw [show coeToPowerSeries A (MvPolynomial.X v) = X v from MvPolynomial.coe_X v]; exact MvPowerSeries.map_X _ _

theorem constantCoeff_coeToPowerSeries (h : MvPolynomial σ A) : constantCoeff (coeToPowerSeries A h) = MvPolynomial.constantCoeff h := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.constantCoeff_eq]; exact MvPolynomial.coeff_coe _ _

theorem exists_powerSeriesMap_eq_of_hasCoeffsIn {F : MvPowerSeries σ K} (h : HasCoeffsIn (A : Set K) F) : ∃ G, powerSeriesMap A G = F :=
  ⟨fun d => ⟨coeff d F, h d⟩, by ext d; rfl⟩

theorem exists_eq_C_mul_powerSeriesMap_of_coeff_mem {F : MvPowerSeries σ K} {t : K} (h : ∀ d, coeff d F ∈ spanIn A {t}) : ∃ G, F = C t * powerSeriesMap A G := by
  choose c hc using fun d => Submodule.mem_span_singleton.1 (h d)
  refine ⟨fun d => c d, ?_⟩
  ext d
  rw [coeff_C_mul, ← hc d, Subalgebra.smul_def, smul_eq_mul, mul_comm]; rfl

def rationalModSubring (t : A) : Subring (MvPowerSeries σ K) where
  carrier := {F | ∃ (h P : MvPolynomial σ A) (G : MvPowerSeries σ A), MvPolynomial.constantCoeff h = 1 ∧
    powerSeriesMap A (coeToPowerSeries A h) * F = powerSeriesMap A (coeToPowerSeries A P + C t * G)}
  one_mem' := ⟨1, 1, 0, by simp, by simp⟩
  zero_mem' := ⟨1, 0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro F ⟨h, P, G, h1, h2⟩
    exact ⟨h, -P, -G, h1, by rw [mul_neg, h2, ← map_neg, map_neg (coeToPowerSeries A)]; congr 1; ring⟩
  add_mem' := by
    rintro F F' ⟨h, P, G, h1, h2⟩ ⟨h', P', G', h1', h2'⟩
    refine ⟨h * h', h' * P + h * P', coeToPowerSeries A h' * G + coeToPowerSeries A h * G', by rw [map_mul, h1, h1', one_mul], ?_⟩
    simp only [map_mul, map_add] at h2 h2' ⊢
    linear_combination powerSeriesMap A (coeToPowerSeries A h') * h2 + powerSeriesMap A (coeToPowerSeries A h) * h2'
  mul_mem' := by
    rintro F F' ⟨h, P, G, h1, h2⟩ ⟨h', P', G', h1', h2'⟩
    refine ⟨h * h', P * P', G * coeToPowerSeries A P' + coeToPowerSeries A P * G' + C t * G * G', by rw [map_mul, h1, h1', one_mul], ?_⟩
    simp only [map_mul, map_add] at h2 h2' ⊢
    linear_combination (powerSeriesMap A (coeToPowerSeries A h') * F') * h2 + (powerSeriesMap A (coeToPowerSeries A P) + powerSeriesMap A (C t) * powerSeriesMap A G) * h2'

theorem powerSeriesMap_coeToPowerSeries_mem (t : A) (P : MvPolynomial σ A) : powerSeriesMap A (coeToPowerSeries A P) ∈ rationalModSubring A t := ⟨1, P, 0, by simp, by simp⟩

theorem C_mul_powerSeriesMap_mem (t : A) (G : MvPowerSeries σ A) : C (t : K) * powerSeriesMap A G ∈ rationalModSubring A t :=
  ⟨1, 0, G, by simp, by simp [powerSeriesMap_C]⟩

theorem pow_char_mem_rationalModSubring_pow (q : ℕ) [Fact q.Prime] [CharP K q] {t : A} {F : MvPowerSeries σ K} (hF : F ∈ rationalModSubring A t) :
    F ^ q ∈ rationalModSubring A (t ^ q) := by
  obtain ⟨h, P, G, h1, h2⟩ := hF
  haveI : CharP (MvPowerSeries σ K) q := charP_of_injective_ringHom (f := C) C_injective q
  refine ⟨h ^ q, P ^ q, G ^ q, by rw [map_pow, h1, one_pow], ?_⟩
  simp only [map_mul, map_add, map_pow] at h2 ⊢
  rw [← mul_pow, h2, add_pow_char, mul_pow]

theorem mem_rationalModSubring_of_mem_mul {t s : A} {F : MvPowerSeries σ K} (hF : F ∈ rationalModSubring A (t * s)) : F ∈ rationalModSubring A t := by
  obtain ⟨h, P, G, h1, h2⟩ := hF
  exact ⟨h, P, C s * G, h1, by rw [h2, map_mul (C : A →+* MvPowerSeries σ A), mul_assoc]⟩

theorem powerSeriesMap_mem_of_mul_mem {t w w' c : A} (hw : w * w' - 1 = t * c) {W : MvPowerSeries σ K} (F : MvPowerSeries σ A)
    (hW : W ∈ rationalModSubring A t) (h0 : constantCoeff W = (w : K)) (hFW : powerSeriesMap A F * W ∈ rationalModSubring A t) : powerSeriesMap A F ∈ rationalModSubring A t := by
  obtain ⟨h, P, G, h1, h2⟩ := hW
  obtain ⟨h', P', G', h1', h2'⟩ := hFW
  have e0 : w = MvPolynomial.constantCoeff P + t * constantCoeff G := by
    have := congrArg constantCoeff h2
    rw [map_mul, h0, powerSeriesMap, constantCoeff_map, constantCoeff_map, constantCoeff_coeToPowerSeries, h1, map_one, one_mul, map_add, constantCoeff_coeToPowerSeries, map_mul,
      constantCoeff_C] at this
    exact Subtype.ext this
  let e : A := c - w' * constantCoeff G
  refine ⟨h' * (MvPolynomial.C w' * P - MvPolynomial.C (t * e)), MvPolynomial.C w' * h * P',
    C w' * coeToPowerSeries A h * G' - coeToPowerSeries A h' * (C w' * G + C e) * F, ?_, ?_⟩
  · rw [map_mul, h1', one_mul, map_sub, map_mul, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_C]
    simp only [e]
    linear_combination hw - w' * e0
  · simp only [map_mul, map_add, map_sub, coeToPowerSeries_C] at h2 h2' ⊢
    linear_combination (powerSeriesMap A (C w') * powerSeriesMap A (coeToPowerSeries A h)) * h2' - (powerSeriesMap A (coeToPowerSeries A h') * powerSeriesMap A (C w') * powerSeriesMap A F) * h2

theorem isRationalModulo_of_mem {t : A} {F : MvPowerSeries σ K} (hF : F ∈ rationalModSubring A t) : IsRationalModulo (A : Set K) (t : K) F := by
  obtain ⟨h, P, G, h1, h2⟩ := hF
  have mc : ∀ Q : MvPolynomial σ A, ((MvPolynomial.map (A.val : A →+* K) Q : MvPolynomial σ K) :
      MvPowerSeries σ K) = powerSeriesMap A (coeToPowerSeries A Q) := fun Q => by
    ext d
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, powerSeriesMap, coeff_map]
    exact congrArg _ (MvPolynomial.coeff_coe _ _).symm
  refine ⟨MvPolynomial.map (A.val : A →+* K) h, MvPolynomial.map (A.val : A →+* K) P, powerSeriesMap A G, fun d => ?_, fun d => ?_,
    ?_, fun d => (coeff d G).2, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact (h.coeff d).2
  · rw [MvPolynomial.coeff_map]; exact (P.coeff d).2
  · rw [MvPolynomial.coeff_map, ← MvPolynomial.constantCoeff_eq, h1, map_one]
  · rw [mc, mc, h2, map_add, map_mul, powerSeriesMap_C, add_sub_cancel_left]
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.RationalModulo

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.RationalModulo Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.RationalModuloUnits

theorem adaptedToChartOfInvariantModT (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : AdaptedToChartOfInvariantModT κ := by
  intro K _ _ A r Cc T p hA hE hS hT _ hp ⟨U, hUA, hUk, hU, hgen⟩
  have hEq := (mixedPresentationHasCoeffsInChart κ K A Cc T p hA hE hS hT hp).1
  have hall : ∀ u, Cc.allCoords u ∈ A := allCoords_mem hE
  obtain ⟨hpT, -, e, hX, hθ, hω⟩ := hp
  have hτT : p.τ T = C T := hpT ▸ p.apply_radius
  let t : A := ⟨T, hT⟩
  have hco : ∀ (s : A) u, p.τ (Cc.allCoords u) ∈ rationalModSubring A s := by
    rintro s (i | a | b)
    · have := powerSeriesMap_coeToPowerSeries_mem (σ := Fin p.N) A s (MvPolynomial.C ⟨_, hall (.inl i)⟩)
      rw [coeToPowerSeries_C, powerSeriesMap_C] at this
      exact (hX i).symm ▸ this
    · have := powerSeriesMap_coeToPowerSeries_mem A s (MvPolynomial.C ⟨_, hall (.inr (.inl a))⟩ + MvPolynomial.C t * MvPolynomial.X (e (.inl a)))
      rw [map_add, map_add, map_mul, map_mul, coeToPowerSeries_C, coeToPowerSeries_C, powerSeriesMap_C, powerSeriesMap_C, powerSeriesMap_coeToPowerSeries_X] at this
      exact (hθ a).symm ▸ this
    · have := powerSeriesMap_coeToPowerSeries_mem A s (MvPolynomial.C ⟨_, hall (.inr (.inr b))⟩ + MvPolynomial.X (e (.inr b)))
      rw [map_add, map_add, coeToPowerSeries_C, powerSeriesMap_C, powerSeriesMap_coeToPowerSeries_X] at this
      exact (hω b).symm ▸ this
  let τ : K →+* MvPowerSeries (Fin p.N) K := p.τ
  have hcl : ∀ x ∈ Subring.closure (U ∪ Set.range Cc.ω), x ∈ A ∧ p.τ x ∈ rationalModSubring A t := fun x hx => by
    refine (Subring.closure_le (t := A.toSubring ⊓ (rationalModSubring A t).comap τ)).2 ?_ hx
    rintro y (hy | ⟨b, rfl⟩)
    · obtain ⟨G, hG⟩ := exists_eq_C_mul_powerSeriesMap_of_coeff_mem A (hU y hy)
      have h1 := powerSeriesMap_coeToPowerSeries_mem (σ := Fin p.N) A t (MvPolynomial.C ⟨y, hUA hy⟩)
      rw [coeToPowerSeries_C, powerSeriesMap_C] at h1
      refine ⟨hUA hy, ?_⟩
      show p.τ y ∈ rationalModSubring A t
      rw [eq_add_of_sub_eq hG]
      exact add_mem (C_mul_powerSeriesMap_mem A t G) h1
    · exact ⟨hall (.inr (.inr b)), hco t (.inr (.inr b))⟩
  have h1 : ∀ f ∈ A, p.τ f ∈ rationalModSubring A t := fun f hf => by
    obtain ⟨v, hv, w, hw, ⟨w', hw', hww⟩, hfw⟩ := hgen f hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hww
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.1 hfw
    rw [Subalgebra.smul_def, smul_eq_mul] at hc hg
    obtain ⟨F, hF⟩ := exists_powerSeriesMap_eq_of_hasCoeffsIn A (hEq f hf)
    obtain ⟨G, hG⟩ := exists_powerSeriesMap_eq_of_hasCoeffsIn A (hEq g g.2)
    rw [← hF]
    refine powerSeriesMap_mem_of_mul_mem A (w := ⟨w, (hcl w hw).1⟩) (w' := ⟨w', hw'⟩) (c := c)
      (Subtype.ext (by push_cast; rw [← hc]; exact mul_comm _ _)) F (hcl w hw).2 (p.id0 w) ?_
    rw [hF, ← map_mul, eq_add_of_sub_eq hg.symm, map_add, map_mul, hτT, ← hG, mul_comm]
    exact add_mem (C_mul_powerSeriesMap_mem A t G) (hcl v hv).2
  obtain ⟨q, hq, hqK, hqe⟩ : ∃ q, Fact (Nat.Prime q) ∧ CharP K q ∧ ringExpChar κ = q := by
    have hlt := Desingularization.LogResolution.FFiniteCharPos.pos (k := κ)
    have hx : ExpChar κ (ringExpChar κ) := inferInstance
    generalize ringExpChar κ = q at hx hlt
    rcases hx with _ | ⟨hp⟩
    · exact absurd hlt (lt_irrefl 1)
    · exact ⟨_, ⟨hp⟩, charP_of_injective_algebraMap (algebraMap κ K).injective _, rfl⟩
  have hm : ∀ m : ℕ, ∀ f ∈ A, p.τ f ∈ rationalModSubring A (t ^ q ^ m) := fun m => by
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      intro f hf
      obtain ⟨h, hpb⟩ := hE
      obtain ⟨c, hc, -⟩ := hpb ⟨f, hf⟩
      have hf' : f = ∑ α, (c α : K) ^ ringExpChar κ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial Cc.finCoords α := by
        have := congrArg Subtype.val hc
        simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial] at this ⊢
        push_cast at this
        exact this
      rw [hf', map_sum]
      refine sum_mem fun α _ => ?_
      rw [map_mul, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, map_prod]
      refine mul_mem ?_ (prod_mem fun i _ => by rw [map_pow]; exact pow_mem (hco _ _) _)
      rw [hqe, pow_succ, pow_mul]
      exact pow_char_mem_rationalModSubring_pow A q (ih _ (c α).2)
  refine ⟨hpT ▸ hT, hEq, fun f hf n => ?_, fun c => ?_⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_pow_self hq.out.one_lt (n := n)).le
    have := hm n f hf
    rw [hd, pow_add] at this
    rw [hpT]
    exact isRationalModulo_of_mem A (mem_rationalModSubring_of_mem_mul A this)
  · obtain ⟨G, hG⟩ := exists_eq_C_mul_powerSeriesMap_of_coeff_mem A (hU _ (hUk c))
    exact ⟨powerSeriesMap A G, fun d => (coeff d G).2, hpT ▸ hG⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
