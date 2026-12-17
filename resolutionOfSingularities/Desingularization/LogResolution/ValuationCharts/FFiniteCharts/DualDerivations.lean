import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ThickLocalUniformization.UnitBallSubring
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LocalUniformization.PerfectBaseField
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {p : ℕ} [Fact p.Prime] [CharP Ω p] {K : IntermediateField k Ω} (C : ValuationChart w K)

theorem derivation_pow_char_eq_zero {A M : Type*} [CommRing A] [Algebra A K] [AddCommGroup M] [Module K M] [Module A M]
    (D : Derivation A K M) (a : K) : D (a ^ p) = 0 := by
  rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]

theorem sum_pMonomial_mul_pow_mem (S : Subring K) (ht : ∀ i, coordInField C i ∈ S) (a : (C.CoordinateIndex → Fin p) → K) (ha : ∀ I, a I ^ p ∈ S) :
    ∑ I, pMonomial p (coordInField C) I * a I ^ p ∈ S :=
  sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem (ht i) _) (ha I)

theorem derivation_apply_eq_sum_coordInField_mul_dual (d : C.CoordinateIndex → Derivation ℤ K K) (hd : DualDerivations.IsDualDerivations (coordInField C) d) (hp : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (coordInField C))
    (D : Derivation k K Ω) (f : K) : D f = ∑ i, D (coordInField C i) * (d i f : Ω) := by
  classical
  let S : Subring K :=
    { carrier := {f | D f = ∑ i, D (coordInField C i) * (d i f : Ω)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [D.leibniz, ha, hb]
        simp only [Derivation.leibniz, smul_eq_mul, Algebra.smul_def, IntermediateField.algebraMap_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_add, ha, hb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add]; push_cast; ring
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [map_neg, ha, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_neg]; push_cast; ring }
  obtain ⟨a, ha, -⟩ := hp f
  have : f ∈ S := ha ▸ sum_pMonomial_mul_pow_mem C S (fun j => by
    show D _ = _
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hd, if_neg hi]; simp) (by simp), hd]; simp) a
    (fun I => by show D _ = _; simp [derivation_pow_char_eq_zero])
  exact this

theorem dualDerivation_apply_mem_chartRing {p : ℕ} [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (d : C.CoordinateIndex → Derivation ℤ K K)
    (hd : DualDerivations.IsDualDerivations (coordInField C) d) (i : C.CoordinateIndex) (f : K) (hf : (f : Ω) ∈ C.R) : (d i f : Ω) ∈ C.R := by
  classical
  let S : Subring K :=
    { carrier := {f | (f : Ω) ∈ C.R ∧ (d i f : Ω) ∈ C.R}
      mul_mem' := fun {a b} ha hb => ⟨by push_cast; exact mul_mem ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast
        exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
      one_mem' := ⟨C.R.one_mem, by simp⟩
      add_mem' := fun {a b} ha hb => ⟨by push_cast; exact add_mem ha.1 hb.1, by
        rw [map_add]; push_cast; exact add_mem ha.2 hb.2⟩
      zero_mem' := ⟨C.R.zero_mem, by simp⟩
      neg_mem' := fun {a} ha => ⟨by push_cast; exact neg_mem ha.1, by rw [map_neg]; push_cast; exact neg_mem ha.2⟩ }
  obtain ⟨a, haR, ha⟩ := pSpansWithin_chartRing_coords (p := p) C hk f hf
  have e : f = ∑ I, pMonomial p (coordInField C) I * (⟨a I, C.mem_of_mem_centerRing (haR I)⟩ : K) ^ p := Subtype.ext (by rw [ha]; simp [pMonomial, coordInField])
  have : f ∈ S := e ▸ sum_pMonomial_mul_pow_mem C S (fun j => ⟨C.coords_mem j, by rw [hd]; split_ifs <;> simp⟩) _
    (fun I => ⟨by push_cast; exact pow_mem (haR I) _, by rw [derivation_pow_char_eq_zero]; simp⟩)
  exact this.2

theorem logNormalizer_mem_chartRing (i : C.CoordinateIndex) : C.logNormalizer i ∈ C.R := by
  rcases i with i | i
  · exact (C.x_mem i).1
  · exact C.R.one_mem

theorem logNormalizer_ne_zero (i : C.CoordinateIndex) : C.logNormalizer i ≠ 0 := by
  rcases i with i | i
  · exact C.monomialCoords_ne_zero i
  · exact one_ne_zero
end

theorem existsUniqueDualDerivations_of_charP {k Ω : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ)
    [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsUniqueDualDerivations k Ω w := by
  classical
  intro K C
  have hp := isPBasis_coordInField (p := p) C
  obtain ⟨d₀, hd₀⟩ := DualDerivations.existsDualDerivations (p := p) K (coordInField C) hp
  have : CharP k p := RingHom.charP (algebraMap k Ω) (algebraMap k Ω).injective p
  have h0 : ∀ i (c : k), d₀ i (algebraMap k K c) = 0 := fun i c => by
    obtain ⟨c', rfl⟩ := surjective_frobenius k p c
    rw [frobenius_def, map_pow, derivation_pow_char_eq_zero]
  have hform : ∀ d, C.IsDualDerivations d → ∀ i f, d i f = C.logNormalizer i * (d₀ i f : Ω) := fun d hd i f => by
    rw [derivation_apply_eq_sum_coordInField_mul_dual C d₀ hd₀ hp (d i) f, Finset.sum_eq_single i (fun j _ hj => by
      rw [hd i j _ rfl, if_neg (Ne.symm hj), zero_mul]) (by simp), hd i i _ rfl, if_pos rfl]
  refine ⟨⟨fun i => Derivation.mk'
    { toFun := fun f => C.logNormalizer i * (d₀ i f : Ω)
      map_add' := fun a b => by rw [map_add]; push_cast; ring
      map_smul' := fun c a => by
        rw [Algebra.smul_def, Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]
        have e : ((algebraMap k K c : K) : Ω) = algebraMap k Ω c := rfl
        rw [show ((algebraMap k K c * d₀ i a : K) : Ω) = (algebraMap k K c : K) * (d₀ i a : Ω) from rfl, e]; ring } fun a b => ?_, fun i j f hf => ?_⟩, fun d hd => ⟨fun i f hf => ?_, fun i f hf => ?_,
      fun i f => ?_, fun d' hd' => ?_, fun D τ hτ f => ?_⟩⟩
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    push_cast; ring
  · have : f = coordInField C j := Subtype.ext hf
    show C.logNormalizer i * (d₀ i f : Ω) = _
    rw [this, hd₀]
    split_ifs with h
    · subst h; simp
    · simp
  · rw [hform d hd]; exact mul_mem (logNormalizer_mem_chartRing C i) (dualDerivation_apply_mem_chartRing (p := p) C hk d₀ hd₀ i f hf)
  · rw [hform d hd, mul_div_cancel_left₀ _ (logNormalizer_ne_zero C i)]; exact dualDerivation_apply_mem_chartRing (p := p) C hk d₀ hd₀ i f hf
  · rw [hform d hd]; exact mul_mem (C.mem_of_mem_centerRing (logNormalizer_mem_chartRing C i)) (d₀ i f).2
  · funext i; ext f; rw [hform d hd, hform d' hd']
  · rw [derivation_apply_eq_sum_coordInField_mul_dual C d₀ hd₀ hp D f]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : τ i = coordInField C i := Subtype.ext (hτ i)
    rw [this, hform d hd]
    field_simp [logNormalizer_ne_zero C i]

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
