import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.FrobeniusGenerator
open Algebra MvPolynomial
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

theorem ringCondition_of_frobenius : FrobeniusRing.{u} := by
  intro p O V _ _ _ _ hp hp0 hO hV ϖ hϖ hk ω hω
  let P := Generators.self O V
  obtain ⟨x, rfl⟩ := P.toExtension.toKaehler_surjective ω
  rw [← map_smul] at hω
  obtain ⟨c, hc⟩ := (P.toExtension.exact_cotangentComplex_toKaehler _).1 hω
  obtain ⟨⟨(i : MvPolynomial V O), hi⟩, rfl⟩ := Extension.Cotangent.mk_surjective c
  rw [Extension.cotangentComplex_mk] at hc
  have hi0 : eval O V i = 0 := by
    have hmem : i ∈ P.ker := hi
    rw [P.ker_eq_ker_aeval_val] at hmem
    exact hmem
  have hd : ∀ v, (p : V) ∣ eval O V (pderiv v (i : MvPolynomial V O)) := by
    intro v
    have h0 := congrArg (fun z => P.cotangentSpaceBasis.repr z v) hc
    have h1 := P.cotangentSpaceBasis_repr_one_tmul i v
    refine ⟨P.cotangentSpaceBasis.repr x v, ?_⟩
    have h2 : P.cotangentSpaceBasis.repr ((p : V) • x) v
        = (p : V) * P.cotangentSpaceBasis.repr x v := by simp
    rw [← h2]
    exact h1.symm.trans h0
  have hK := ker_condition hp hO hV ϖ hϖ hk i (by rw [hi0]; exact dvd_zero _) hd
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hK
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have ha0 : eval O V a = 0 := Ideal.pow_le_self two_ne_zero ha
  have hq0 : eval O V q = 0 := by
    have h := congrArg (eval O V) hab
    rw [map_add, ha0, hi0, zero_add, map_mul, map_natCast] at h
    exact (mul_eq_zero.1 h).resolve_right hp0
  have hq : q ∈ P.ker := by rw [P.ker_eq_ker_aeval_val]; exact hq0
  have hmk : Extension.Cotangent.mk (P := P.toExtension) ⟨i, hi⟩
      = p • Extension.Cotangent.mk (P := P.toExtension) ⟨q, hq⟩ := by
    rw [← map_nsmul, Extension.Cotangent.mk_eq_mk_iff_sub_mem]
    have h3 : (i : MvPolynomial V O) - p • q = a := by
      rw [← hab, nsmul_eq_mul]; ring
    have h4 : a ∈ P.ker ^ 2 := by rw [P.ker_eq_ker_aeval_val]; exact ha
    exact h3 ▸ h4
  have hx : x = P.toExtension.cotangentComplex (Extension.Cotangent.mk ⟨q, hq⟩) := by
    have h5 : (p : V) • x
        = (p : V) • P.toExtension.cotangentComplex (Extension.Cotangent.mk ⟨q, hq⟩) := by
      rw [← hc, ← Extension.cotangentComplex_mk, hmk, map_nsmul, Nat.cast_smul_eq_nsmul]
    apply P.cotangentSpaceBasis.repr.injective
    ext v
    have h6 := congrArg (fun z => P.cotangentSpaceBasis.repr z v) h5
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h6
    exact mul_left_cancel₀ hp0 h6
  rw [hx]
  exact (P.toExtension.exact_cotangentComplex_toKaehler _).2 ⟨_, rfl⟩

theorem condition_of_frobenius {p : ℕ} {O V : Type u} [CommRing O] [CommRing V] [Algebra O V] [IsDomain V]
    (h1 : FormalSmoothness.projectiveLine V (p : V)) (h : ∀ ω : Ω[V⁄O], (p : V) • ω = 0 → ω = 0) :
    Submodule.torsion V Ω[V⁄O] = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨N, hN⟩ := FormalSmoothness.pow_smul_eq_zero_of_mem_torsion h1 hy
  rw [Submodule.mem_bot]
  induction N with
  | zero => simpa using hN
  | succ N ih => exact ih (h _ (by rw [← mul_smul, ← pow_succ']; exact hN))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction
