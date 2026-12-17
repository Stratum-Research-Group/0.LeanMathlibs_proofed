import Desingularization.LogResolution.StableChartRefinement.EvaluationOverSubalgebra
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra k Ω}

theorem norm_eq_one_of_isGaussTuple {L : IntermediateField k Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) : ∀ i, ‖a i‖ = 1 := fun i => by
  have := hG.1 i
  exact congrArg NNReal.toReal this

theorem exists_eq_div_aevalOverSubalgebra {f : Ω} (hf : f ∈ centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) :
    ∃ pg ph : MvPolynomial (Fin N) B, ‖aevalOverSubalgebra B a ph‖ = 1 ∧ f = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨pg, rfl⟩ := exists_aevalOverSubalgebra_eq_of_mem_sup_adjoin hg
  obtain ⟨ph, rfl⟩ := exists_aevalOverSubalgebra_eq_of_mem_sup_adjoin hh
  exact ⟨pg, ph, congrArg NNReal.toReal hh1, rfl⟩

theorem evalAlongAlgHom_div_eq_of_aevalOverSubalgebra_div_eq {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) {pg ph pg' ph' : MvPolynomial (Fin N) B}
    (hh : ‖aevalOverSubalgebra B a ph‖ = 1) (hh' : ‖aevalOverSubalgebra B a ph'‖ = 1)
    (he : aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph = aevalOverSubalgebra B a pg' / aevalOverSubalgebra B a ph') :
    evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph = evalAlongAlgHom φ a pg' / evalAlongAlgHom φ a ph' := by
  have ha1 := norm_eq_one_of_isGaussTuple hG
  have h0 : aevalOverSubalgebra B a ph ≠ 0 := fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh
  have h0' : aevalOverSubalgebra B a ph' ≠ 0 := fun h => by rw [h, norm_zero] at hh'; exact zero_ne_one hh'
  have q0 : evalAlongAlgHom φ a ph ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one ha1 φ hφ hh; rw [h, norm_zero] at this; exact zero_ne_one this
  have q0' : evalAlongAlgHom φ a ph' ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one ha1 φ hφ hh'; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [div_eq_div_iff h0 h0'] at he
  rw [div_eq_div_iff q0 q0']
  have : pg * ph' = pg' * ph := aevalOverSubalgebra_injective hBL hG (by rw [map_mul, map_mul, he])
  rw [← map_mul, ← map_mul, this]

theorem exists_extension_centerSubalgebra_sup_adjoin {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) :
    ∃ P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω,
      (∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
        (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph → P f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph) ∧ (∀ f, ‖P f - f‖ < 1) := by
  classical
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let V : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) → Ω := fun f =>
    evalAlongAlgHom φ a (Classical.choose (exists_eq_div_aevalOverSubalgebra f.2)) / evalAlongAlgHom φ a (Classical.choose (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2)))
  have hV : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph →
      V f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph := by
    intro f pg ph hh hf
    have hs := Classical.choose_spec (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2))
    exact evalAlongAlgHom_div_eq_of_aevalOverSubalgebra_div_eq hBL hG φ hφ hs.1 hh (hs.2.symm.trans hf)
  have n1 : ‖aevalOverSubalgebra B a 1‖ = 1 := by rw [map_one, norm_one]
  have nmul : ∀ {p q : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → ‖aevalOverSubalgebra B a q‖ = 1 →
      ‖aevalOverSubalgebra B a (p * q)‖ = 1 := fun hp hq => by rw [map_mul, norm_mul, hp, hq, one_mul]
  have ne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → aevalOverSubalgebra B a p ≠ 0 := fun hp h => by
    rw [h, norm_zero] at hp; exact zero_ne_one hp
  have qne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → evalAlongAlgHom φ a p ≠ 0 := fun hp h => by
    have := norm_evalAlongAlgHom_eq_one ha1 φ hφ hp; rw [h, norm_zero] at this; exact zero_ne_one this
  let P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω :=
    { toFun := V
      map_one' := by
        rw [hV 1 1 1 n1 (by rw [map_one, div_one]; rfl), map_one, div_one]
      map_mul' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_aevalOverSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f * g) (pf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_mul, hf, hg, map_mul, map_mul, div_mul_div_comm]), map_mul, map_mul,
          div_mul_div_comm]
      map_zero' := by
        rw [hV 0 0 1 n1 (by rw [map_zero, zero_div]; rfl), map_zero, zero_div]
      map_add' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_aevalOverSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f + g) (pf * qg + qf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_add, hf, hg, div_add_div _ _ (ne0 hqf) (ne0 hqg), map_add, map_mul, map_mul,
            map_mul]), div_add_div _ _ (qne0 hqf) (qne0 hqg), map_add, map_mul, map_mul, map_mul]
      commutes' := by
        intro c
        rw [hV _ (C (algebraMap k B c)) 1 n1 (by rw [map_one, div_one, aevalOverSubalgebra_C]; rfl), map_one, div_one,
          evalAlongAlgHom_C, AlgHom.commutes] }
  refine ⟨P, fun f pg ph hh hf => hV f pg ph hh hf, fun f => ?_⟩
  obtain ⟨pg, ph, hh, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
  show ‖V f - f‖ < 1
  rw [hV f pg ph hh hf, hf]
  have hq := norm_evalAlongAlgHom_eq_one ha1 φ hφ hh
  rw [div_sub_div _ _ (qne0 hh) (ne0 hh), norm_div, norm_mul, hq, hh, mul_one, div_one]
  have e : evalAlongAlgHom φ a pg * aevalOverSubalgebra B a ph - evalAlongAlgHom φ a ph * aevalOverSubalgebra B a pg =
      (evalAlongAlgHom φ a pg - aevalOverSubalgebra B a pg) * aevalOverSubalgebra B a ph + aevalOverSubalgebra B a pg * (aevalOverSubalgebra B a ph - evalAlongAlgHom φ a ph) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul, hh, mul_one]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 φ hφ pg
  · rw [norm_mul, norm_sub_rev]
    calc ‖aevalOverSubalgebra B a pg‖ * ‖evalAlongAlgHom φ a ph - aevalOverSubalgebra B a ph‖ ≤ 1 * ‖evalAlongAlgHom φ a ph - aevalOverSubalgebra B a ph‖ :=
          mul_le_mul_of_nonneg_right (norm_aevalOverSubalgebra_le_one ha1 hB1 pg) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 φ hφ ph

theorem norm_extension_sub_le (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (ha1 : ∀ i, ‖a i‖ = 1) (φ : B →ₐ[k] Ω) {θ : ℝ} (hθ : θ < 1)
    (hφ : ∀ f : B, ‖φ f - f‖ ≤ θ) (P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (hP : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph → P f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph) (f) : ‖P f - f‖ ≤ θ := by
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (hφ 0)
  have hd : ∀ p : MvPolynomial (Fin N) B, ‖evalAlongAlgHom φ a p - aevalOverSubalgebra B a p‖ ≤ θ := fun p => by
    rw [evalAlongAlgHom_eq_sum, aevalOverSubalgebra_eq_sum, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le _ _ h0 fun d _ => ?_
    rw [← sub_mul, norm_mul, norm_prod_pow_eq_one ha1, mul_one]
    exact hφ _
  obtain ⟨pg, ph, hh, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
  rw [hP f pg ph hh hf, hf]
  have hq := norm_evalAlongAlgHom_eq_one ha1 φ (fun f => (hφ f).trans_lt hθ) hh
  rw [div_sub_div _ _ (norm_ne_zero_iff.1 (by rw [hq]; exact one_ne_zero)) (norm_ne_zero_iff.1 (by rw [hh]; exact one_ne_zero)),
    norm_div, norm_mul, hq, hh, mul_one, div_one]
  have e : evalAlongAlgHom φ a pg * aevalOverSubalgebra B a ph - evalAlongAlgHom φ a ph * aevalOverSubalgebra B a pg =
      (evalAlongAlgHom φ a pg - aevalOverSubalgebra B a pg) * aevalOverSubalgebra B a ph + aevalOverSubalgebra B a pg * (aevalOverSubalgebra B a ph - evalAlongAlgHom φ a ph) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, hh, mul_one]; exact hd pg
  · rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_aevalOverSubalgebra_le_one ha1 hB1 pg)).trans (hd ph)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
