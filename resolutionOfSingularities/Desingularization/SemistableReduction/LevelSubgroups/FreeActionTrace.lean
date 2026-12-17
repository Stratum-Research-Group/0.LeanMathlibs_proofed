import Desingularization.SemistableReduction.LevelSubgroups.SumOverAutomorphisms
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

lemma norm_eq_one_of_norm_sub_one_lt_one {P : Type u} [NormedField P] [IsUltrametricDist P] {t : P} (h : ‖t - 1‖ < 1) :
    ‖t‖ = 1 := by
  have e : t = 1 + (t - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne'), norm_one]
  exact max_eq_left h.le

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def IsFree (δ : U.AA ≃+* U.AA) : Prop :=
  ∃ (s : ℕ) (a b : Fin s → U.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
    ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1

lemma one_mem_span_residueRingMap_sub_of_isFree {δ : U.AA ≃+* U.AA} (hiso : IsIsometry U δ) (hf : IsFree U δ) :
    (1 : residueRing U) ∈ Ideal.span (Set.range fun r : residueRing U => residueRingMap U δ hiso r - r) := by
  obtain ⟨s, a, b, hab, hlt⟩ := hf
  let a' : Fin s → unitBall U := fun i => ⟨a i, (a i).2, (hab i).1⟩
  let b' : Fin s → unitBall U := fun i => ⟨b i, (b i).2, (hab i).2⟩
  have e : (1 : residueRing U) = ∑ i, reduction U (a' i) * (residueRingMap U δ hiso (reduction U (b' i)) - reduction U (b' i)) := by
    simp only [residueRingMap_reduction, ← map_sub, ← map_mul, ← map_sum]
    rw [← map_one (reduction U), reduction_eq_reduction_iff]
    have e2 : ((1 : unitBall U) : P) - ((∑ i, a' i * (unitBallMap U δ hiso (b' i) - b' i) : unitBall U) : P) =
        -(∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1) := by
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, AddSubgroupClass.coe_sub,
        OneMemClass.coe_one, coe_unitBallMap, a', b']
      ring
    rw [e2, norm_neg]; exact hlt
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

variable (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)
  (hiso : ∀ δ ∈ E, IsIsometry U δ) (hfree : ∀ δ ∈ E, δ ≠ 1 → IsFree U δ)
include hiso hfree

theorem exists_norm_le_one_sumOverAutomorphisms_eq_one : ∃ χ : U.AA, ‖(χ : P)‖ ≤ 1 ∧ sumOverAutomorphisms U E hE χ = 1 := by
  classical
  let _ : MulSemiringAction E (residueRing U) := mulSemiringActionResidueRing U E hiso
  have _ : Fintype E := hE.fintype
  have hfree' : ∀ d : E, d ≠ 1 → (1 : residueRing U) ∈ Ideal.span (Set.range fun b : residueRing U => d • b - b) := by
    intro d hd
    have hd' : (d : U.AA ≃+* U.AA) ≠ 1 := fun h => hd (Subtype.ext h)
    exact one_mem_span_residueRingMap_sub_of_isFree U (hiso d d.2) (hfree d d.2 hd')
  obtain ⟨w, hw⟩ := exists_sum_smul_eq_one (G := E) (B := residueRing U) hfree'
  obtain ⟨w₀, rfl⟩ := reduction_surjective U w
  set t : U.AA := sumOverAutomorphisms U E hE ⟨w₀, w₀.2.1⟩ with ht
  have htS : ‖(t : P)‖ ≤ 1 := by
    simp only [ht, sumOverAutomorphisms]
    push_cast
    refine norm_sum_le_of_forall_le_of_nonneg _ _ zero_le_one fun δ hδ => ?_
    rw [hiso δ ((mem_automorphismFinset U E hE).1 hδ)]; exact w₀.2.2
  have hsum : (sumOverAutomorphisms U E hE ⟨w₀, w₀.2.1⟩ : P) = ∑ g : E, ((unitBallMap U g (hiso g g.2) w₀ : unitBall U) : P) := by
    simp only [sumOverAutomorphisms]
    push_cast
    rw [Finset.sum_subtype (automorphismFinset U E hE) (p := (· ∈ E)) (fun x => mem_automorphismFinset U E hE)]
    rfl
  have ht1 : ‖(t : P) - 1‖ < 1 := by
    have e : reduction U ⟨t, t.2, htS⟩ = reduction U 1 := by
      rw [map_one, ← hw]
      simp only [HSMul.hSMul, SMul.smul, mulSemiringActionResidueRing_smul, residueRingMap_reduction, ← map_sum]
      congr 1
      apply Subtype.ext
      push_cast
      rw [ht, hsum]
    rw [reduction_eq_reduction_iff] at e
    exact e
  have htn : ‖(t : P)‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one ht1
  have ht0 : (t : P) ≠ 0 := by intro h; rw [h, norm_zero] at htn; exact zero_ne_one htn
  have htinv : (t : P)⁻¹ ∈ U.AA := inv_mem_of_norm_one_sub_lt_one U.AA U.aff.2.1 t.2 (by rw [← norm_neg, neg_sub]; exact ht1)
  let ti : U.AA := ⟨(t : P)⁻¹, htinv⟩
  have htti : t * ti = 1 := Subtype.ext (by push_cast [ti]; exact mul_inv_cancel₀ ht0)
  have hinv : ∀ ε ∈ E, ε ti = ti := by
    intro ε hε
    have h1 : ε t = t := map_sumOverAutomorphisms_of_mem U E hE hε _
    have h2 : t * ε ti = 1 := by rw [← h1, ← map_mul, htti, map_one]
    calc ε ti = (ti * t) * ε ti := by rw [mul_comm ti t, htti, one_mul]
      _ = ti := by rw [mul_assoc, h2, mul_one]
  refine ⟨⟨w₀, w₀.2.1⟩ * ti, ?_, ?_⟩
  · push_cast [ti]
    rw [norm_mul, norm_inv, htn, inv_one, mul_one]; exact w₀.2.2
  · rw [sumOverAutomorphisms_mul_of_invariant U E hE hinv, ← ht, htti]

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
