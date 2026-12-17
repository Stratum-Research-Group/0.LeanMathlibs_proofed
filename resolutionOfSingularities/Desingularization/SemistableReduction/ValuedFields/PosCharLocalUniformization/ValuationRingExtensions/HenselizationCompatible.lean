import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.TameExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.HenselizationMembership
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.StandardShapeExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def HenselizationCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s N : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (x' : Fin r → Ω)
    (θ' : Ω) (F F' : IntermediateField C Ω), IsSemistableShape w C x W θ → IsTamelyRamified p N w C x W θ x' θ' →
      (F : Set Ω) = henselization w (grothendieckGroup C x W θ) → (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') →
      IsIntegral F θ' ∧ ∀ b ∈ F', b ∈ Algebra.adjoin F (Set.range x' ∪ {θ'})

def IntegerRingCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s N : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (x' : Fin r → Ω)
    (θ' : Ω) (F F' : IntermediateField C Ω), IsSemistableShape w C x W θ → IsTamelyRamified p N w C x W θ x' θ' →
      (F : Set Ω) = henselization w (grothendieckGroup C x W θ) → (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') →
      ∀ c : (Fin r → Fin N) × Fin (minpoly F θ').natDegree → Ω, (∀ i, c i ∈ F) →
        w (∑ i, c i * (uniformizerMonomial x' i.1 * θ' ^ (i.2 : ℕ))) =
          Finset.univ.sup fun i => w (c i * (uniformizerMonomial x' i.1 * θ' ^ (i.2 : ℕ)))

section
variable {Ω : Type u} [Field Ω] {C : Subfield Ω} {r N : ℕ}

theorem valuation_monomial_update (x' : Fin r → Ω) (α : Fin r → Fin N) (i0 : Fin r) (v : Fin N) :
    uniformizerMonomial x' (Function.update α i0 v) * x' i0 ^ (α i0 : ℕ) = uniformizerMonomial x' α * x' i0 ^ (v : ℕ) := by
  classical
  unfold uniformizerMonomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
    Function.update_self]
  have : ∏ i ∈ Finset.univ.erase i0, x' i ^ (Function.update α i0 v i : ℕ) =
      ∏ i ∈ Finset.univ.erase i0, x' i ^ (α i : ℕ) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this]
  ring

end

theorem transcendentalExtension_of_generators (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hh : HenselizationCompatible p w C) (ho : IntegerRingCompatible p w C) : UniformizerCompatible p w C := by
  classical
  intro hp hS r s N x W θ x' θ' F F' hsh hT hF hF'
  obtain ⟨hint, hsub⟩ := hh hp hS r s N x W θ x' θ' F F' hsh hT hF hF'
  have hortho := ho hp hS r s N x W θ x' θ' F F' hsh hT hF hF'
  have hN : 0 < N := hT.1
  set f := (minpoly F θ').natDegree with hfdef
  have hf : 0 < f := minpoly.natDegree_pos hint
  have hxF : ∀ i, x i ∈ F := fun i => by
    have : x i ∈ (F : Set Ω) := by rw [hF]; exact mem_henselization_of_mem w _ (coordinate_mem (C := C) (W := W) (θ := θ) i)
    exact this
  have hx'F' : ∀ i, x' i ∈ F' := fun i => by
    have : x' i ∈ (F' : Set Ω) := by rw [hF']; exact mem_henselization_of_mem w _ (coordinate_mem (C := C) (W := W) (θ := θ') i)
    exact this
  have hθF' : θ' ∈ F' := by
    have : θ' ∈ (F' : Set Ω) := by rw [hF']; exact mem_henselization_of_mem w _ (primitiveElement_mem (C := C) (x := x') (W := W))
    exact this
  set E : (Fin r → Fin N) × Fin f → Ω := fun i => uniformizerMonomial x' i.1 * θ' ^ (i.2 : ℕ) with hE
  set V : Submodule F Ω := Submodule.span F (Set.range E) with hV
  have hEV : ∀ i, E i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hx'V : ∀ i0 : Fin r, ∀ v ∈ V, x' i0 * v ∈ V := by
    intro i0 v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨α, j⟩, rfl⟩ := hv
      by_cases hlt : (α i0 : ℕ) + 1 < N
      · have h := valuation_monomial_update x' α i0 ⟨(α i0 : ℕ) + 1, hlt⟩
        have : x' i0 * E (α, j) = E (Function.update α i0 ⟨(α i0 : ℕ) + 1, hlt⟩, j) := by
          have hx0 : x' i0 ^ (α i0 : ℕ) ≠ 0 := pow_ne_zero _ (hT.2.2.2.1.1.1 i0)
          apply mul_right_cancel₀ hx0
          simp only [hE]
          rw [mul_right_comm (uniformizerMonomial x' _), h, pow_succ]
          ring
        rw [this]; exact hEV _
      · have hv : (α i0 : ℕ) + 1 = N := by have := (α i0).2; omega
        have h := valuation_monomial_update x' α i0 ⟨0, hN⟩
        have h' : uniformizerMonomial x' α = uniformizerMonomial x' (Function.update α i0 ⟨0, hN⟩) * x' i0 ^ (α i0 : ℕ) := by
          rw [h]; simp
        have hxx : x' i0 * x' i0 ^ (α i0 : ℕ) = x i0 := by rw [← pow_succ', hv, hT.2.2.1 i0]
        have : x' i0 * E (α, j) = x i0 * E (Function.update α i0 ⟨0, hN⟩, j) := by
          simp only [hE]
          rw [h', ← hxx]
          ring
        have hsm : x i0 * E (Function.update α i0 ⟨0, hN⟩, j) =
            (⟨x i0, hxF i0⟩ : F) • E (Function.update α i0 ⟨0, hN⟩, j) := by
          rw [Algebra.smul_def]; rfl
        rw [this, hsm]
        exact V.smul_mem _ (hEV _)
    | zero => rw [mul_zero]; exact V.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact V.smul_mem c ha
  have hmin : θ' ^ f = -∑ k : Fin f, ((minpoly F θ').coeff k : Ω) * θ' ^ (k : ℕ) := by
    have h0 := minpoly.aeval F θ'
    rw [aeval_eq_sum_range, Finset.sum_range_succ, ← hfdef] at h0
    have hlead : (minpoly F θ').coeff f = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hlead, one_smul] at h0
    rw [eq_neg_iff_add_eq_zero, add_comm, ← h0, ← Finset.sum_range (fun k => ((minpoly F θ').coeff k : Ω) * θ' ^ k)]
    refine congrArg (· + θ' ^ f) (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def]; rfl
  have hθV : ∀ v ∈ V, θ' * v ∈ V := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨α, j⟩, rfl⟩ := hv
      by_cases hlt : (j : ℕ) + 1 < f
      · have : θ' * E (α, j) = E (α, ⟨(j : ℕ) + 1, hlt⟩) := by simp only [hE]; ring
        rw [this]; exact hEV _
      · have hv : (j : ℕ) + 1 = f := by have := j.2; omega
        have : θ' * E (α, j) = ∑ k : Fin f, (-((minpoly F θ').coeff k : Ω)) * E (α, k) := by
          simp only [hE]
          have hθθ : θ' * θ' ^ (j : ℕ) = θ' ^ f := by rw [← pow_succ', hv]
          rw [mul_left_comm, hθθ, hmin, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]
        refine V.sum_mem fun k _ => ?_
        have hsm : (-((minpoly F θ').coeff k : Ω)) * E (α, k) = (-(minpoly F θ').coeff k) • E (α, k) := by
          rw [Algebra.smul_def, map_neg]; rfl
        rw [hsm]
        exact V.smul_mem _ (hEV _)
    | zero => rw [mul_zero]; exact V.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact V.smul_mem c ha
  have hall : ∀ b ∈ Algebra.adjoin F (Set.range x' ∪ {θ'}), ∀ v ∈ V, b * v ∈ V := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      rcases hb with ⟨i, rfl⟩ | hb
      · exact hx'V i
      · rw [Set.mem_singleton_iff.1 hb]; exact hθV
    | algebraMap c => intro v hv; rw [← Algebra.smul_def]; exact V.smul_mem c hv
    | add a b _ _ ha hb => intro v hv; rw [add_mul]; exact V.add_mem (ha v hv) (hb v hv)
    | mul a b _ _ ha hb => intro v hv; rw [mul_assoc]; exact ha _ (hb v hv)
  set i0 : (Fin r → Fin N) × Fin f := (fun _ => ⟨0, hN⟩, ⟨0, hf⟩) with hi0
  have hE0 : E i0 = 1 := by simp [hE, hi0, uniformizerMonomial]
  have hspanE : ∀ b ∈ F', ∃ c : (Fin r → Fin N) × Fin f → Ω, (∀ i, c i ∈ F) ∧ b = ∑ i, c i * E i := by
    intro b hb
    have hbV : b ∈ V := by
      have := hall b (hsub b hb) 1 (hE0 ▸ hEV i0)
      rwa [mul_one] at this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hbV
    exact ⟨fun i => (c i : Ω), fun i => (c i).2, by rw [← hc]; simp only [Algebra.smul_def]; rfl⟩
  set n := Fintype.card ((Fin r → Fin N) × Fin f) with hn
  have hn0 : 0 < n := Fintype.card_pos_iff.2 ⟨i0⟩
  set σ0 : (Fin r → Fin N) × Fin f ≃ Fin (n - 1 + 1) :=
    (Fintype.equivFin _).trans (finCongr (by omega)) with hσ0
  set τ : (Fin r → Fin N) × Fin f ≃ Fin (n - 1 + 1) := σ0.trans (Equiv.swap (σ0 i0) 0) with hτ
  have hτ0 : τ i0 = 0 := by simp [hτ, Equiv.swap_apply_left]
  refine ⟨n - 1, fun k => E (τ.symm k), ?_, fun k => ?_, fun k => ?_, fun b hb => ?_, fun c hc => ?_⟩
  · show E (τ.symm 0) = 1
    rw [← hτ0, Equiv.symm_apply_apply]; exact hE0
  · exact mul_mem (prod_mem fun i _ => pow_mem (hx'F' i) _) (pow_mem hθF' _)
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hT.2.2.2.1.1.1 i)) ?_
    by_cases h0 : θ' = 0
    · have hf1 : f = 1 := by rw [hfdef, h0, minpoly.zero, natDegree_X]
      have : ((τ.symm k).2 : ℕ) = 0 := by have := (τ.symm k).2.2; omega
      rw [this, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ h0
  · obtain ⟨c, hcF, hbc⟩ := hspanE b hb
    refine ⟨fun k => c (τ.symm k), fun k => hcF _, ?_⟩
    rw [hbc]
    exact (Equiv.sum_comp τ.symm (fun i => c i * E i)).symm
  · have h := hortho (fun i => c (τ i)) (fun i => hc _)
    have hs : ∑ k, c k * E (τ.symm k) = ∑ i, c (τ i) * E i := by
      rw [← Equiv.sum_comp τ (fun k => c k * E (τ.symm k))]
      simp only [Equiv.symm_apply_apply]
    rw [hs]
    refine h.trans (le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun k _ => ?_))
    · have := Finset.le_sup (f := fun k => w (c k * E (τ.symm k))) (Finset.mem_univ (τ i))
      simpa only [Equiv.symm_apply_apply] using this
    · exact Finset.le_sup (f := fun i => w (c (τ i) * E i)) (Finset.mem_univ (τ.symm k)) |>.trans_eq'
        (by simp only [Equiv.apply_symm_apply])

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
