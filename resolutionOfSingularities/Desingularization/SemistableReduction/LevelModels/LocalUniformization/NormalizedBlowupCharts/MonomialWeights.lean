import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PurelyTranscendentalExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] [DecidableEq ι] {j j' : ℕ}

def weight (σ : Fin j' ≃ Fin j ⊕ ι) (l : Fin j → ℤ) (e : ι → ℤ) : Fin j' → ℤ := fun b => Sum.elim l e (σ b)

theorem weight_add (σ : Fin j' ≃ Fin j ⊕ ι) (l l' : Fin j → ℤ) (e e' : ι → ℤ) :
    weight σ (l + l') (e + e') = weight σ l e + weight σ l' e' := by
  funext b; simp only [weight, Pi.add_apply]; rcases σ b with a | a <;> rfl

theorem weight_inj (σ : Fin j' ≃ Fin j ⊕ ι) {l l' : Fin j → ℤ} {e e' : ι → ℤ} (h : weight σ l e = weight σ l' e') :
    l = l' ∧ e = e' := by
  constructor
  · funext a; have := congrFun h (σ.symm (Sum.inl a)); simpa [weight] using this
  · funext a; have := congrFun h (σ.symm (Sum.inr a)); simpa [weight] using this

theorem weight_zero (σ : Fin j' ≃ Fin j ⊕ ι) : weight σ 0 0 = 0 := by
  funext b; simp only [weight, Pi.zero_apply]; rcases σ b with a | a <;> rfl

theorem exists_weight_eq (σ : Fin j' ≃ Fin j ⊕ ι) (w : Fin j' → ℤ) : ∃ l e, weight σ l e = w :=
  ⟨fun a => w (σ.symm (Sum.inl a)), fun a => w (σ.symm (Sum.inr a)), by
    funext b; simp only [weight]; rcases h : σ b with a | a
    · simp only [Sum.elim_inl]; rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]; rw [← h, Equiv.symm_apply_apply]⟩

noncomputable def monomial (v : ι → K') (e : ι → ℤ) : K' := ∏ a, v a ^ e a

theorem monomial_add {v : ι → K'} (hv : ∀ a, v a ≠ 0) (e e' : ι → ℤ) : monomial v (e + e') = monomial v e * monomial v e' := by
  unfold monomial; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a _ => ?_
  simp [zpow_add₀ (hv a)]

theorem monomial_zero (v : ι → K') : monomial v 0 = 1 := by simp [monomial]

theorem monomial_ne_zero {v : ι → K'} (hv : ∀ a, v a ≠ 0) (e : ι → ℤ) : monomial v e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hv a)

section
variable (G : TorusGrading vk K j) (i : K →ₐ[k] K') (v : ι → K')

def IsFiniteSumOfMonomials (s : K') : Prop := ∃ (S : Finset ((Fin j → ℤ) × (ι → ℤ))) (c : (Fin j → ℤ) × (ι → ℤ) → K),
  (∀ p, c p ∈ G.pc p.1) ∧ (∀ p ∉ S, c p = 0) ∧ s = ∑ p ∈ S, i (c p) * monomial v p.2

def homogeneousMonomials : Set K' := {x | ∃ l e, ∃ f ∈ G.pc l, x = i f * monomial v e}

theorem isFiniteSumOfMonomials_of_mem_span {s : K'} (hs : s ∈ Submodule.span k (homogeneousMonomials G i v)) : IsFiniteSumOfMonomials G i v s := by
  classical
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, e, f, hf, rfl⟩ := hx
    refine ⟨{(l, e)}, fun p => if p = (l, e) then f else 0, fun p => ?_, fun p hp => ?_, ?_⟩
    · show (if p = (l, e) then f else 0) ∈ G.pc p.1
      split_ifs with h
      · subst h; exact hf
      · exact zero_mem _
    · simp only [Finset.mem_singleton] at hp; simp [hp]
    · simp
  | zero => exact ⟨∅, fun _ => 0, fun p => zero_mem _, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, c, hc, hc0, rfl⟩ := hx
    obtain ⟨S', c', hc', hc0', rfl⟩ := hy
    refine ⟨S ∪ S', c + c', fun p => add_mem (hc p) (hc' p), fun p hp => ?_, ?_⟩
    · simp only [Finset.mem_union, not_or] at hp; simp [hc0 p hp.1, hc0' p hp.2]
    · simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_subset Finset.subset_union_left fun p _ hp => by simp [hc0 p hp]
      · exact Finset.sum_subset Finset.subset_union_right fun p _ hp => by simp [hc0' p hp]
  | smul a x _ hx =>
    obtain ⟨S, c, hc, hc0, rfl⟩ := hx
    refine ⟨S, a • c, fun p => Submodule.smul_mem _ a (hc p), fun p hp => by simp [hc0 p hp], ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc]

theorem mul_mem_homogeneousMonomials (hv : ∀ a, v a ≠ 0) {x y : K'} (hx : x ∈ homogeneousMonomials G i v) (hy : y ∈ homogeneousMonomials G i v) : x * y ∈ homogeneousMonomials G i v := by
  obtain ⟨l, e, f, hf, rfl⟩ := hx
  obtain ⟨l', e', f', hf', rfl⟩ := hy
  refine ⟨l + l', e + e', f * f', G.mul _ _ _ _ hf hf', ?_⟩
  rw [map_mul, monomial_add hv]; ring

theorem one_mem_homogeneousMonomials : (1 : K') ∈ homogeneousMonomials G i v := ⟨0, 0, 1, G.one, by simp [monomial_zero]⟩

theorem coe_adjoin_homogeneousMonomials_eq_span (hv : ∀ a, v a ≠ 0) :
    (Algebra.adjoin k (homogeneousMonomials G i v) : Set K') = Submodule.span k (homogeneousMonomials G i v) := by
  have h := Algebra.adjoin_eq_span_of_subset (R := k) (s := homogeneousMonomials G i v) (by
    intro x hx
    have hle : Submonoid.closure (homogeneousMonomials G i v) ≤
        { carrier := homogeneousMonomials G i v, mul_mem' := mul_mem_homogeneousMonomials G i v hv, one_mem' := one_mem_homogeneousMonomials G i v } :=
      Submonoid.closure_le.2 (fun y hy => hy)
    exact Submodule.subset_span (hle hx))
  rw [← h]; rfl

theorem adjoin_homogeneousMonomials_eq_top (hv : ∀ a, v a ≠ 0) (hV : IsPurelyTranscendentalBy i v) :
    IntermediateField.adjoin k (homogeneousMonomials G i v) = ⊤ := by
  rw [eq_top_iff, ← hV.2, IntermediateField.adjoin_le_iff]
  have hpc : ∀ f ∈ ⨆ l, G.pc l, i f ∈ IntermediateField.adjoin k (homogeneousMonomials G i v) := by
    intro f hf
    refine Submodule.iSup_induction G.pc (motive := fun f => i f ∈ IntermediateField.adjoin k (homogeneousMonomials G i v)) hf ?_ ?_ ?_
    · intro l f hf; exact IntermediateField.subset_adjoin _ _ ⟨l, 0, f, hf, by simp [monomial_zero]⟩
    · simp
    · intro a b ha hb; simp only [map_add]; exact add_mem ha hb
  rintro x (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac f
    rw [map_div₀]; exact div_mem (hpc a ha) (hpc b hb)
  · refine IntermediateField.subset_adjoin _ _ ⟨0, Pi.single a 1, 1, G.one, ?_⟩
    simp only [map_one, one_mul, monomial]
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem exists_mem_span_homogeneousMonomials_div (hv : ∀ a, v a ≠ 0) (hV : IsPurelyTranscendentalBy i v) (x : K') :
    ∃ r ∈ Submodule.span k (homogeneousMonomials G i v), ∃ s ∈ Submodule.span k (homogeneousMonomials G i v), x = r / s := by
  have hx : x ∈ IntermediateField.adjoin k (homogeneousMonomials G i v) := by rw [adjoin_homogeneousMonomials_eq_top G i v hv hV]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have e := coe_adjoin_homogeneousMonomials_eq_span G i v hv
  refine ⟨r, ?_, s, ?_, rfl⟩
  · rw [← SetLike.mem_coe, ← e]; exact hr
  · rw [← SetLike.mem_coe, ← e]; exact hs

end

def weightEquiv (σ : Fin j' ≃ Fin j ⊕ ι) : (Fin j → ℤ) × (ι → ℤ) ≃ (Fin j' → ℤ) where
  toFun p := weight σ p.1 p.2
  invFun w := (fun a => w (σ.symm (Sum.inl a)), fun a => w (σ.symm (Sum.inr a)))
  left_inv p := by
    ext a <;> simp [weight]
  right_inv w := by
    funext b; simp only [weight]; rcases h : σ b with a | a
    · simp only [Sum.elim_inl]; rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]; rw [← h, Equiv.symm_apply_apply]

theorem eq_of_sum_eq_of_mem_component_weight {G' : TorusGrading vk K' j'} (σ : Fin j' ≃ Fin j ⊕ ι) (S : Finset ((Fin j → ℤ) × (ι → ℤ)))
    (f g : (Fin j → ℤ) × (ι → ℤ) → K') (hf : ∀ p, f p ∈ G'.pc (weight σ p.1 p.2)) (hg : ∀ p, g p ∈ G'.pc (weight σ p.1 p.2))
    (h : ∑ p ∈ S, f p = ∑ p ∈ S, g p) : ∀ p ∈ S, f p = g p := by
  have H := (iSupIndep_iff_finsetSum_eq_imp_eq G'.pc).1 G'.indep (S.map (weightEquiv σ).toEmbedding)
    (f ∘ (weightEquiv σ).symm) (g ∘ (weightEquiv σ).symm) (fun w _ => by
      constructor
      · have := hf ((weightEquiv σ).symm w)
        have e : weight σ ((weightEquiv σ).symm w).1 ((weightEquiv σ).symm w).2 = w := (weightEquiv σ).apply_symm_apply w
        rw [e] at this; exact this
      · have := hg ((weightEquiv σ).symm w)
        have e : weight σ ((weightEquiv σ).symm w).1 ((weightEquiv σ).symm w).2 = w := (weightEquiv σ).apply_symm_apply w
        rw [e] at this; exact this) (by
      simp only [Finset.sum_map, Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]; exact h)
  intro p hp
  have := H (weightEquiv σ p) (Finset.mem_map_of_mem _ hp)
  simpa using this
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
