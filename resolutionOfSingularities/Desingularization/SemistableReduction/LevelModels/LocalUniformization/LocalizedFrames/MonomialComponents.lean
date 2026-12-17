import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.RemainingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j j' : ℕ}

theorem eq_of_sum_eq_of_mem_component (G : TorusGrading vk K' j') (U : Finset (Fin j' → ℤ)) (a b : (Fin j' → ℤ) → K')
    (ha : ∀ w, a w ∈ G.pc w) (hb : ∀ w, b w ∈ G.pc w) (hs : ∑ w ∈ U, a w = ∑ w ∈ U, b w) :
    ∀ w ∈ U, a w = b w := by
  classical
  intro w₀ hw₀
  have hc : ∀ w, a w - b w ∈ G.pc w := fun w => sub_mem (ha w) (hb w)
  have h0 : ∑ w ∈ U, (a w - b w) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [← Finset.add_sum_erase U _ hw₀] at h0
  have h1 : a w₀ - b w₀ = -∑ w ∈ U.erase w₀, (a w - b w) := eq_neg_of_add_eq_zero_left h0
  have h2 : a w₀ - b w₀ ∈ ⨆ (w) (_ : w ≠ w₀), G.pc w := by
    rw [h1]
    refine neg_mem (Submodule.sum_mem _ fun w hw => ?_)
    exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hw) (hc w))
  have := (Submodule.disjoint_def.1 (G.indep w₀)) _ (hc w₀) h2
  exact sub_eq_zero.1 this

theorem exists_finset_sum_eq_of_mem_iSup {ι₀ : Type} [DecidableEq ι₀] (M : ι₀ → Submodule k K') {x : K'} (hx : x ∈ ⨆ n, M n) :
    ∃ (s : Finset ι₀) (q : ι₀ → K'), (∀ n, q n ∈ M n) ∧ (∀ n ∉ s, q n = 0) ∧ x = ∑ n ∈ s, q n := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ x).1 hx
  refine ⟨f.support, fun n => f n, fun n => (f n).2, fun n hn => ?_, ?_⟩
  swap
  · rw [← hf]; rfl
  rw [DFinsupp.mem_support_iff, not_not] at hn
  simp [hn]

variable (i : K →ₐ[k] K') (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (v : ι → K')

def baseExponents (m : Fin j' → ℤ) : Fin j → ℤ := fun x => m (σ.symm (Sum.inl x))
def adjoinedVariableExponents (m : Fin j' → ℤ) : ι → ℤ := fun a => m (σ.symm (Sum.inr a))
def variableMonomial (m : Fin j' → ℤ) : K' := ∏ a, v a ^ adjoinedVariableExponents σ m a
def monomialShiftedComponent (m : Fin j' → ℤ) : Submodule k K' :=
  (G.pc (baseExponents σ m)).map ((LinearMap.mulRight k (variableMonomial σ v m)).comp i.toLinearMap)
def iSupShiftedComponents : Submodule k K' := ⨆ m, monomialShiftedComponent i G σ v m

variable {i G G' σ v}

theorem mem_monomialComponent_iff {m : Fin j' → ℤ} {y : K'} : y ∈ monomialShiftedComponent i G σ v m ↔ ∃ f ∈ G.pc (baseExponents σ m), y = i f * variableMonomial σ v m := by
  unfold monomialShiftedComponent; rw [Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, by simp⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, by simp⟩

theorem baseWeight_sumElim (l : Fin j → ℤ) (e : ι → ℤ) : baseExponents σ (fun b => Sum.elim l e (σ b)) = l := by
  funext x; simp [baseExponents]
theorem extraWeight_sumElim (l : Fin j → ℤ) (e : ι → ℤ) : adjoinedVariableExponents σ (fun b => Sum.elim l e (σ b)) = e := by
  funext x; simp [adjoinedVariableExponents]
theorem sumElim_baseWeight_extraWeight (m : Fin j' → ℤ) : (fun b => Sum.elim (baseExponents σ m) (adjoinedVariableExponents σ m) (σ b)) = m := by
  funext b
  rcases hb : σ b with x | a
  · simp only [Sum.elim_inl, baseExponents]; rw [← hb, Equiv.symm_apply_apply]
  · simp only [Sum.elim_inr, adjoinedVariableExponents]; rw [← hb, Equiv.symm_apply_apply]

theorem monomialComponent_le_component (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    (m : Fin j' → ℤ) : monomialShiftedComponent i G σ v m ≤ G'.pc m := by
  intro y hy
  obtain ⟨f, hf, rfl⟩ := mem_monomialComponent_iff.1 hy
  have := hwt (baseExponents σ m) (adjoinedVariableExponents σ m) f hf
  rwa [sumElim_baseWeight_extraWeight] at this

theorem monomialProduct_add (hv0 : ∀ a, v a ≠ 0) (m m' : Fin j' → ℤ) : variableMonomial σ v (m + m') = variableMonomial σ v m * variableMonomial σ v m' := by
  unfold variableMonomial adjoinedVariableExponents
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Pi.add_apply]
  exact zpow_add₀ (hv0 a) _ _

theorem mul_mem_monomialComponent (hv0 : ∀ a, v a ≠ 0) {m m' : Fin j' → ℤ} {x y : K'} (hx : x ∈ monomialShiftedComponent i G σ v m)
    (hy : y ∈ monomialShiftedComponent i G σ v m') : x * y ∈ monomialShiftedComponent i G σ v (m + m') := by
  obtain ⟨f, hf, rfl⟩ := mem_monomialComponent_iff.1 hx
  obtain ⟨f', hf', rfl⟩ := mem_monomialComponent_iff.1 hy
  refine mem_monomialComponent_iff.2 ⟨f * f', G.mul _ _ _ _ hf hf', ?_⟩
  rw [monomialProduct_add hv0, map_mul]; ring

theorem mul_mem_monomialSubring (hv0 : ∀ a, v a ≠ 0) {x y : K'} (hx : x ∈ iSupShiftedComponents i G σ v) (hy : y ∈ iSupShiftedComponents i G σ v) :
    x * y ∈ iSupShiftedComponents i G σ v := by
  refine Submodule.iSup_induction (monomialShiftedComponent i G σ v) (motive := fun x => x * y ∈ iSupShiftedComponents i G σ v) hx
    (fun m x hxm => ?_) (by simp) (fun x x' h1 h2 => by rw [add_mul]; exact add_mem h1 h2)
  refine Submodule.iSup_induction (monomialShiftedComponent i G σ v) (motive := fun y => x * y ∈ iSupShiftedComponents i G σ v) hy
    (fun m' y hym => Submodule.mem_iSup_of_mem (m + m') (mul_mem_monomialComponent hv0 hxm hym)) (by simp)
    (fun y y' h1 h2 => by rw [mul_add]; exact add_mem h1 h2)

theorem one_mem_monomialSubring : (1 : K') ∈ iSupShiftedComponents i G σ v := by
  refine Submodule.mem_iSup_of_mem 0 (mem_monomialComponent_iff.2 ⟨1, G.one, ?_⟩)
  simp [variableMonomial, adjoinedVariableExponents]

theorem apply_mem_monomialSubring {x : K} (hx : x ∈ ⨆ l, G.pc l) : i x ∈ iSupShiftedComponents i G σ v := by
  refine Submodule.iSup_induction G.pc (motive := fun x => i x ∈ iSupShiftedComponents i G σ v) hx (fun l f hf => ?_) (by simp)
    (fun x x' h1 h2 => by rw [map_add]; exact add_mem h1 h2)
  refine Submodule.mem_iSup_of_mem (fun b => Sum.elim l 0 (σ b)) (mem_monomialComponent_iff.2 ⟨f, by rwa [baseWeight_sumElim], ?_⟩)
  simp [variableMonomial, extraWeight_sumElim]

theorem variable_mem_monomialSubring (a : ι) : v a ∈ iSupShiftedComponents i G σ v := by
  classical
  refine Submodule.mem_iSup_of_mem (fun b => Sum.elim 0 (Pi.single a 1) (σ b))
    (mem_monomialComponent_iff.2 ⟨1, by rw [baseWeight_sumElim]; exact G.one, ?_⟩)
  rw [map_one, one_mul, variableMonomial, extraWeight_sumElim, Finset.prod_eq_single a (fun b _ hb => by simp [hb])
    (by simp)]
  simp
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
