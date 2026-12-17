import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GradedFractionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeGradingDetermined
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j : ℕ}

def gradedPieceSubmodule (i : K →ₐ[k] K') (G : TorusGrading vk K j) (v : ι → K') (l : Fin j → ℤ) (e : ι → ℤ) :
    Submodule k K' where
  carrier := cubeGradedPiece i G v l e
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (G.pc l).add_mem hf hg, by rw [map_add, add_mul]⟩
  zero_mem' := ⟨0, (G.pc l).zero_mem, by rw [map_zero, zero_mul]⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, (G.pc l).smul_mem c hf, by rw [map_smul, smul_mul_assoc]⟩

variable (i : K →ₐ[k] K') (G : TorusGrading vk K j) (v : ι → K')

theorem coe_gradedPieceSubmodule (l : Fin j → ℤ) (e : ι → ℤ) : (gradedPieceSubmodule i G v l e : Set K') = cubeGradedPiece i G v l e := rfl

theorem mem_gradedPieceSubmodule {l : Fin j → ℤ} {e : ι → ℤ} {x : K'} :
    x ∈ gradedPieceSubmodule i G v l e ↔ ∃ f ∈ G.pc l, x = i f * ∏ a, v a ^ e a := Iff.rfl

theorem prod_zpow_add (hv0 : ∀ a, v a ≠ 0) (e e' : ι → ℤ) :
    ∏ a, v a ^ (e + e') a = (∏ a, v a ^ e a) * ∏ a, v a ^ e' a := by
  simp_rw [Pi.add_apply, zpow_add₀ (hv0 _), Finset.prod_mul_distrib]

theorem mul_mem_gradedPieceSubmodule (hv0 : ∀ a, v a ≠ 0) {l l' : Fin j → ℤ} {e e' : ι → ℤ} {x y : K'}
    (hx : x ∈ gradedPieceSubmodule i G v l e) (hy : y ∈ gradedPieceSubmodule i G v l' e') :
    x * y ∈ gradedPieceSubmodule i G v (l + l') (e + e') := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨f * g, G.mul _ _ _ _ hf hg, by rw [map_mul, prod_zpow_add v hv0]; ring⟩

theorem inv_mem_gradedPieceSubmodule {l : Fin j → ℤ} {e : ι → ℤ} {x : K'} (hx : x ∈ gradedPieceSubmodule i G v l e) :
    x⁻¹ ∈ gradedPieceSubmodule i G v (-l) (-e) := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨f⁻¹, G.inv _ _ hf, ?_⟩
  rw [mul_inv, map_inv₀, ← Finset.prod_inv_distrib]
  simp only [Pi.neg_apply, zpow_neg]

theorem one_mem_gradedPieceSubmodule : (1 : K') ∈ gradedPieceSubmodule i G v 0 0 := ⟨1, G.one, by simp⟩

theorem map_mem_gradedPieceSubmodule {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) : i f ∈ gradedPieceSubmodule i G v l 0 :=
  ⟨f, hf, by simp⟩

theorem var_mem_gradedPieceSubmodule [DecidableEq ι] (a : ι) : v a ∈ gradedPieceSubmodule i G v 0 (Pi.single a 1) := by
  refine ⟨1, G.one, ?_⟩
  rw [map_one, one_mul, Fintype.prod_eq_single a (fun a' h => by simp [h])]
  simp

section
variable {j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)

def joinWeight (l : Fin j → ℤ) (e : ι → ℤ) : Fin j' → ℤ := fun b => Sum.elim l e (σ b)

def splitWeight (w : Fin j' → ℤ) : (Fin j → ℤ) × (ι → ℤ) :=
  (fun b => w (σ.symm (Sum.inl b)), fun a => w (σ.symm (Sum.inr a)))

theorem joinWeight_splitWeight (w : Fin j' → ℤ) : joinWeight σ (splitWeight σ w).1 (splitWeight σ w).2 = w := by
  funext b
  simp only [joinWeight, splitWeight]
  rcases h : σ b with c | c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    rw [← h, Equiv.symm_apply_apply]

theorem splitWeight_joinWeight (l : Fin j → ℤ) (e : ι → ℤ) : splitWeight σ (joinWeight σ l e) = (l, e) := by
  simp only [splitWeight, joinWeight, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]

theorem splitWeight_injective : Function.Injective (splitWeight (ι := ι) (j := j) σ) := by
  intro w w' h
  rw [← joinWeight_splitWeight σ w, ← joinWeight_splitWeight σ w', h]

theorem joinWeight_eq_zero_iff {l : Fin j → ℤ} {e : ι → ℤ} : joinWeight σ l e = 0 ↔ l = 0 ∧ e = 0 := by
  constructor
  · intro h
    have := splitWeight_joinWeight σ l e
    rw [h] at this
    simp only [splitWeight, Pi.zero_apply, Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    funext b
    simp only [joinWeight, Pi.zero_apply]
    rcases σ b <;> rfl

def gradedPieceOfWeight (w : Fin j' → ℤ) : Submodule k K' := gradedPieceSubmodule i G v (splitWeight σ w).1 (splitWeight σ w).2

theorem gradedPieceOfWeight_joinWeight (l : Fin j → ℤ) (e : ι → ℤ) : gradedPieceOfWeight i G v σ (joinWeight σ l e) = gradedPieceSubmodule i G v l e := by
  simp only [gradedPieceOfWeight, splitWeight_joinWeight]

theorem mul_mem_gradedPieceOfWeight (hv0 : ∀ a, v a ≠ 0) (w w' : Fin j' → ℤ) (x y : K')
    (hx : x ∈ gradedPieceOfWeight i G v σ w) (hy : y ∈ gradedPieceOfWeight i G v σ w') : x * y ∈ gradedPieceOfWeight i G v σ (w + w') :=
  mul_mem_gradedPieceSubmodule i G v hv0 hx hy

theorem inv_mem_gradedPieceOfWeight (w : Fin j' → ℤ) (x : K') (hx : x ∈ gradedPieceOfWeight i G v σ w) : x⁻¹ ∈ gradedPieceOfWeight i G v σ (-w) :=
  inv_mem_gradedPieceSubmodule i G v hx

theorem one_mem_gradedPieceOfWeight : (1 : K') ∈ gradedPieceOfWeight i G v σ 0 := one_mem_gradedPieceSubmodule i G v

theorem gradedPieceSubmodule_le_iSup (l : Fin j → ℤ) (e : ι → ℤ) : gradedPieceSubmodule i G v l e ≤ ⨆ w, gradedPieceOfWeight i G v σ w := by
  rw [← gradedPieceOfWeight_joinWeight i G v σ l e]
  exact le_iSup (gradedPieceOfWeight i G v σ) _

theorem map_mem_iSup_gradedPieceOfWeight {a : K} (ha : a ∈ ⨆ l, G.pc l) : i a ∈ ⨆ w, gradedPieceOfWeight i G v σ w := by
  refine Submodule.iSup_induction G.pc (motive := fun a => i a ∈ ⨆ w, gradedPieceOfWeight i G v σ w) ha ?_
    (by simp) ?_
  · intro l x hx
    exact gradedPieceSubmodule_le_iSup i G v σ l 0 (map_mem_gradedPieceSubmodule i G v hx)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

theorem gradedPieceOfWeight_exists_eq_div {N : ι → ℕ} (hq : IsCubeVariables i v N) :
    ∀ x : K', ∃ a ∈ ⨆ w, gradedPieceOfWeight i G v σ w, ∃ b ∈ ⨆ w, gradedPieceOfWeight i G v σ w, b ≠ 0 ∧ x = a / b := by
  classical
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  refine exists_eq_div_of_adjoin_eq_top _ (mul_mem_gradedPieceOfWeight i G v σ hv0) (one_mem_gradedPieceOfWeight i G v σ) _ hq.2.2 ?_
  have h1 : (1 : K') ∈ ⨆ w, gradedPieceOfWeight i G v σ w := Submodule.mem_iSup_of_mem 0 (one_mem_gradedPieceOfWeight i G v σ)
  rintro t (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac f
    exact ⟨i a, map_mem_iSup_gradedPieceOfWeight i G v σ ha, i b, map_mem_iSup_gradedPieceOfWeight i G v σ hb, (map_ne_zero i).mpr hb0,
      map_div₀ i a b⟩
  · exact ⟨v a, gradedPieceSubmodule_le_iSup i G v σ 0 _ (var_mem_gradedPieceSubmodule i G v a), 1, h1, one_ne_zero, (div_one _).symm⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeGradingDetermined
