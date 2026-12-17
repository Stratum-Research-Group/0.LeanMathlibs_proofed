import Desingularization.SemistableReduction.SeriesFamilies.GradedFractionField
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGradingDetermined
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j : ℕ}

def pieceSubmodule (i : K →ₐ[k] K') (G : Desingularization.LogRegularModels.TorusGrading k K j) (v : ι → K') (l : Fin j → ℤ) (e : ι → ℤ) :
    Submodule k K' where
  carrier := cubeGradedPiece i G v l e
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (G.pc l).add_mem hf hg, by rw [map_add, add_mul]⟩
  zero_mem' := ⟨0, (G.pc l).zero_mem, by rw [map_zero, zero_mul]⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, (G.pc l).smul_mem c hf, by rw [map_smul, smul_mul_assoc]⟩

variable (i : K →ₐ[k] K') (G : Desingularization.LogRegularModels.TorusGrading k K j) (v : ι → K')

theorem coe_pieceSubmodule (l : Fin j → ℤ) (e : ι → ℤ) : (pieceSubmodule i G v l e : Set K') = cubeGradedPiece i G v l e := rfl

theorem mem_pieceSubmodule {l : Fin j → ℤ} {e : ι → ℤ} {x : K'} :
    x ∈ pieceSubmodule i G v l e ↔ ∃ f ∈ G.pc l, x = i f * ∏ a, v a ^ e a := Iff.rfl

theorem prod_zpow_add (hv0 : ∀ a, v a ≠ 0) (e e' : ι → ℤ) :
    ∏ a, v a ^ (e + e') a = (∏ a, v a ^ e a) * ∏ a, v a ^ e' a := by
  simp_rw [Pi.add_apply, zpow_add₀ (hv0 _), Finset.prod_mul_distrib]

theorem mul_mem_pieceSubmodule_add (hv0 : ∀ a, v a ≠ 0) {l l' : Fin j → ℤ} {e e' : ι → ℤ} {x y : K'}
    (hx : x ∈ pieceSubmodule i G v l e) (hy : y ∈ pieceSubmodule i G v l' e') :
    x * y ∈ pieceSubmodule i G v (l + l') (e + e') := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨f * g, G.mul _ _ _ _ hf hg, by rw [map_mul, prod_zpow_add v hv0]; ring⟩

theorem inv_mem_pieceSubmodule_neg {l : Fin j → ℤ} {e : ι → ℤ} {x : K'} (hx : x ∈ pieceSubmodule i G v l e) :
    x⁻¹ ∈ pieceSubmodule i G v (-l) (-e) := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨f⁻¹, G.inv _ _ hf, ?_⟩
  rw [mul_inv, map_inv₀, ← Finset.prod_inv_distrib]
  simp only [Pi.neg_apply, zpow_neg]

theorem one_mem_pieceSubmodule : (1 : K') ∈ pieceSubmodule i G v 0 0 := ⟨1, G.one, by simp⟩

theorem map_mem_pieceSubmodule {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) : i f ∈ pieceSubmodule i G v l 0 :=
  ⟨f, hf, by simp⟩

theorem var_mem_pieceSubmodule_single [DecidableEq ι] (a : ι) : v a ∈ pieceSubmodule i G v 0 (Pi.single a 1) := by
  refine ⟨1, G.one, ?_⟩
  rw [map_one, one_mul, Fintype.prod_eq_single a (fun a' h => by simp [h])]
  simp

section
variable {j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)

def combineWeight (l : Fin j → ℤ) (e : ι → ℤ) : Fin j' → ℤ := fun b => Sum.elim l e (σ b)

def splitWeight (w : Fin j' → ℤ) : (Fin j → ℤ) × (ι → ℤ) :=
  (fun b => w (σ.symm (Sum.inl b)), fun a => w (σ.symm (Sum.inr a)))

theorem combineWeight_splitWeight (w : Fin j' → ℤ) : combineWeight σ (splitWeight σ w).1 (splitWeight σ w).2 = w := by
  funext b
  simp only [combineWeight, splitWeight]
  rcases h : σ b with c | c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    rw [← h, Equiv.symm_apply_apply]

theorem splitWeight_combineWeight (l : Fin j → ℤ) (e : ι → ℤ) : splitWeight σ (combineWeight σ l e) = (l, e) := by
  simp only [splitWeight, combineWeight, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]

theorem splitWeight_injective : Function.Injective (splitWeight (ι := ι) (j := j) σ) := by
  intro w w' h
  rw [← combineWeight_splitWeight σ w, ← combineWeight_splitWeight σ w', h]

theorem combineWeight_eq_zero_iff {l : Fin j → ℤ} {e : ι → ℤ} : combineWeight σ l e = 0 ↔ l = 0 ∧ e = 0 := by
  constructor
  · intro h
    have := splitWeight_combineWeight σ l e
    rw [h] at this
    simp only [splitWeight, Pi.zero_apply, Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    funext b
    simp only [combineWeight, Pi.zero_apply]
    rcases σ b <;> rfl

def cubePiece (w : Fin j' → ℤ) : Submodule k K' := pieceSubmodule i G v (splitWeight σ w).1 (splitWeight σ w).2

theorem cubePiece_combineWeight (l : Fin j → ℤ) (e : ι → ℤ) : cubePiece i G v σ (combineWeight σ l e) = pieceSubmodule i G v l e := by
  simp only [cubePiece, splitWeight_combineWeight]

theorem mul_mem_cubePiece_add (hv0 : ∀ a, v a ≠ 0) (w w' : Fin j' → ℤ) (x y : K')
    (hx : x ∈ cubePiece i G v σ w) (hy : y ∈ cubePiece i G v σ w') : x * y ∈ cubePiece i G v σ (w + w') :=
  mul_mem_pieceSubmodule_add i G v hv0 hx hy

theorem inv_mem_cubePiece_neg (w : Fin j' → ℤ) (x : K') (hx : x ∈ cubePiece i G v σ w) : x⁻¹ ∈ cubePiece i G v σ (-w) :=
  inv_mem_pieceSubmodule_neg i G v hx

theorem one_mem_cubePiece_zero : (1 : K') ∈ cubePiece i G v σ 0 := one_mem_pieceSubmodule i G v

theorem pieceSubmodule_le_iSup_cubePiece (l : Fin j → ℤ) (e : ι → ℤ) : pieceSubmodule i G v l e ≤ ⨆ w, cubePiece i G v σ w := by
  rw [← cubePiece_combineWeight i G v σ l e]
  exact le_iSup (cubePiece i G v σ) _

theorem map_mem_iSup_cubePiece {a : K} (ha : a ∈ ⨆ l, G.pc l) : i a ∈ ⨆ w, cubePiece i G v σ w := by
  refine Submodule.iSup_induction G.pc (motive := fun a => i a ∈ ⨆ w, cubePiece i G v σ w) ha ?_
    (by simp) ?_
  · intro l x hx
    exact pieceSubmodule_le_iSup_cubePiece i G v σ l 0 (map_mem_pieceSubmodule i G v hx)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

theorem exists_eq_div_cubePiece {N : ι → ℕ} (hq : IsCubeVariables i v N) :
    ∀ x : K', ∃ a ∈ ⨆ w, cubePiece i G v σ w, ∃ b ∈ ⨆ w, cubePiece i G v σ w, b ≠ 0 ∧ x = a / b := by
  classical
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  refine exists_eq_div_of_adjoin_eq_top _ (mul_mem_cubePiece_add i G v σ hv0) (one_mem_cubePiece_zero i G v σ) _ hq.2.2 ?_
  have h1 : (1 : K') ∈ ⨆ w, cubePiece i G v σ w := Submodule.mem_iSup_of_mem 0 (one_mem_cubePiece_zero i G v σ)
  rintro t (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac f
    exact ⟨i a, map_mem_iSup_cubePiece i G v σ ha, i b, map_mem_iSup_cubePiece i G v σ hb, (map_ne_zero i).mpr hb0,
      map_div₀ i a b⟩
  · exact ⟨v a, pieceSubmodule_le_iSup_cubePiece i G v σ 0 _ (var_mem_pieceSubmodule_single i G v a), 1, h1, one_ne_zero, (div_one _).symm⟩
end
end Desingularization.SemistableReduction.BallFamilies.CubeGradingDetermined
