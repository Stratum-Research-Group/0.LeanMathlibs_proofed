import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GradedFractionField
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j : ℕ}

def cubeSubmodule (i : K →ₐ[k] K') (G : TorusGrading k K j) (v : ι → K') (l : Fin j → ℤ) (e : ι → ℤ) :
    Submodule k K' where
  carrier := cubeGradedPiece i G v l e
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (G.pc l).add_mem hf hg, by rw [map_add, add_mul]⟩
  zero_mem' := ⟨0, (G.pc l).zero_mem, by rw [map_zero, zero_mul]⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, (G.pc l).smul_mem c hf, by rw [map_smul, smul_mul_assoc]⟩

variable (i : K →ₐ[k] K') (G : TorusGrading k K j) (v : ι → K')

theorem coe_cubeSubmodule (l : Fin j → ℤ) (e : ι → ℤ) : (cubeSubmodule i G v l e : Set K') = cubeGradedPiece i G v l e := rfl

theorem mem_cubeSubmodule {l : Fin j → ℤ} {e : ι → ℤ} {x : K'} :
    x ∈ cubeSubmodule i G v l e ↔ ∃ f ∈ G.pc l, x = i f * ∏ a, v a ^ e a := Iff.rfl

theorem prod_zpow_add (hv0 : ∀ a, v a ≠ 0) (e e' : ι → ℤ) :
    ∏ a, v a ^ (e + e') a = (∏ a, v a ^ e a) * ∏ a, v a ^ e' a := by
  simp_rw [Pi.add_apply, zpow_add₀ (hv0 _), Finset.prod_mul_distrib]

theorem mul_mem_cubeSubmodule (hv0 : ∀ a, v a ≠ 0) {l l' : Fin j → ℤ} {e e' : ι → ℤ} {x y : K'}
    (hx : x ∈ cubeSubmodule i G v l e) (hy : y ∈ cubeSubmodule i G v l' e') :
    x * y ∈ cubeSubmodule i G v (l + l') (e + e') := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨f * g, G.mul _ _ _ _ hf hg, by rw [map_mul, prod_zpow_add v hv0]; ring⟩

theorem inv_mem_cubeSubmodule {l : Fin j → ℤ} {e : ι → ℤ} {x : K'} (hx : x ∈ cubeSubmodule i G v l e) :
    x⁻¹ ∈ cubeSubmodule i G v (-l) (-e) := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨f⁻¹, G.inv _ _ hf, ?_⟩
  rw [mul_inv, map_inv₀, ← Finset.prod_inv_distrib]
  simp only [Pi.neg_apply, zpow_neg]

theorem one_mem_cubeSubmodule : (1 : K') ∈ cubeSubmodule i G v 0 0 := ⟨1, G.one, by simp⟩

theorem map_mem_cubeSubmodule {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) : i f ∈ cubeSubmodule i G v l 0 :=
  ⟨f, hf, by simp⟩

theorem mem_cubeSubmodule_single [DecidableEq ι] (a : ι) : v a ∈ cubeSubmodule i G v 0 (Pi.single a 1) := by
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

def weightPiece (w : Fin j' → ℤ) : Submodule k K' := cubeSubmodule i G v (splitWeight σ w).1 (splitWeight σ w).2

theorem weightPiece_combineWeight (l : Fin j → ℤ) (e : ι → ℤ) : weightPiece i G v σ (combineWeight σ l e) = cubeSubmodule i G v l e := by
  simp only [weightPiece, splitWeight_combineWeight]

theorem mul_mem_weightPiece (hv0 : ∀ a, v a ≠ 0) (w w' : Fin j' → ℤ) (x y : K')
    (hx : x ∈ weightPiece i G v σ w) (hy : y ∈ weightPiece i G v σ w') : x * y ∈ weightPiece i G v σ (w + w') :=
  mul_mem_cubeSubmodule i G v hv0 hx hy

theorem inv_mem_weightPiece (w : Fin j' → ℤ) (x : K') (hx : x ∈ weightPiece i G v σ w) : x⁻¹ ∈ weightPiece i G v σ (-w) :=
  inv_mem_cubeSubmodule i G v hx

theorem one_mem_weightPiece : (1 : K') ∈ weightPiece i G v σ 0 := one_mem_cubeSubmodule i G v

theorem cubeSubmodule_le_iSup_weightPiece (l : Fin j → ℤ) (e : ι → ℤ) : cubeSubmodule i G v l e ≤ ⨆ w, weightPiece i G v σ w := by
  rw [← weightPiece_combineWeight i G v σ l e]
  exact le_iSup (weightPiece i G v σ) _

theorem map_mem_iSup_weightPiece {a : K} (ha : a ∈ ⨆ l, G.pc l) : i a ∈ ⨆ w, weightPiece i G v σ w := by
  refine Submodule.iSup_induction G.pc (motive := fun a => i a ∈ ⨆ w, weightPiece i G v σ w) ha ?_
    (by simp) ?_
  · intro l x hx
    exact cubeSubmodule_le_iSup_weightPiece i G v σ l 0 (map_mem_cubeSubmodule i G v hx)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

theorem exists_eq_div_iSup_weightPiece {N : ι → ℕ} (hq : IsCubeVariables i v N) :
    ∀ x : K', ∃ a ∈ ⨆ w, weightPiece i G v σ w, ∃ b ∈ ⨆ w, weightPiece i G v σ w, b ≠ 0 ∧ x = a / b := by
  classical
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  refine exists_eq_div_iSup_of_adjoin_eq_top _ (mul_mem_weightPiece i G v σ hv0) (one_mem_weightPiece i G v σ) _ hq.2.2 ?_
  have h1 : (1 : K') ∈ ⨆ w, weightPiece i G v σ w := Submodule.mem_iSup_of_mem 0 (one_mem_weightPiece i G v σ)
  rintro t (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac f
    exact ⟨i a, map_mem_iSup_weightPiece i G v σ ha, i b, map_mem_iSup_weightPiece i G v σ hb, (map_ne_zero i).mpr hb0,
      map_div₀ i a b⟩
  · exact ⟨v a, cubeSubmodule_le_iSup_weightPiece i G v σ 0 _ (mem_cubeSubmodule_single i G v a), 1, h1, one_ne_zero, (div_one _).symm⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization
