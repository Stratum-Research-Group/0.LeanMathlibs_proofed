import Desingularization.LogResolution.HahnFieldEmbeddings.AlgebraicMatroid
open Set Polynomial

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {κ : Type*} [Field κ]

theorem isGenericTupleOver_empty_of_finiteRank (L : Type*) [Field L] [Algebra L κ] {B : Set κ}
    (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B) {N : ℕ} {α : Fin N → κ} (h : Desingularization.AbsorbingWords.IsGenericTupleOver L B α) :
    Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α := by
  have h1 := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_union_le_eRk_add_eRk B (range α)
  rw [h] at h1
  have h2 := eRk_range_le (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) α
  simp only [Desingularization.AbsorbingWords.IsGenericTupleOver, empty_union, Matroid.eRk_empty, zero_add]
  exact le_antisymm h2 ((ENat.add_le_add_iff_left (Matroid.eRk_ne_top_iff.2 fB)).1 h1)

theorem characterDegree_map {e : ℕ} (f : κ →+* κ) (hf : Function.Injective f) (χ : Fin e → κ[X]) :
    Desingularization.AbsorbingWords.characterDegree (fun i => (χ i).map f) = Desingularization.AbsorbingWords.characterDegree χ := by
  simp only [Desingularization.AbsorbingWords.characterDegree, natDegree_map_eq_of_injective hf]

end

section
variable {k κ G G' : Type*} [Field k] [Field κ] [Algebra k κ] [Group G] [Group G'] (p : ℕ)
  (σ : κ ≃ₐ[k] κ) {L L' : IntermediateField k κ} (hσ : (L' : Set κ) = σ '' L)
  (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) (φ : G →* G') (hφ : Function.Injective φ) {N e : ℕ}
  {h : (Fin N → κ) → κ → G} {h' : (Fin N → κ) → κ → G'} {Θ : (Fin e → κ) → G}
  {Θ' : (Fin e → κ) → G'}

include hσ hL hφ in
theorem isAdditiveCover_of_equiv (hh : ∀ α s, Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α → h' (fun i => σ (α i)) (σ s) = φ (h α s))
    (hΘ : ∀ z, Θ' (fun i => σ (z i)) = φ (Θ z)) (hF : Desingularization.AbsorbingWords.IsAdditiveCover p L h Θ) : Desingularization.AbsorbingWords.IsAdditiveCover p L' h' Θ' := by
  have hΘ' : ∀ s, Θ' s = φ (Θ fun i => σ.symm (s i)) := fun s => by
    rw [← hΘ]; congr 1; funext i; simp
  have hgen : ∀ {B : Set κ} {α : Fin N → κ}, Desingularization.AbsorbingWords.IsGenericTupleOver L (σ.symm '' B) (fun i => σ.symm (α i)) ↔
      Desingularization.AbsorbingWords.IsGenericTupleOver L' B α := fun {B α} => by
    rw [← isGenericTupleOver_image_iff σ hσ hL]
    have e1 : σ '' (σ.symm '' B) = B := by rw [image_image]; simp
    have e2 : (fun i => σ (σ.symm (α i))) = α := by funext i; simp
    rw [e1, e2]
  have himg : ∀ B : Set κ, σ '' (σ.symm '' B) = B := fun B => by rw [image_image]; simp
  refine ⟨fun s t => ?_, ?_, fun s hs i => ?_, ?_⟩
  · rw [hΘ', hΘ', hΘ', ← map_mul, ← hF.add]
    congr 2; funext i; simp
  · have e1 : range Θ' = φ '' range Θ := by
      ext g; constructor
      · rintro ⟨s, rfl⟩; exact ⟨_, ⟨_, rfl⟩, (hΘ' s).symm⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨_, hΘ z⟩
    rw [e1, hF.onto, ← Subgroup.coe_map, Desingularization.AbsorbingWords.genericValuesSubgroup, MonoidHom.map_closure, Desingularization.AbsorbingWords.genericValuesSubgroup]
    congr 2
    ext g; constructor
    · rintro ⟨_, ⟨α, s, hα, rfl⟩, rfl⟩
      refine ⟨fun i => σ (α i), σ s, ?_, (hh α s hα).symm⟩
      have := (isGenericTupleOver_image_iff σ hσ hL (B := ∅) (α := α)).2 hα
      rwa [image_empty] at this
    · rintro ⟨α, s, hα, rfl⟩
      have h1 : Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ fun i => σ.symm (α i) := by
        have := (hgen (B := ∅)).2 hα; rwa [image_empty] at this
      refine ⟨_, ⟨_, σ.symm s, h1, rfl⟩, ?_⟩
      rw [← hh _ _ h1]; congr 1 <;> simp
  · have h1 : Θ (fun i => σ.symm (s i)) = 1 := hφ (by rw [← hΘ', hs, map_one])
    have h2 := isAlgebraic_map σ hσ (hF.ker _ h1 i)
    simpa using h2
  · intro B hB χ hχ hχB α hα B' hB' s z hs hz a b ha hb hb0 hrel
    let f : κ →+* κ := σ.symm.toAlgHom.toRingHom
    have hf : Function.Injective f := σ.symm.injective
    have fx : ∀ x, f x = σ.symm x := fun _ => rfl
    have hB₀ : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) (σ.symm '' B) := by rw [← isFiniteRankFlat_image_iff σ hσ hL, himg]; exact hB
    have hα₀ : Desingularization.AbsorbingWords.IsGenericTupleOver L (σ.symm '' B) fun i => σ.symm (α i) := hgen.2 hα
    have hB'₀ : σ '' (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (σ.symm '' B ∪ range fun i => σ.symm (α i)) = B' := by
      rw [← algebraicMatroid_closure_image σ hσ, image_union, himg, ← range_comp, hB']
      congr 3; funext i; simp
    have mem : ∀ x, x ∈ B' ↔
        σ.symm x ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (σ.symm '' B ∪ range fun i => σ.symm (α i)) := fun x => by
      rw [← hB'₀]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨_, hx, by simp⟩
    have coef : ∀ {C : Set κ} {q : κ[X]}, Desingularization.AbsorbingWords.CoeffsMem C q → Desingularization.AbsorbingWords.CoeffsMem (σ.symm '' C) (q.map f) :=
      fun hq n => by rw [coeff_map, fx]; exact mem_image_of_mem _ (hq n)
    have coef' : ∀ {q : κ[X]}, Desingularization.AbsorbingWords.CoeffsMem B' q → Desingularization.AbsorbingWords.CoeffsMem
        ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (σ.symm '' B ∪ range fun i => σ.symm (α i))) (q.map f) :=
      fun hq n => by rw [coeff_map, fx, ← mem]; exact hq n
    have hz₀ : Θ (fun i => σ.symm (z i)) = h (fun i => σ.symm (α i)) (σ.symm s) := by
      apply hφ
      rw [← hΘ', hz, ← hh _ _ (isGenericTupleOver_empty_of_finiteRank L hB₀.2 hα₀)]
      congr 1 <;> simp
    have hχ₀ : (fun i => (χ i).map f) ≠ 0 := fun e0 => hχ (funext fun i => by
      have := congrFun e0 i
      simpa [Polynomial.map_eq_zero_iff hf] using this)
    have key := hF.characterDegree (σ.symm '' B) hB₀ (fun i => (χ i).map f) hχ₀ (fun i => coef (hχB i)) _ hα₀ _ rfl
      (σ.symm s) (fun i => σ.symm (z i)) (by rw [← mem]; exact hs) hz₀ (a.map f) (b.map f)
      (coef' ha) (coef' hb) (fun e0 => hb0 ((Polynomial.map_eq_zero_iff hf).1 e0))
      (by
        have e1 : Desingularization.AbsorbingWords.characterEval p (fun i => (χ i).map f) (fun i => σ.symm (z i)) = f (Desingularization.AbsorbingWords.characterEval p χ z) :=
          Desingularization.AbsorbingWords.characterEval_map p f χ z
        have e2 : Desingularization.AbsorbingWords.additivePolyEval p (a.map f) (σ.symm s) + Desingularization.AbsorbingWords.additivePolyEval p (b.map f) (f (Desingularization.AbsorbingWords.characterEval p χ z)) =
            σ.symm (Desingularization.AbsorbingWords.additivePolyEval p a s + Desingularization.AbsorbingWords.additivePolyEval p b (Desingularization.AbsorbingWords.characterEval p χ z)) := by
          rw [← fx s, Desingularization.AbsorbingWords.additivePolyEval_map, Desingularization.AbsorbingWords.additivePolyEval_map, ← map_add, fx]
        rw [e1, e2, ← mem]
        exact hrel)
    rw [natDegree_map_eq_of_injective hf, natDegree_map_eq_of_injective hf, characterDegree_map f hf] at key
    exact ⟨fun e0 => key.1 (by rw [e0, Polynomial.map_zero]), key.2⟩

end

section
variable {k κ G : Type*} [Field k] [Field κ] [Algebra k κ] [Group G] (p : ℕ)
  {L L₀ : IntermediateField k κ} {N e : ℕ} {h : (Fin N → κ) → κ → G} {Θ : (Fin e → κ) → G}

theorem isAdditiveCover_of_le_of_range_eq (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) (hL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀)
    (hF : Desingularization.AbsorbingWords.IsAdditiveCover p L h Θ) (honto : range Θ = (Desingularization.AbsorbingWords.genericValuesSubgroup L₀ h : Set G)) : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ h Θ := by
  refine ⟨hF.add, honto, fun s hs i => isAlgebraic_of_le hle (hF.ker s hs i), ?_⟩
  intro B hB χ hχ hχB α hα B' hB' s z hs hz a b ha hb hb0 hrel
  obtain ⟨hB1, hB2⟩ := isFiniteRankFlat_restrict_and_subset hL hL₀ hle hB
  have hFieldSubset : (L : Set κ) ⊆ B := (show (L : Set κ) ⊆ L₀ from hle).trans hB2
  have e : B' = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (B ∪ range α) := by
    rw [hB', algebraicMatroid_closure_eq_of_subset L₀ (hB2.trans subset_union_left), algebraicMatroid_closure_eq_of_subset L (hFieldSubset.trans subset_union_left)]
  exact hF.characterDegree B hB1 χ hχ hχB α ((isGenericTupleOver_iff_of_subset hL hL₀ hFieldSubset hB2).1 hα) B' e s z hs hz a b ha hb
    hb0 hrel

end

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords
