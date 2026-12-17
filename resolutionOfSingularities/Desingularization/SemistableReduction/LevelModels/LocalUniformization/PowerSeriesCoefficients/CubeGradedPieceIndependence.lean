import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GradedPieceOfWeight
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeGradingDetermined
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j : ℕ}
variable (i : K →ₐ[k] K') (G : TorusGrading vk K j) (v : ι → K')

theorem iSupIndep_gradedPieceSubmodule {N : ι → ℕ} (hq : IsCubeVariables i v N) :
    iSupIndep (fun p : (Fin j → ℤ) × (ι → ℤ) => gradedPieceSubmodule i G v p.1 p.2) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s x hx hsum
  have hx' : ∀ p ∈ s, ∃ f ∈ G.pc p.1, x p = i f * ∏ a, v a ^ p.2 a :=
    fun p hp => (mem_gradedPieceSubmodule i G v).mp (hx p hp)
  choose! f hf hxf using hx'
  let T := s.image Prod.snd
  let F : (ι → ℤ) → K := fun e => ∑ p ∈ s.filter (fun p => p.2 = e), f p
  let c : (ι → ℤ) → i.fieldRange := fun e => ⟨i (F e), F e, rfl⟩
  have hgroup : ∑ p ∈ s, x p =
      ∑ e ∈ T, algebraMap i.fieldRange K' (c e) * ∏ a, v a ^ e a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [IntermediateField.algebraMap_apply]
    show _ = i (F e) * _
    simp only [F, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [hxf p hp.1, hp.2]
  have hc := eq_zero_of_sum_mul_prod_zpow_eq_zero v hq.2.1 T c (by rw [← hgroup]; exact hsum)
  intro p hp
  have hFe : F p.2 = 0 := by
    have h1 := hc p.2 (Finset.mem_image_of_mem _ hp)
    have h2 : i (F p.2) = 0 := congrArg Subtype.val h1
    exact (map_eq_zero i).mp h2
  let t := (s.filter (fun q => q.2 = p.2)).image Prod.fst
  have hsumt : ∑ l ∈ t, f (l, p.2) = 0 := by
    rw [Finset.sum_image]
    · rw [← hFe]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨q1, q2⟩ := q
      have h2 : q2 = p.2 := (Finset.mem_filter.mp hq).2
      subst h2
      rfl
    · intro q hq q' hq' h
      exact Prod.ext h (((Finset.mem_filter.mp hq).2).trans ((Finset.mem_filter.mp hq').2).symm)
  have hmemt : ∀ l ∈ t, f (l, p.2) ∈ G.pc l := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨q1, q2⟩ := q
    have h2 : q2 = p.2 := (Finset.mem_filter.mp hq).2
    subst h2
    exact hf _ (Finset.mem_filter.mp hq).1
  have hp1 : p.1 ∈ t := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
  have hf0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero G.pc).mp G.indep t _ hmemt hsumt p.1 hp1
  rw [hxf p hp, show f p = f (p.1, p.2) from rfl, hf0, map_zero, zero_mul]

theorem gradedPieceSubmodule_ne_bot_iff (hv0 : ∀ a, v a ≠ 0) (l : Fin j → ℤ) (e : ι → ℤ) :
    gradedPieceSubmodule i G v l e ≠ ⊥ ↔ G.pc l ≠ ⊥ := by
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hx⟩
    exact ⟨f, hf, fun h => hx (by rw [h, map_zero, zero_mul])⟩
  · rintro ⟨f, hf, hf0⟩
    exact ⟨_, ⟨f, hf, rfl⟩, mul_ne_zero ((map_ne_zero i).mpr hf0)
      (Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hv0 a))⟩

theorem cubeGradedPiece_zero : cubeGradedPiece i G v 0 0 = i '' (G.pc 0 : Set K) := by
  ext x
  simp only [cubeGradedPiece, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, Set.mem_ofPred_eq,
    Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩

theorem degreeZeroTrdeg_eq_of_component_zero_eq_image {j' : ℕ} (G' : TorusGrading vk K' j') (h : (G'.pc 0 : Set K') = i '' (G.pc 0 : Set K)) :
    G'.degreeZeroTrdeg = G.degreeZeroTrdeg := by
  unfold TorusGrading.degreeZeroTrdeg
  rw [h, ← IntermediateField.adjoin_map]
  exact (IntermediateField.equivMap _ i).trdeg_eq.symm

section
variable {j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι)

def weightEquiv : ((Fin j → ℤ) × (ι → ℤ)) ≃ₗ[ℤ] (Fin j' → ℤ) where
  toFun p := joinWeight σ p.1 p.2
  invFun := splitWeight σ
  map_add' p q := by
    funext b
    simp only [joinWeight, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    rcases σ b with c | c <;> rfl
  map_smul' r p := by
    funext b
    simp only [joinWeight, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rcases σ b with c | c <;> rfl
  left_inv p := splitWeight_joinWeight σ p.1 p.2
  right_inv w := joinWeight_splitWeight σ w

theorem span_prod_univ {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (S : Set A) (h0 : (0 : A) ∈ S) :
    Submodule.span R (S ×ˢ (Set.univ : Set B)) = (Submodule.span R S).prod ⊤ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro ⟨a, b⟩ ⟨ha, -⟩
    exact Submodule.mem_prod.mpr ⟨Submodule.subset_span ha, Submodule.mem_top⟩
  · rintro ⟨a, b⟩ hab
    have ha := (Submodule.mem_prod.mp hab).1
    have h1 : (a, (0 : B)) ∈ Submodule.span R (S ×ˢ (Set.univ : Set B)) := by
      have h3 : LinearMap.inl R A B a ∈ (Submodule.span R S).map (LinearMap.inl R A B) :=
        Submodule.mem_map_of_mem ha
      rw [← Submodule.span_image] at h3
      refine Submodule.span_mono ?_ h3
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hs, Set.mem_univ _⟩
    have h2 : ((0 : A), b) ∈ Submodule.span R (S ×ˢ (Set.univ : Set B)) :=
      Submodule.subset_span ⟨h0, Set.mem_univ _⟩
    have h4 := add_mem h1 h2
    simpa using h4

theorem rank_eq_add_card (G' : TorusGrading vk K' j') (hpc : ∀ w, G'.pc w ≠ ⊥ ↔ G.pc (splitWeight σ w).1 ≠ ⊥) :
    G'.rank = G.rank + Fintype.card ι := by
  classical
  have h0 : (0 : Fin j → ℤ) ∈ {l | G.pc l ≠ ⊥} := by
    show G.pc 0 ≠ ⊥
    rw [Submodule.ne_bot_iff]
    exact ⟨1, G.one, one_ne_zero⟩
  have hset : {w | G'.pc w ≠ ⊥} =
      (weightEquiv σ) '' ({l | G.pc l ≠ ⊥} ×ˢ (Set.univ : Set (ι → ℤ))) := by
    rw [LinearEquiv.image_eq_preimage_symm]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    exact hpc w
  unfold TorusGrading.rank
  rw [hset, Submodule.span_image_linearEquiv, LinearEquiv.finrank_map_eq, span_prod_univ _ h0]
  set p := Submodule.span ℤ {l | G.pc l ≠ ⊥}
  have hr : LinearMap.range (LinearMap.prodMap p.subtype
      (LinearMap.id : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))) = p.prod ⊤ := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, LinearMap.range_id]
  have hinj : Function.Injective (LinearMap.prodMap p.subtype
      (LinearMap.id : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq, Submodule.subtype_apply,
      LinearMap.id_coe, id] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card]
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeGradingDetermined
