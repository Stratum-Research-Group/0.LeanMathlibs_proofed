import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainMaximizationDefs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ProjectiveAtlas
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition_of_exists {b : Submonoid M → (M →* Multiplicative ℕ)} {u : M →* Multiplicative ℕ}
    (h : ∃ p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition
  rw [dif_pos h]
  exact h.choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlas_value_eq_sum (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) (N : ℕ)
    (u : M →* Multiplicative ℕ) (hs : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u).1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).correction N u = ∑ G ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u).1, (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G) := by
  classical
  show ∑ j ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u).1.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel, (N : ℚ) ^ j * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u).2 j = _
  rw [Finset.sum_image (fun F hF G hG h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_injOn hM hs hF hG h)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.sum_union_ite {α : Type*} [DecidableEq α] (s s' : Finset α) (f g : α → ℚ) :
    ∑ G ∈ s ∪ s', ((if G ∈ s then f G else 0) + (if G ∈ s' then g G else 0)) = ∑ G ∈ s, f G + ∑ G ∈ s', g G := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlas_projective_of_chain_maximality (hKI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainRepresentationMaximizes.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.AtlasProjective.{u} := by
  classical
  intro M _ hM b hb hU
  have hFG : Monoid.FG M := hM.2.2.1
  obtain ⟨N₀, hN⟩ := hKI M hM b hb hU
  refine ⟨N₀, fun N hN0 u v => ?_⟩
  have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition_of_exists (b := b) (u := u) (hU u).exists
  have hp' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition_of_exists (b := b) (u := v) (hU v).exists
  set s := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u).1 with hs_def
  set s' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b v).1 with hs'_def
  set t := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u).2 with ht_def
  set t' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b v).2 with ht'_def
  let τ : Submonoid M → ℚ := fun G => (if G ∈ s then t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G) else 0) + (if G ∈ s' then t' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G) else 0)
  have hpos : ∀ G ∈ s ∪ s', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤ ∧ 0 < τ G := by
    intro G hG
    have t0 : 0 ≤ (if G ∈ s then t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G) else 0) := by
      split_ifs with h
      · exact hp.2.1.2 _
      · exact le_rfl
    have t0' : 0 ≤ (if G ∈ s' then t' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G) else 0) := by
      split_ifs with h
      · exact hp'.2.1.2 _
      · exact le_rfl
    rcases Finset.mem_union.1 hG with h | h
    · refine ⟨(hp.1.1 G h).1, (hp.1.1 G h).2, ?_⟩
      have : 0 < (if G ∈ s then t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G) else 0) := by
        rw [if_pos h]; exact hp.2.2.1 _ (Finset.mem_image_of_mem _ h)
      exact add_pos_of_pos_of_nonneg this t0'
    · refine ⟨(hp'.1.1 G h).1, (hp'.1.1 G h).2, ?_⟩
      have : 0 < (if G ∈ s' then t' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G) else 0) := by
        rw [if_pos h]; exact hp'.2.2.1 _ (Finset.mem_image_of_mem _ h)
      exact add_pos_of_nonneg_of_pos t0 this
  have hrep : ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (u * v) m : ℚ) = ∑ G ∈ s ∪ s', τ G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ) := by
    intro m
    have e1 := hp.2.2.2 m
    have e2 := hp'.2.2.2 m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chainEval hFG b hp.1] at e1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chainEval hFG b hp'.1] at e2
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (u * v) m : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight; rw [MonoidHom.mul_apply, toAdd_mul, Nat.cast_add]
    rw [this, e1, e2]
    simp only [τ, add_mul, ite_mul, zero_mul]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.sum_union_ite]
    congr 1 <;> exact Finset.sum_congr rfl fun G _ => mul_comm _ _
  have hval : ∑ G ∈ s ∪ s', τ G * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).correction N u + (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).correction N v := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlas_value_eq_sum hFG b N u hp.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlas_value_eq_sum hFG b N v hp'.1]
    simp only [τ, add_mul, ite_mul, zero_mul]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.sum_union_ite]
    congr 1 <;> exact Finset.sum_congr rfl fun G _ => mul_comm _ _
  obtain ⟨h1, h2⟩ := hN N hN0 (u * v) (s ∪ s') τ hpos hrep
  rw [hval] at h1 h2
  exact ⟨h1, fun hnc => h2 fun hT => hnc ⟨s ∪ s', hT, Finset.subset_union_left, Finset.subset_union_right⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ProjectiveAtlas
