import Foliation.AllRanks.Local.Splitting.FlatModulePieces

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Splitting

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def pieceImage {A : AlgebroidData k Ω} {d q : ℕ} (E : Matrix (Fin d) (Fin q) Ω) (z : ModulePiece A d) : ModulePiece A q :=
  ⟨z.1, z.2.1 * E, z.2.2.1, z.2.2.2⟩

theorem pieceImage_spec {K : IntermediateField k Ω} {F : MonomialFrame K} {A : AlgebroidData k Ω} (M : AlgebroidModule A) {d : ℕ}
    (Bs : Fin A.ρ → Matrix (Fin d) (Fin d) Ω) (E : Matrix (Fin d) (Fin M.rank) Ω)
    (hE : ∀ j, entrywiseDeriv (A.basisAnchor j) E + E * M.connMatrix j = Bs j * E) (z : ModulePiece A d)
    (hz : IsGoodPiece F (⟨d, Bs⟩ : AlgebroidModule A) z) : IsGoodPiece F M (pieceImage E z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  refine ⟨h1, fun j => ?_, h3, h4, h5, h6⟩
  show entrywiseDeriv (A.basisAnchor j) (z.2.1 * E) + z.2.1 * E * M.connMatrix j = z.2.2.1 j * (z.2.1 * E)
  rw [entrywiseDeriv_mul_rect, Matrix.mul_assoc, add_assoc, ← Matrix.mul_add, hE j, ← Matrix.mul_assoc, ← Matrix.add_mul]
  rw [show entrywiseDeriv (A.basisAnchor j) z.2.1 + z.2.1 * Bs j = z.2.2.1 j * z.2.1 from h2 j, Matrix.mul_assoc]

theorem row_mul' {m d q : ℕ} (X : Matrix (Fin m) (Fin d) Ω) (E : Matrix (Fin d) (Fin q) Ω) (i : Fin m) :
    (X * E) i = X i ᵥ* E := by ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem range_vecMulLinear' {d q : ℕ} (E : Matrix (Fin d) (Fin q) Ω) :
    LinearMap.range (Matrix.vecMulLinear E) = Submodule.span Ω (Set.range E) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    simp only [Matrix.coe_vecMulLinear]
    exact vecMul_mem_of_rows_mem E (fun i => Submodule.subset_span (Set.mem_range_self i)) v
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp only [Matrix.coe_vecMulLinear]
    ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]

theorem span_pieceImage {A : AlgebroidData k Ω} {d q : ℕ} (E : Matrix (Fin d) (Fin q) Ω) (z : ModulePiece A d) :
    Submodule.span Ω (Set.range (pieceImage E z).2.1) = (Submodule.span Ω (Set.range z.2.1)).map (Matrix.vecMulLinear E) := by
  rw [Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image, Matrix.coe_vecMulLinear]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨z.2.1 i, ⟨i, rfl⟩, (row_mul' z.2.1 E i).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, row_mul' z.2.1 E i⟩

theorem span_le_iSup_pieceImage {A : AlgebroidData k Ω} {d q : ℕ} (E : Matrix (Fin d) (Fin q) Ω) (L : List (ModulePiece A d))
    (hL : (⨆ z ∈ L, Submodule.span Ω (Set.range z.2.1)) = ⊤) :
    Submodule.span Ω (Set.range E) ≤ ⨆ z ∈ L.map (pieceImage E), Submodule.span Ω (Set.range z.2.1) := by
  rw [← range_vecMulLinear', ← Submodule.map_top, ← hL, Submodule.map_iSup]
  refine iSup_le fun z => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hz => ?_
  rw [← span_pieceImage]
  exact le_iSup₂_of_le (pieceImage E z) (List.mem_map.2 ⟨z, hz, rfl⟩) le_rfl

theorem exists_goodPieceList {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h7a : TraceChangeOfBasis k Ω)
    (h10 : IntegralNonNilpotentAtLevel K F) (h12 : UniqueResidueSplitting K F) (h12B : ResidueSplittingSubmodules K F) {A : AlgebroidData k Ω} (hA : A.IsLieRinehart)
    (N₂ : AlgebroidModule A) (hF2 : N₂.IsFlat) (hNo : IsotropyActsNonNilpotently N₂) :
    ∀ (n : ℕ) (M : AlgebroidModule A), M.rank = n → M.IsFlat → ∃ L : List (ModulePiece A M.rank), IsGoodPieceList F M L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hMn hFM
  classical
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hk : CharZero k := hStd.1.1
  by_cases hq : M.rank = 0
  · refine ⟨[], by simp, by simp [hq], ?_⟩
    rw [eq_top_iff]
    intro x _
    have : x = 0 := funext fun i => absurd (hq ▸ i.2 : (i : ℕ) < 0) (Nat.not_lt_zero _)
    rw [this]; exact Submodule.zero_mem _
  have hqpos : 0 < M.rank := Nat.pos_of_ne_zero hq
  have hq0 : (M.rank : Ω) ≠ 0 := by
    have h1 : ((M.rank : ℕ) : Ω) = algebraMap k Ω (M.rank : k) := by simp
    rw [h1]; intro h
    have := hS.norm_algebraMap_eq_one (M.rank : k) (Nat.cast_ne_zero.2 hq); rw [h, norm_zero] at this; exact zero_ne_one this
  set β : Fin A.ρ → Ω := fun j => (M.rank : Ω)⁻¹ * (M.connMatrix j).trace with hβ
  have hcinv : ∀ j, A.basisAnchor j ((M.rank : Ω)⁻¹) = 0 := fun j => by
    have : ((M.rank : Ω))⁻¹ = algebraMap k Ω ((M.rank : k)⁻¹) := by simp
    rw [this, Derivation.map_algebraMap]
  by_cases hsee : ∃ X s, ModuleSees F (M.twist β) X s
  · obtain ⟨X, s, hs⟩ := hsee
    obtain ⟨V₁, V₂, hcompl, hne1, hne2, hst1, hst2⟩ :=
      exists_split_of_sees_traceless hStd h7a h10 h12 h12B hA N₂ hF2 hNo M hFM hqpos X s hs
    obtain ⟨E₁, Bs₁, hi1, hsp1, hsub1, hfl1⟩ := exists_submodule_of_stable hA M hFM V₁ hst1
    obtain ⟨E₂, Bs₂, hi2, hsp2, hsub2, hfl2⟩ := exists_submodule_of_stable hA M hFM V₂ hst2
    have hd : Module.finrank Ω V₁ + Module.finrank Ω V₂ = M.rank := by
      rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
    have hd1 : 0 < Module.finrank Ω V₁ := Nat.pos_of_ne_zero fun h => hne1 (Submodule.finrank_eq_zero.1 h)
    have hd2 : 0 < Module.finrank Ω V₂ := Nat.pos_of_ne_zero fun h => hne2 (Submodule.finrank_eq_zero.1 h)
    obtain ⟨L₁, hL₁⟩ := ih (Module.finrank Ω V₁) (by omega) (⟨Module.finrank Ω V₁, Bs₁⟩ : AlgebroidModule A) rfl hfl1
    obtain ⟨L₂, hL₂⟩ := ih (Module.finrank Ω V₂) (by omega) (⟨Module.finrank Ω V₂, Bs₂⟩ : AlgebroidModule A) rfl hfl2
    refine ⟨L₁.map (pieceImage E₁) ++ L₂.map (pieceImage E₂), ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.1 hz with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        exact pieceImage_spec M Bs₁ E₁ hsub1 y (hL₁.1 y hy)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        exact pieceImage_spec M Bs₂ E₂ hsub2 y (hL₂.1 y hy)
    · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have e1 : ((fun z : ModulePiece A M.rank => z.1) ∘ pieceImage E₁) = fun z => z.1 := rfl
      have e2 : ((fun z : ModulePiece A M.rank => z.1) ∘ pieceImage E₂) = fun z => z.1 := rfl
      rw [e1, e2, hL₁.2.1, hL₂.2.1]; exact hd
    · rw [eq_top_iff, ← hcompl.2.eq_top]
      refine sup_le ?_ ?_
      · calc V₁ = Submodule.span Ω (Set.range E₁) := hsp1.symm
          _ ≤ _ := le_trans (span_le_iSup_pieceImage E₁ L₁ hL₁.2.2) (iSup₂_le fun z hz => le_iSup₂_of_le z
            (List.mem_append.2 (Or.inl hz)) le_rfl)
      · calc V₂ = Submodule.span Ω (Set.range E₂) := hsp2.symm
          _ ≤ _ := le_trans (span_le_iSup_pieceImage E₂ L₂ hL₂.2.2) (iSup₂_le fun z hz => le_iSup₂_of_le z
            (List.mem_append.2 (Or.inr hz)) le_rfl)
  · push Not at hsee
    let z₀ : ModulePiece A M.rank := Sigma.mk M.rank ((1 : Matrix (Fin M.rank) (Fin M.rank) Ω), M.connMatrix, β)
    refine ⟨[z₀], ?_, by simp [z₀], ?_⟩
    · intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      refine ⟨hqpos, fun j => ?_, fun j => ?_, trace_cocycle M hFM _ hcinv, twist_flat M hFM β
        (trace_cocycle M hFM _ hcinv), fun X s => hsee X s⟩
      · show entrywiseDeriv (A.basisAnchor j) (1 : Matrix (Fin M.rank) (Fin M.rank) Ω) + 1 * M.connMatrix j = M.connMatrix j * 1
        rw [entrywiseDeriv_one', zero_add, Matrix.one_mul, Matrix.mul_one]
      · show ((M.rank : ℕ) : Ω) * ((M.rank : Ω)⁻¹ * (M.connMatrix j).trace) = (M.connMatrix j).trace
        rw [← _root_.mul_assoc, mul_inv_cancel₀ hq0, _root_.one_mul]
    · rw [eq_top_iff]
      refine le_trans ?_ (le_iSup₂_of_le z₀ (List.mem_singleton_self _) le_rfl)
      intro x _
      have hx : x = x ᵥ* (1 : Matrix (Fin M.rank) (Fin M.rank) Ω) := (Matrix.vecMul_one x).symm
      rw [hx]
      exact vecMul_mem_of_rows_mem _ (fun i => Submodule.subset_span (Set.mem_range_self i)) x

end Foliation.AllRanks.Local.Splitting

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flatModuleDecomposes_of_splitting (K : IntermediateField k Ω) (F : MonomialFrame K) (h7a : TraceChangeOfBasis k Ω) (h10 : IntegralNonNilpotentAtLevel K F)
    (h12 : UniqueResidueSplitting K F) (h12B : ResidueSplittingSubmodules K F) : FlatModuleDecomposes K F := by
  intro hStd A hA N₂ hF2 hNo M hFM
  obtain ⟨L, hL⟩ := exists_goodPieceList hStd h7a h10 h12 h12B hA N₂ hF2 hNo M.rank M rfl hFM
  exact ⟨decompositionOfPieces M L, decompositionOfPieces_isTurrittin M L hL⟩

end Foliation.AllRanks.Local.Splitting
