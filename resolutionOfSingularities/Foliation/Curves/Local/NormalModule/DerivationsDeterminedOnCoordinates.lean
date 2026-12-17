import Foliation.Curves.Local.NormalModule.UnboundedCase

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem le_relAlgClosure (L : IntermediateField k Ω) : L ≤ relAlgClosure L := fun x hx =>
  (IntermediateField.mem_restrictScalars _).2 ((algebraicClosure L Ω).algebraMap_mem ⟨x, hx⟩)

section

variable {T : BlockTower Ω}

theorem basisDerivation_isBasisDerivation (hL10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c0 : TowerChart F T} (hc0 : c0.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c0.IsBasisDerivation e (c0.basisDerivation e) := by
  have h := ((hL10 T hT c0 hc0).1 e).exists
  unfold TowerChart.basisDerivation; rw [dif_pos h]; exact h.choose_spec

theorem coord_mem_towerTop (hB : TowerFieldsBasicFacts K F) (hT : T.IsBlockTower F) {c0 : TowerChart F T} (hc0 : c0.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c0.coord e ∈ T.stageField F T.numBlocks := by
  have hL0 : frameFieldAlgClosure F ≤ T.stageField F T.numBlocks := (hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1
  rcases e with i | j | p
  · exact hL0 (hB.1 _ (hc0.isBaseChart.exponent_mem i))
  · refine hL0 (hB.2.1 ?_)
    exact le_relAlgClosure _ (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
  · exact (hB.2.2.2.2 T hT c0 hc0 p).2.2

theorem coord_or_one_ne_zero (hF : F.IsMonomialFrame) {c0 : TowerChart F T} (hc0 : c0.IsTowerChart) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    (if e.isLeft then c0.coord e else 1) ≠ 0 := by
  rcases e with i | j | p
  · simp only [Sum.isLeft_inl, if_true]
    exact hF.valuePow_ne_zero _ (hc0.isBaseChart.exponent_mem i)
  · simp
  · simp

theorem derivation_ext_on_coords (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hF : F.IsMonomialFrame)
    (hTm : T.IsMaximalThick F) {c0 : TowerChart F T} (hc0 : c0.IsTowerChart) (D1 D2 : Derivation k (T.stageField F T.numBlocks) Ω)
    (h : ∀ e, D1 ⟨c0.coord e, coord_mem_towerTop hB hTm.1 hc0 e⟩ = D2 ⟨c0.coord e, coord_mem_towerTop hB hTm.1 hc0 e⟩) :
    D1 = D2 := by
  obtain ⟨hext, -⟩ := hL15.2.2.1 T hTm
  obtain ⟨hfd, hrank⟩ := hL15.2.2.2.1 T hTm
  obtain ⟨Δh, ⟨hΔDD, hΔ⟩, -⟩ := hext (D1 - D2)
  have hθ : ∀ e, ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧
      ∀ a : T.stageField F T.numBlocks, θ a = ((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω) := fun e => by
    obtain ⟨θ, hθ, -⟩ := hext ((Algebra.linearMap (T.stageField F T.numBlocks) Ω).compDer (c0.basisDerivation e))
    exact ⟨θ, hθ.1, fun a => hθ.2 a⟩
  choose θh hθDD hθeq using hθ
  have hval : ∀ e e', θh e (c0.coord e') =
      if e = e' then (if e.isLeft then c0.coord e else 1) else 0 := fun e e' => by
    have := hθeq e ⟨c0.coord e', coord_mem_towerTop hB hTm.1 hc0 e'⟩
    rw [show c0.coord e' = ((⟨c0.coord e', coord_mem_towerTop hB hTm.1 hc0 e'⟩ : T.stageField F T.numBlocks) : Ω) from rfl,
      this]
    exact basisDerivation_isBasisDerivation hL10 hTm.1 hc0 e e' _ rfl
  let v : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → boundedDerivations k Ω := fun e => ⟨θh e, hθDD e⟩
  have hsumval : ∀ (g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Ω) e',
      ((∑ e, g e • v e : boundedDerivations k Ω) : Derivation k Ω Ω) (c0.coord e') =
        g e' * (if e'.isLeft then c0.coord e' else 1) := by
    intro g e'
    rw [Submodule.coe_sum, sum_derivation_apply]
    simp only [Submodule.coe_smul, Derivation.smul_apply, smul_eq_mul, v, hval]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hli : LinearIndependent Ω v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e'
    have := hsumval g e'
    rw [hg, Submodule.coe_zero, Derivation.zero_apply] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (coord_or_one_ne_zero hF hc0 e')
  have hcard : Fintype.card (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) = Module.finrank Ω (boundedDerivations k Ω) := by
    rw [hrank]; simp [Fintype.card_sum, BlockTower.numElems]; ring
  haveI := hfd
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hmem : (⟨Δh, hΔDD⟩ : boundedDerivations k Ω) ∈ Submodule.span Ω (Set.range v) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
  have hg0 : ∀ e', g e' = 0 := by
    intro e'
    have h1 := hsumval g e'
    rw [hg] at h1
    have h2 : Δh (c0.coord e') = 0 := by
      have := hΔ ⟨c0.coord e', coord_mem_towerTop hB hTm.1 hc0 e'⟩
      rw [show c0.coord e' = ((⟨c0.coord e', coord_mem_towerTop hB hTm.1 hc0 e'⟩ : T.stageField F T.numBlocks) : Ω) from rfl,
        this, Derivation.sub_apply, h e', sub_self]
    have h1' : Δh (c0.coord e') = g e' * (if e'.isLeft then c0.coord e' else 1) := h1
    rw [h2] at h1'
    exact (mul_eq_zero.1 h1'.symm).resolve_right (coord_or_one_ne_zero hF hc0 e')
  have hΔ0 : Δh = 0 := by
    have : (⟨Δh, hΔDD⟩ : boundedDerivations k Ω) = 0 := by rw [← hg]; simp [hg0]
    exact congrArg Subtype.val this
  ext a
  have := hΔ a
  rw [hΔ0, Derivation.zero_apply, Derivation.sub_apply] at this
  exact sub_eq_zero.1 this.symm

end

end Foliation.Curves.Local.NormalModule
