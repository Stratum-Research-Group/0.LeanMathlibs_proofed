import Foliation.Curves.Local.BoundedCase.ChartRequirementFacts

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section Pert
variable {T' : BlockTower Ω} {c : TowerChart F T'}

theorem isGoodLogDerivation_add_perturbation (h12 : ChartGoodPerturbationInvariance K F) (hT : T'.IsBlockTower F) (hc : c.IsTowerChart)
    {X : Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks)} (hX : IsGoodLogDerivation c X) {g : T'.stageField F T'.numBlocks}
    {W : Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks)} (hW : W ∈ c.logDerivations)
    (hg : ∃ γ ∈ c.lattice, (g : Ω) = F.valuePow γ ∧ (g : Ω) ∈ normLtOneInSubalgebra (c.stageRing T'.numBlocks)) : IsGoodLogDerivation c (X + g • W) := by
  have hR : (g : Ω) ∈ c.stageRing T'.numBlocks := hg.choose_spec.2.2.1
  refine ⟨add_mem_Lam c hX.1 (smul_mem_Lam c g (by obtain ⟨γ, -, -, h⟩ := hg; exact h.1) hW), ?_⟩
  have := ((h12 T' hT c hc X hX.1).1 1 (fun _ => g) (fun _ => W) (fun _ => ⟨hW, hg⟩)).1 hX.2
  simpa using this

theorem isGoodLogDerivation_add_perturbation_sum (h12 : ChartGoodPerturbationInvariance K F) (hT : T'.IsBlockTower F) (hc : c.IsTowerChart) {ι : Type*}
    (s : Finset ι) {X : Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks)} (hX : IsGoodLogDerivation c X)
    (g : ι → T'.stageField F T'.numBlocks) (W : ι → Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks))
    (hW : ∀ i ∈ s, W i ∈ c.logDerivations)
    (hg : ∀ i ∈ s, ∃ γ ∈ c.lattice, (g i : Ω) = F.valuePow γ ∧ (g i : Ω) ∈ normLtOneInSubalgebra (c.stageRing T'.numBlocks)) :
    IsGoodLogDerivation c (X + ∑ i ∈ s, g i • W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_comm (g a • W a), ← add_assoc]
    exact isGoodLogDerivation_add_perturbation h12 hT hc (ih (fun i hi => hW i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))) (hW a (Finset.mem_insert_self a s))
      (hg a (Finset.mem_insert_self a s))

end Pert

section Scaled
variable {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem eq_smul_of_agree_on_base_and_adjoined (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT' : (T.snoc z).IsBlockTower F)
    {c : TowerChart F (T.snoc z)} (hc : c.IsTowerChart) (htop : (T.snoc z).stageField F (T.snoc z).numBlocks = algClosureInCompletion K)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) {g : Ω} (hg : g ∈ algClosureInCompletion K)
    (θ : Derivation k ((T.snoc z).stageField F (T.snoc z).numBlocks) ((T.snoc z).stageField F (T.snoc z).numBlocks))
    (h1 : ∀ s ∈ T.stageField F T.numBlocks, derivationToFun θ s = g * derivationToFun D s)
    (h2 : ∀ q, derivationToFun θ (c.normalizedCoord (T.lastIdx z q)) = g * derivationToFun D (c.normalizedCoord (T.lastIdx z q))) :
    ∀ a : (T.snoc z).stageField F (T.snoc z).numBlocks, (θ a : Ω) = g * derivationToFun D (a : Ω) := by
  have hT : T.IsBlockTower F := ((T.isTower_snoc_iff z F).1 hT').1
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hle := topField_le_snoc_topField (F := F) T z
  set Dg := scaledDerivation htop g hg D
  have hDg : ∀ a ∈ (T.snoc z).stageField F (T.snoc z).numBlocks, derivationToFun Dg a = g * derivationToFun D a := by
    intro a ha
    rw [derivationToFun_apply_of_mem _ ha]
    exact scaledDerivation_apply htop g hg D ⟨a, ha⟩
  have heq : θ = Dg := by
    refine derivation_eq_of_eq_on_coord h h10 hT' hc fun e => ?_
    have hm := Derivations.coord_mem_L_top h hT' hc e
    rw [hDg _ hm]
    rcases e with i | j | p
    · exact h1 _ (xp_mem_L_top h.2 hc0 i)
    · exact h1 _ (t_mem_L_top j)
    · rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨q, rfl⟩
      · show derivationToFun θ (c.normalizedCoord (T.castSuccIdx z p')) = g * derivationToFun D (c.normalizedCoord (T.castSuccIdx z p'))
        rw [c.u_castSuccIdx p']
        exact h1 _ (u_mem_L_top h hT hc0 p')
      · exact h2 q
  intro a
  rw [heq]
  exact scaledDerivation_apply htop g hg D a

end Scaled

end Foliation.Curves.Local.BoundedCase
