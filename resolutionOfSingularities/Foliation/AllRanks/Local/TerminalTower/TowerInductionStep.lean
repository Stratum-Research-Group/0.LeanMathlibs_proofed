import Foliation.AllRanks.Local.TerminalTower.TowerSplittingChart

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem mem_divisibleValueGroup_of_mem_closure {ρ : ℕ} {gam : Fin ρ → ℝ} (h : ∀ i, gam i ∈ divisibleValueGroup K) :
    ∀ g ∈ AddSubmonoid.closure (Set.range gam), g ∈ divisibleValueGroup K := by
  intro g hg
  have : AddSubmonoid.closure (Set.range gam) ≤ (divisibleValueGroup K).toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact this hg

structure TowerHypotheses (F : MonomialFrame K) (ρ : ℕ) (gam : Fin ρ → ℝ) (Dp : Fin ρ → Derivation k Ω Ω) (τ : ℝ) : Prop where
  std : IsStandardFramedSetup K F
  omegaFacts : DifferentialFormFacts K F
  isStandard : ∀ i, (splittingDatumOf F (Dp i) τ).IsStandard F
  exponent_mem_divisibleValueGroup : ∀ i, gam i ∈ divisibleValueGroup K
  semiInvariant : ∀ i, ∀ γ ∈ divisibleValueGroup K, ∀ h : Ω, F.valuePow (-γ) * h ∈ completionIn K →
    F.valuePow (-(γ + gam i)) * Dp i h ∈ completionIn K
  lieDerivativeResBound : ∀ i, LieDerivativeResBound F (splittingDatumOf F (Dp i) τ)
  gradedLieOperator : ∀ i, GradedLieOperatorExistsUnique F (splittingDatumOf F (Dp i) τ)

def BlockAndLieNextConditionsAll (F : MonomialFrame K) (ρ : ℕ) (gam : Fin ρ → ℝ) (Dp : Fin ρ → Derivation k Ω Ω) (C : CyclicBlockData Ω)
    (cs : Fin ρ → ℕ → ℕ → ℕ → Ω) (g : ℕ → ℕ → ℝ) (m : ℕ) : Prop :=
  BlockConditions F (frameFieldAlgClosure F) C m ∧ (∀ i, ∀ l < m, ∀ t s : ℕ, cs i l t s ∈ residueCoordAlgClosure F) ∧
    (∀ i, LieNextBound F (frameFieldAlgClosure F) (Dp i) (withCoeff C (cs i)) C.μ C.ε m) ∧
    (∀ l < m, ∀ t < C.blockSize l, g l t ∈ AddSubmonoid.closure (Set.range gam) ∧ F.valuePow (-(g l t)) * C.elem l t ∈ K)

variable {F : MonomialFrame K} {ρ : ℕ} {gam : Fin ρ → ℝ} {Dp : Fin ρ → Derivation k Ω Ω} {τ : ℝ}

theorem blockAndLieNextConditionsAll_zero (C : CyclicBlockData Ω) (cs : Fin ρ → ℕ → ℕ → ℕ → Ω) (g : ℕ → ℕ → ℝ) :
    BlockAndLieNextConditionsAll F ρ gam Dp C cs g 0 :=
  ⟨fun l hl => absurd hl (Nat.not_lt_zero l), fun _ l hl => absurd hl (Nat.not_lt_zero l),
    fun _ l hl => absurd hl (Nat.not_lt_zero l), fun l hl => absurd hl (Nat.not_lt_zero l)⟩

theorem blockAndLieNextConditions_of_all {C : CyclicBlockData Ω} {cs : Fin ρ → ℕ → ℕ → ℕ → Ω} {g : ℕ → ℕ → ℝ} {m : ℕ}
    (hS : BlockAndLieNextConditionsAll F ρ gam Dp C cs g m) (i : Fin ρ) : BlockAndLieNextConditions K F (splittingDatumOf F (Dp i) τ) (withCoeff C (cs i)) m := by
  refine ⟨fun l hl => ?_, hS.2.2.1 i⟩
  obtain ⟨hblk, hbr, horth, hv, hμ, hε⟩ := hS.1 l hl
  have e : (withCoeff C (cs i)).level (splittingDatumOf F (Dp i) τ).baseField l = C.level (frameFieldAlgClosure F) l := level_withCoeff C (cs i) (frameFieldAlgClosure F) l
  rw [e]
  exact ⟨hblk, hbr, horth, hv, fun t s => hS.2.1 i l hl t s, hμ, hε⟩

theorem exponent_mem_divisibleValueGroup_of_closure (hgam : ∀ i, gam i ∈ divisibleValueGroup K) {C : CyclicBlockData Ω} {g : ℕ → ℕ → ℝ} {m : ℕ}
    (h : ∀ l < m, ∀ t < C.blockSize l, g l t ∈ AddSubmonoid.closure (Set.range gam) ∧ F.valuePow (-(g l t)) * C.elem l t ∈ K) :
    ∀ l < m, ∀ t < C.blockSize l, g l t ∈ divisibleValueGroup K ∧ F.valuePow (-(g l t)) * C.elem l t ∈ K :=
  fun l hl t ht => ⟨mem_divisibleValueGroup_of_mem_closure hgam _ (h l hl t ht).1, (h l hl t ht).2⟩

theorem levelFieldFacts_of_blockAndLieNextConditionsAll (H : TowerHypotheses F ρ gam Dp τ) {C : CyclicBlockData Ω} {cs : Fin ρ → ℕ → ℕ → ℕ → Ω}
    {g : ℕ → ℕ → ℝ} {m : ℕ} (hS : BlockAndLieNextConditionsAll F ρ gam Dp C cs g m) : LevelFieldFacts F (frameFieldAlgClosure F) (C.level (frameFieldAlgClosure F) m) :=
  levelFieldFacts_level H.std.2 hS.1 g (exponent_mem_divisibleValueGroup_of_closure H.exponent_mem_divisibleValueGroup hS.2.2.2)

theorem grClassesIndependent_congr {M : IntermediateField k Ω} {ω ω' : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ} {n : ℕ}
    (h : ∀ t < n, ω t = ω' t) (hG : GrClassesIndependent M ω lam n) : GrClassesIndependent M ω' lam n := by
  intro hh l hex hl
  have : ∑ t ∈ Finset.range n, hh t • ω' t = ∑ t ∈ Finset.range n, hh t • ω t :=
    Finset.sum_congr rfl (fun t ht => by rw [h t (Finset.mem_range.mp ht)])
  rw [this]; exact hG hh l hex hl

theorem lieDerivative_res_bound {S : SplittingDatum K} (hb : GradedLieOperatorExistsUnique F S) (hH : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hSj : BlockAndLieNextConditions K F S C m) (l : ℝ) (ω : BoundedDifferentials S.baseField)
    (hω' : (l : EReal) ≤ differentialVal (C.level S.baseField m) (restrictForm S.baseField (C.level S.baseField m) ω))
    (hlift : ∀ i < m, ((l - C.μ i / 2 : ℝ) : EReal) < differentialVal S.baseField ω) :
    (l : EReal) ≤ differentialVal (C.level S.baseField m) (restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting ω)) := by
  obtain ⟨N, hN, -⟩ := (hb hH C m hSj).1 l
  obtain ⟨h2, -⟩ := hN _ hω' ω rfl hlift
  exact h2

theorem exists_approx_in_level (H : TowerHypotheses F ρ gam Dp τ) {M : IntermediateField k Ω} (hMF : LevelFieldFacts F (frameFieldAlgClosure F) M) {z : Ω}
    {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hz : F.valuePow (-γ) * z ∈ K) {b : ℝ} (hb : (b : EReal) < breadth M z) :
    ∃ a ∈ M, F.valuePow (-γ) * (z - a) ∈ completionIn K ∧ (b : EReal) < addVal (z - a) := by
  obtain ⟨a0, ha0⟩ := lt_iSup_iff.mp hb
  obtain ⟨E, hEK, hE⟩ := hMF.exists_upper_eq_relAlgClosure
  have hF := H.std.2
  have hw : F.valuePow (-γ) * z ∈ completionIn K := subset_closure hz
  have hb0 : F.valuePow (-γ) * (a0 : Ω) ∈ M := M.mul_mem (hMF.isBaseField_upper.2.1 (xpow_mem_frameFieldAlgClosure hF (neg_mem hγ))) a0.2
  obtain ⟨a', ha'M, ha'Kh, ha'⟩ := H.omegaFacts.breadth_facts.2 M E hMF.isBaseField_upper hEK hE _ hw _ hb0
  refine ⟨F.valuePow γ * a', M.mul_mem (hMF.isBaseField_upper.2.1 (xpow_mem_frameFieldAlgClosure hF hγ)) ha'M, ?_, ?_⟩
  · have : F.valuePow (-γ) * (z - F.valuePow γ * a') = F.valuePow (-γ) * z - a' := by
      rw [mul_sub, ← mul_assoc, xpow_neg_mul_xpow_eq_one hF hγ, one_mul]
    rw [this]; exact sub_mem_completionIn hw (H.omegaFacts.henselization_completion_facts.1 ha'Kh)
  · have e1 : z - F.valuePow γ * a' = F.valuePow γ * (F.valuePow (-γ) * z - a') := by
      rw [mul_sub, ← mul_assoc, xpow_mul_xpow_neg hF hγ, one_mul]
    have e2 : z - (a0 : Ω) = F.valuePow γ * (F.valuePow (-γ) * z - F.valuePow (-γ) * a0) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, xpow_mul_xpow_neg hF hγ, one_mul, one_mul]
    rw [e1]; rw [e2, Curves.Local.ThickTowers.nu_mul'] at ha0; rw [Curves.Local.ThickTowers.nu_mul']
    exact lt_of_lt_of_le ha0 (add_le_add_right ha' _)

theorem exists_candidate (H : TowerHypotheses F ρ gam Dp τ) {C : CyclicBlockData Ω} {cs : Fin ρ → ℕ → ℕ → ℕ → Ω}
    {g : ℕ → ℕ → ℝ} {m : ℕ} (hS : BlockAndLieNextConditionsAll F ρ gam Dp C cs g m) {e : ℝ} (he : 0 < e)
    (heμ : ∀ l < m, e ≤ C.μ l / 2) (β : ℝ) (i : Fin ρ) {yt at_ : Ω} {gt : ℝ}
    (hgt : gt ∈ AddSubmonoid.closure (Set.range gam)) (hat : at_ ∈ C.level (frameFieldAlgClosure F) m)
    (hKh : F.valuePow (-gt) * (yt - at_) ∈ completionIn K)
    (hnu : ((β - e : ℝ) : EReal) < addVal (yt - at_))
    (hv : (β : EReal) ≤ differentialVal (C.level (frameFieldAlgClosure F) m) (boundedDifferential (C.level (frameFieldAlgClosure F) m) yt)) :
    ∃ y' a' : Ω, F.valuePow (-(gt + gam i)) * y' ∈ K ∧ y' ∈ algClosureInCompletion K ∧ a' ∈ C.level (frameFieldAlgClosure F) m ∧
      F.valuePow (-(gt + gam i)) * (y' - a') ∈ completionIn K ∧ ((β - e : ℝ) : EReal) < addVal (y' - a') ∧
      (β : EReal) ≤ differentialVal (C.level (frameFieldAlgClosure F) m) (boundedDifferential (C.level (frameFieldAlgClosure F) m) y') ∧
      (β : EReal) < addVal (y' - Dp i (yt - at_)) := by
  classical
  set M := C.level (frameFieldAlgClosure F) m with hM
  have hF := H.std.2
  have hO := H.omegaFacts
  have hMF := levelFieldFacts_of_blockAndLieNextConditionsAll H hS
  have hgtΓ : gt ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_closure H.exponent_mem_divisibleValueGroup _ hgt
  have hγ : gt + gam i ∈ divisibleValueGroup K := add_mem hgtΓ (H.exponent_mem_divisibleValueGroup i)
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = gt + gam i := ⟨_, rfl⟩
  rw [← hγdef] at hγ ⊢
  obtain ⟨h, hhdef⟩ : ∃ h, h = yt - at_ := ⟨_, rfl⟩
  rw [← hhdef] at hKh hnu ⊢
  have hw : F.valuePow (-γ) * Dp i h ∈ completionIn K := by rw [hγdef]; exact H.semiInvariant i gt hgtΓ h hKh
  obtain ⟨b, hbK, hb⟩ := Metric.mem_closure_iff.mp hw (Real.exp (-(β - γ))) (Real.exp_pos _)
  obtain ⟨y', hy'⟩ : ∃ y', y' = F.valuePow γ * b := ⟨_, rfl⟩
  have hxne := hF.valuePow_ne_zero γ hγ
  have hDh : Dp i h = F.valuePow γ * (F.valuePow (-γ) * Dp i h) := by
    rw [← mul_assoc, xpow_mul_xpow_neg hF hγ, one_mul]
  have hy'K : F.valuePow (-γ) * y' ∈ K := by rw [hy', ← mul_assoc, xpow_neg_mul_xpow_eq_one hF hγ, one_mul]; exact hbK
  have hy'Ka : y' ∈ algClosureInCompletion K := by rw [hy']; exact mul_mem (hF.valuePow_mem γ hγ) (Curves.Local.Derivations.le_relAlgClosure K hbK)

  have hclose : (β : EReal) < addVal (y' - Dp i h) := by
    have e1 : y' - Dp i h = F.valuePow γ * (b - F.valuePow (-γ) * Dp i h) := by
      rw [mul_sub, ← mul_assoc, xpow_mul_xpow_neg hF hγ, one_mul, hy']
    have h1 : ((β - γ : ℝ) : EReal) < addVal (b - F.valuePow (-γ) * Dp i h) := by
      rw [coe_lt_nu_iff', norm_sub_rev, ← dist_eq_norm]; exact hb
    have h2 : addVal (F.valuePow γ) = ((γ : ℝ) : EReal) := by rw [nu_eq_addValReal hxne, hF.addValReal_valuePow γ hγ]
    rw [e1, Curves.Local.ThickTowers.nu_mul', h2, add_comm]
    have := ereal_coe_add_lt_add_of_lt_of_le h1 (le_refl ((γ : ℝ) : EReal))
    rwa [show β - γ + γ = β by ring] at this

  have hH := H.isStandard i
  have hDD : Dp i ∈ Curves.Local.Derivations.boundedDerivations k Ω := hH.splitting_mem_boundedDerivations
  have hDL : ∀ a ∈ frameFieldAlgClosure F, Dp i a ∈ frameFieldAlgClosure F := hH.splitting_mapsTo_baseField
  have hbrh : ((β - e : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) (boundedDifferential (frameFieldAlgClosure F) h) := by
    rw [hO.differentialVal_boundedDifferential_eq_breadth (frameFieldAlgClosure F) hMF.isMember_lower]; exact lt_of_lt_of_le hnu (nu_le_br _ _)
  have key := lieDerivative_res_bound (H.gradedLieOperator i) hH (blockAndLieNextConditions_of_all (τ := τ) hS i) β (boundedDifferential (frameFieldAlgClosure F) h)
    (by
      show (β : EReal) ≤ differentialVal ((withCoeff C (cs i)).level (frameFieldAlgClosure F) m)
        (restrictForm (frameFieldAlgClosure F) ((withCoeff C (cs i)).level (frameFieldAlgClosure F) m) (boundedDifferential (frameFieldAlgClosure F) h))
      rw [level_withCoeff, restrictForm_boundedDifferential hMF.lower_le_upper, hhdef, boundedDifferential_sub', boundedDifferential_eq_zero_of_mem hat, sub_zero]
      exact hv)
    (fun l hl => lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by
      have := heμ l hl; show β - C.μ l / 2 ≤ β - e; linarith)) hbrh)
  have key' : (β : EReal) ≤ differentialVal M (restrictForm (frameFieldAlgClosure F) M (lieDerivative (frameFieldAlgClosure F) (Dp i) (boundedDifferential (frameFieldAlgClosure F) h))) := by
    have := key; rw [level_withCoeff] at this; exact this
  rw [lieDerivative_boundedDifferential hDD hDL, restrictForm_boundedDifferential hMF.lower_le_upper] at key'
  have hsplit : boundedDifferential M y' = boundedDifferential M (Dp i h) + boundedDifferential M (y' - Dp i h) := by
    rw [← boundedDifferential_add']; congr 1; ring
  have h3 : (β : EReal) ≤ differentialVal M (boundedDifferential M (y' - Dp i h)) := by
    rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.isMember_upper]; exact le_trans hclose.le (nu_le_br _ _)
  have hv' : (β : EReal) ≤ differentialVal M (boundedDifferential M y') := by
    rw [hsplit]; exact le_trans (le_min key' h3) (differentialVal_add M _ _)
  obtain ⟨a', ha'M, ha'Kh, ha'⟩ := exists_approx_in_level H hMF hγ hy'K (b := β - e) (by
    rw [← hO.differentialVal_boundedDifferential_eq_breadth M hMF.isMember_upper]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hv')
  exact ⟨y', a', hy'K, hy'Ka, ha'M, ha'Kh, ha', hv', hclose⟩

end

end Foliation.AllRanks.Local.TerminalTower
