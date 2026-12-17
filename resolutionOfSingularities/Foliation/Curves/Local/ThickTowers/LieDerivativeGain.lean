import Foliation.Curves.Local.ThickTowers.CyclicBlocks
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section

theorem boundedDifferential_map_sub (L : IntermediateField k Ω) (x y : Ω) : boundedDifferential L (x - y) = boundedDifferential L x - boundedDifferential L y := by
  ext θ; rw [LinearMap.sub_apply]; exact map_sub (θ : Derivation k Ω Ω) x y

theorem differentialVal_le_differentialVal_restrictForm_of_le {L L' : IntermediateField k Ω} (h : L ≤ L') (ω : BoundedDifferentials L) :
    differentialVal L ω ≤ differentialVal L' (restrictForm L L' ω) := by
  unfold differentialVal
  refine le_iInf₂ fun θ hθ => ?_
  have hθ' : (⟨θ, boundedDerivationsKilling_anti h θ.2⟩ : boundedDerivationsKilling L) ≠ 0 := fun h0 => by
    have h1 : (θ : Derivation k Ω Ω) = 0 := congrArg Subtype.val h0
    exact hθ (Subtype.ext h1)
  refine le_trans (iInf₂_le (⟨θ, boundedDerivationsKilling_anti h θ.2⟩ : boundedDerivationsKilling L) hθ') (le_of_eq ?_)
  rw [restrictForm_apply h]

theorem nu_le_differentialVal_boundedDifferential (L : IntermediateField k Ω) (x : Ω) : addVal x ≤ differentialVal L (boundedDifferential L x) := by
  apply ereal_le_of_forall_coe_le
  intro a ha
  rw [le_differentialVal_iff]
  intro θ _ p hp
  have h1 := le_nu_apply_of_le_phi (le_of_eq hp.symm) x
  show ((a + p : ℝ) : EReal) ≤ addVal ((θ : Derivation k Ω Ω) x)
  calc ((a + p : ℝ) : EReal) = (p : EReal) + (a : EReal) := by rw [EReal.coe_add, add_comm]
    _ ≤ (p : EReal) + addVal x := add_le_add le_rfl ha
    _ ≤ _ := h1

theorem le_differentialVal_finsetSum {L : IntermediateField k Ω} {ι : Type*} (s : Finset ι) (f : ι → BoundedDifferentials L)
    {c : EReal} (h : ∀ i ∈ s, c ≤ differentialVal L (f i)) : c ≤ differentialVal L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, differentialVal_zero]; exact le_top
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact le_trans (le_min (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (differentialVal_add L _ _)

theorem add_le_differentialVal_smul {L : IntermediateField k Ω} {ω : BoundedDifferentials L} {g : Ω} {a c : ℝ}
    (hg : (c : EReal) ≤ addVal g) (h : (a : EReal) ≤ differentialVal L ω) :
    ((c + a : ℝ) : EReal) ≤ differentialVal L (g • ω) := by
  by_cases g0 : g = 0
  · subst g0; rw [zero_smul, differentialVal_zero]; exact le_top
  · have h2 := le_differentialVal_smul g0 h
    rw [nu_eq_neg_log_norm g0, EReal.coe_le_coe_iff] at hg
    have e : addValReal g = -Real.log ‖g‖ := rfl
    exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) h2

theorem sub_le_nu_of_le_nu_add {x b : ℝ} {g : Ω} (h : (x : EReal) ≤ addVal g + (b : EReal)) :
    ((x - b : ℝ) : EReal) ≤ addVal g := by
  by_cases g0 : g = 0
  · rw [g0, nu_zero_eq_top]; exact le_top
  · rw [nu_eq_neg_log_norm g0, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [nu_eq_neg_log_norm g0, EReal.coe_le_coe_iff]; linarith

theorem lieDerivative_zero_of_mem_boundedDerivations {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) : lieDerivative L E 0 = 0 := by
  ext θ; rw [lieDerivative_apply hE hEL]; simp

theorem lieDerivative_finsetSum {L : IntermediateField k Ω} {E : Derivation k Ω Ω} (hE : E ∈ Derivations.boundedDerivations k Ω)
    (hEL : ∀ a ∈ L, E a ∈ L) {ι : Type*} (s : Finset ι) (f : ι → BoundedDifferentials L) :
    lieDerivative L E (∑ i ∈ s, f i) = ∑ i ∈ s, lieDerivative L E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, lieDerivative_zero_of_mem_boundedDerivations hE hEL]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, lieDerivative_add hE hEL, ih]

theorem ereal_coe_le_of_forall_sub_mul_le {x : EReal} {r c e0 : ℝ} (he0 : 0 < e0) (hc : 0 ≤ c)
    (h : ∀ e : ℝ, 0 < e → e ≤ e0 → ((r - c * e : ℝ) : EReal) ≤ x) : (r : EReal) ≤ x := by
  by_contra hx
  rw [not_le] at hx
  obtain ⟨z, hxz, hzr⟩ := EReal.exists_between_coe_real hx
  rw [EReal.coe_lt_coe_iff] at hzr
  have hpos : 0 < (r - z) / (c + 1) := div_pos (by linarith) (by linarith)
  have hepos : 0 < min e0 ((r - z) / (c + 1)) := lt_min he0 hpos
  have h1 := h _ hepos (min_le_left _ _)
  have h2 : min e0 ((r - z) / (c + 1)) * (c + 1) ≤ r - z :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have h3 : c * min e0 ((r - z) / (c + 1)) < r - z := by nlinarith
  have h4 : ((z : ℝ) : EReal) < ((r - c * min e0 ((r - z) / (c + 1)) : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  exact lt_irrefl x (lt_of_lt_of_le hxz (h4.le.trans h1))

theorem cyclicBlockData_lev_succ (C : CyclicBlockData Ω) (L : IntermediateField k Ω) (l : ℕ) :
    C.levelField L (l + 1) = relAlgClosureAdjoin (C.levelField L l) (Set.range (C.block l)) := rfl

theorem cyclicBlockData_lev_mono (C : CyclicBlockData Ω) (L : IntermediateField k Ω) : Monotone (C.levelField L) :=
  monotone_nat_of_le_succ fun l => by rw [cyclicBlockData_lev_succ]; exact le_relAlgClosureAdjoin _ _

theorem cyclicBlockData_y_mem_lev_succ (C : CyclicBlockData Ω) (L : IntermediateField k Ω) {l t : ℕ} (ht : t < C.length l) :
    C.elem l t ∈ C.levelField L (l + 1) := by
  rw [cyclicBlockData_lev_succ]; exact subset_relAlgClosureAdjoin _ _ ⟨⟨t, ht⟩, rfl⟩

end

open ThickTowers

variable {K : IntermediateField k Ω}

theorem sH_add_of_le_phi (F : MonomialFrame K) (S : CyclicBlockSetting K) : CyclicLieEstimateStableUnderSplittingChange F S := by
  intro hS C m hSj β hβ hφβ l hl t ht ω hmod hv
  beta_reduce at hv ⊢
  obtain ⟨_, hH⟩ := hSj
  have hD : S.splitDerivation ∈ Derivations.boundedDerivations k Ω := hS.splitDerivation_mem_boundedDerivations
  have hDL := hS.splitDerivation_mapsTo_tieField
  have hβL : ∀ x ∈ S.tieField, β x ∈ S.tieField := fun x hx => by rw [hβ.2 x hx]; exact zero_mem _
  have hM : S.tieField ≤ C.levelField S.tieField l := cyclicBlockData_lev_mono C S.tieField (Nat.zero_le l)
  have hv1 : ((C.breadth S.φ' l t - C.ε l : ℝ) : EReal) < differentialVal S.tieField ω :=
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [min_le_left (C.ε l) (S.μ0 / 2)])) hv
  have hv2 : ((C.breadth S.φ' l t - S.μ0 / 2 : ℝ) : EReal) ≤ differentialVal S.tieField ω :=
    le_trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_right (C.ε l) (S.μ0 / 2)])) hv.le
  have h1 := hH l hl t ht ω hmod hv1
  have h2 := le_trans (le_differentialVal_lieDerivative hβ.1 hβL hv2 hφβ) (differentialVal_le_differentialVal_restrictForm_of_le hM _)
  rw [lieDerivative_add_derivation hD hDL hβ.1 hβL, map_add, add_sub_right_comm]
  refine le_trans (le_min ?_ ?_) (differentialVal_add _ _ _)
  · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_left (C.μ l) (S.μ0 / 2)])) h1
  · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_right (C.μ l) (S.μ0 / 2)])) h2

theorem add_le_differentialVal_restrictForm_lieDerivative (F : MonomialFrame K) (S : CyclicBlockSetting K) : LieBoundOnLevelDifferentials F S := by
  intro hS C m hSj δ hδ a ha
  classical
  obtain ⟨hB, hH⟩ := hSj
  have hD : S.splitDerivation ∈ Derivations.boundedDerivations k Ω := hS.splitDerivation_mem_boundedDerivations
  have hDL : ∀ x ∈ S.tieField, S.splitDerivation x ∈ S.tieField := hS.splitDerivation_mapsTo_tieField
  have hF : F.IsMonomialFrame := hS.std.2
  have L_le : ∀ l, S.tieField ≤ C.levelField S.tieField l := fun l => cyclicBlockData_lev_mono C S.tieField (Nat.zero_le l)
  have L0_le : frameFieldAlgClosure F ≤ S.tieField := by
    obtain ⟨T, _, _, hTJ, _⟩ := hS.tieField_isTowerTop
    rw [← hTJ]; exact T.L_mono F (Nat.zero_le T.numBlocks)
  have next_mem : ∀ l, l < m → ∀ t, t < C.length l → C.cyclicSuccessor F S.φ' l t ∈ C.levelField S.tieField (l + 1) := by
    intro l hl t ht
    unfold CyclicBlockData.cyclicSuccessor
    split_ifs with h1
    · exact cyclicBlockData_y_mem_lev_succ C S.tieField h1
    · refine sum_mem fun s hs => ?_
      have hs' := Finset.mem_range.mp hs
      obtain ⟨hcK, hcG⟩ := (hB l hl).2.2.2.2.2.1 ⟨s, hs'⟩
      by_cases hc0 : C.coeff l s = 0
      · rw [hc0, zero_mul, zero_mul]; exact zero_mem _
      · have hγ := hcG hc0
        refine mul_mem (mul_mem ?_ ?_) (cyclicBlockData_y_mem_lev_succ C S.tieField hs')
        · exact L_le (l + 1) (L0_le (residueCoordAlgClosure_le_frameFieldAlgClosure hcK))
        · exact L_le (l + 1) (L0_le (xpow_mem_frameFieldAlgClosure hF hγ))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have h0 : δ = 0 := by
      have h' : δ ∈ spanDifferentials S.tieField S.tieField := hδ
      rw [spanDifferentials_self_eq_bot] at h'; exact (Submodule.mem_bot Ω).mp h'
    rw [h0, lieDerivative_zero_of_mem_boundedDerivations hD hDL, map_zero, differentialVal_zero]; exact le_top

  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  obtain ⟨l0, hl0, hμ0⟩ := Finset.exists_mem_eq_inf' hne C.μ
  obtain ⟨l1, hl1, hε1⟩ := Finset.exists_mem_eq_inf' hne C.ε
  have μs_le : ∀ l, l < m → C.μ l0 ≤ C.μ l := fun l hl => by
    rw [← hμ0]; exact Finset.inf'_le _ (Finset.mem_range.mpr hl)
  have e0_le : ∀ l, l < m → C.ε l1 ≤ C.ε l := fun l hl => by
    rw [← hε1]; exact Finset.inf'_le _ (Finset.mem_range.mpr hl)
  have e0_pos : 0 < C.ε l1 := (hB l1 (Finset.mem_range.mp hl1)).2.2.2.2.2.2.2
  have hmu : C.muMin m = ((C.μ l0 : ℝ) : EReal) :=
    by
    unfold CyclicBlockData.muMin
    exact le_antisymm (le_trans (iInf_le _ l0) (iInf_le _ (Finset.mem_range.mp hl0)))
      (le_iInf₂ fun l hl => EReal.coe_le_coe_iff.mpr (μs_le l hl))
  rw [hmu, ← EReal.coe_add, ← EReal.coe_add]
  refine ereal_coe_le_of_forall_sub_mul_le (c := (m : ℝ)) e0_pos (Nat.cast_nonneg m) fun e he he' => ?_

  obtain ⟨I, memI⟩ : ∃ I : Finset (ℕ × ℕ), ∀ p, p ∈ I ↔ p.1 < m ∧ p.2 < C.length p.1 := by
    refine ⟨((Finset.range m) ×ˢ (Finset.range (∑ l ∈ Finset.range m, C.length l))).filter
      (fun p => p.2 < C.length p.1), fun p => ?_⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, lt_of_lt_of_le h3 ?_⟩, h3⟩
      exact Finset.single_le_sum (f := C.length) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h1)
  have hA : ∀ p ∈ I, ∃ x, x ∈ C.levelField S.tieField p.1 ∧
      ((C.breadth S.φ' p.1 p.2 - e : ℝ) : EReal) < addVal (C.elem p.1 p.2 - x) := by
    intro p hp
    obtain ⟨h1, h2⟩ := (memI p).mp hp
    have hbr : breadth (C.levelField S.tieField p.1) (C.elem p.1 p.2) = ((C.breadth S.φ' p.1 p.2 : ℝ) : EReal) :=
      (hB p.1 h1).2.2.1 ⟨p.2, h2⟩
    have hlt : ((C.breadth S.φ' p.1 p.2 - e : ℝ) : EReal) < breadth (C.levelField S.tieField p.1) (C.elem p.1 p.2) := by
      rw [hbr]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    unfold breadth at hlt
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp hlt
    exact ⟨x, x.2, hx⟩
  choose! A hAM hAnu using hA
  obtain ⟨ω, hω⟩ : ∃ ω : ℕ × ℕ → BoundedDifferentials S.tieField, ∀ p, ω p = boundedDifferential S.tieField (C.elem p.1 p.2 - A p) :=
    ⟨_, fun p => rfl⟩

  have ω_v : ∀ p ∈ I, ((C.breadth S.φ' p.1 p.2 - e : ℝ) : EReal) < differentialVal S.tieField (ω p) := fun p hp => by
    rw [hω]; exact lt_of_lt_of_le (hAnu p hp) (nu_le_differentialVal_boundedDifferential S.tieField _)
  have ω_res_lt : ∀ p ∈ I, ∀ l, p.1 < l → restrictForm S.tieField (C.levelField S.tieField l) (ω p) = 0 := by
    intro p hp l hl
    obtain ⟨_, h2⟩ := (memI p).mp hp
    rw [hω, restrictForm_boundedDifferential (L_le l)]
    apply boundedDifferential_eq_zero_of_mem
    exact sub_mem (cyclicBlockData_lev_mono C S.tieField hl (cyclicBlockData_y_mem_lev_succ C S.tieField h2)) (cyclicBlockData_lev_mono C S.tieField hl.le (hAM p hp))
  have ω_res_eq : ∀ p ∈ I, restrictForm S.tieField (C.levelField S.tieField p.1) (ω p) = boundedDifferential (C.levelField S.tieField p.1) (C.elem p.1 p.2) := by
    intro p hp
    rw [hω, restrictForm_boundedDifferential (L_le _), boundedDifferential_map_sub, boundedDifferential_eq_zero_of_mem (hAM p hp), sub_zero]
  have ω_mod : ∀ p ∈ I, ω p - boundedDifferential S.tieField (C.elem p.1 p.2) ∈ spanDifferentials S.tieField (C.levelField S.tieField p.1) := by
    intro p hp
    rw [hω, boundedDifferential_map_sub, sub_sub_cancel_left]
    exact neg_mem (Submodule.subset_span ⟨A p, hAM p hp, rfl⟩)

  have hspan : ∀ l, l ≤ m → spanDifferentials S.tieField (C.levelField S.tieField l) ≤
      Submodule.span Ω (ω '' ↑(I.filter (fun p => p.1 < l))) := by
    intro l
    induction l with
    | zero =>
      intro _
      have e0 : spanDifferentials S.tieField (C.levelField S.tieField 0) = ⊥ := spanDifferentials_self_eq_bot S.tieField
      rw [e0]; exact bot_le
    | succ l ih =>
      intro hl
      have ih' := ih (Nat.le_of_succ_le hl)
      have hW : Submodule.span Ω (ω '' ↑(I.filter (fun p => p.1 < l))) ≤
          Submodule.span Ω (ω '' ↑(I.filter (fun p => p.1 < l + 1))) := by
        apply Submodule.span_mono
        apply Set.image_mono
        intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, by omega⟩
      unfold spanDifferentials
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hS.omegaFacts.boundedDifferential_mem_span_of_mem_relAlgClosureAdjoin S.tieField (C.levelField S.tieField l) (Set.range (C.block l)) x hx
      refine (Submodule.span_le.mpr ?_) h1
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with hz | ⟨t, rfl⟩
      · exact hW (ih' (Submodule.subset_span ⟨z, hz, rfl⟩))
      · have hp : (l, (t : ℕ)) ∈ I := (memI _).mpr ⟨hl, t.2⟩
        have e1 : boundedDifferential S.tieField (C.block l t) = ω (l, t) - (ω (l, t) - boundedDifferential S.tieField (C.elem l t)) := by
          rw [sub_sub_cancel]; rfl
        rw [e1]
        have hm : ω (l, (t : ℕ)) - boundedDifferential S.tieField (C.elem l t) ∈ spanDifferentials S.tieField (C.levelField S.tieField l) := ω_mod (l, (t : ℕ)) hp
        refine sub_mem (Submodule.subset_span ⟨(l, t), ?_, rfl⟩) (hW (ih' hm))
        rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨hp, Nat.lt_succ_self l⟩
  have hfilt_m : I.filter (fun p => p.1 < m) = I :=
    Finset.filter_true_of_mem fun p hp => ((memI p).mp hp).1
  have hδ' := hspan m le_rfl hδ
  rw [hfilt_m, Finsupp.mem_span_image_iff_linearCombination] at hδ'
  obtain ⟨c, hc, hcδ⟩ := hδ'
  rw [Finsupp.linearCombination_apply] at hcδ
  have hsup : c.support ⊆ I := Finset.coe_subset.mp ((Finsupp.mem_supported Ω c).mp hc)
  have hδI : δ = ∑ p ∈ I, c p • ω p := by
    rw [← hcδ]
    exact Finsupp.sum_of_support_subset c hsup (fun i a => a • ω i) (fun p _ => zero_smul _ _)

  have hsplit : ∀ l, ∑ p ∈ I.filter (fun p => p.1 < l + 1), c p • ω p =
      ∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p + ∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p := by
    intro l
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 l with h | h | h
    · rw [if_pos (by omega), if_pos h, if_neg (by omega), add_zero]
    · rw [if_pos (by omega), if_neg (by omega), if_pos h, zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
  have hblk : ∀ l, l < m → I.filter (fun p => p.1 = l) =
      (Finset.range (C.length l)).image (fun t => (l, t)) := by
    intro l hl
    ext p
    rw [Finset.mem_filter, Finset.mem_image, memI]
    constructor
    · rintro ⟨⟨_, ht⟩, hpl⟩
      exact ⟨p.2, Finset.mem_range.mpr (hpl ▸ ht), by rw [← hpl]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨hl, Finset.mem_range.mp ht⟩, rfl⟩
  have level : ∀ l, l < m → ∀ r : ℝ,
      (r : EReal) ≤ differentialVal S.tieField (∑ p ∈ I.filter (fun p => p.1 < l + 1), c p • ω p) →
      (∀ t, t < C.length l → (r : EReal) ≤ addVal (c (l, t)) + ((C.breadth S.φ' l t : ℝ) : EReal)) ∧
      ((r - e : ℝ) : EReal) ≤ differentialVal S.tieField (∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p) := by
    intro l hl r hr
    rw [hsplit l] at hr
    have hres0 : restrictForm S.tieField (C.levelField S.tieField l) (∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [map_smul, ω_res_lt p hp.1 l hp.2, smul_zero]
    have hres1 : restrictForm S.tieField (C.levelField S.tieField l) (∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p) =
        ∑ t : Fin (C.length l), c (l, t) • boundedDifferential (C.levelField S.tieField l) (C.elem l t) := by
      rw [hblk l hl, Finset.sum_image (fun t _ t' _ h => (Prod.mk.inj h).2), map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun t ht => ?_)
        (Finset.sum_range (fun t => c (l, t) • boundedDifferential (C.levelField S.tieField l) (C.elem l t)))
      rw [map_smul, ω_res_eq (l, t) ((memI _).mpr ⟨hl, Finset.mem_range.mp ht⟩)]
    have hres2 : restrictForm S.tieField (C.levelField S.tieField l) (∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p +
        ∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p) =
        ∑ t : Fin (C.length l), c (l, t) • boundedDifferential (C.levelField S.tieField l) (C.elem l t) := by
      rw [map_add, hres0, zero_add, hres1]
    have hres : (r : EReal) ≤ differentialVal (C.levelField S.tieField l) (∑ t : Fin (C.length l), c (l, t) • boundedDifferential (C.levelField S.tieField l) (C.elem l t)) := by
      rw [← hres2]; exact le_trans hr (differentialVal_le_differentialVal_restrictForm_of_le (L_le l) _)
    rw [(hB l hl).2.2.2.1 (fun t => c (l, t))] at hres
    have hcoef : ∀ t, t < C.length l → (r : EReal) ≤ addVal (c (l, t)) + ((C.breadth S.φ' l t : ℝ) : EReal) := by
      intro t ht
      have h1 : (r : EReal) ≤ addVal (c (l, t)) + differentialVal (C.levelField S.tieField l) (boundedDifferential (C.levelField S.tieField l) (C.elem l t)) :=
        le_trans hres (iInf_le (fun t : Fin (C.length l) =>
          addVal (c (l, (t : ℕ))) + differentialVal (C.levelField S.tieField l) (boundedDifferential (C.levelField S.tieField l) (C.elem l t))) ⟨t, ht⟩)
      have h2 : differentialVal (C.levelField S.tieField l) (boundedDifferential (C.levelField S.tieField l) (C.elem l t)) = ((C.breadth S.φ' l t : ℝ) : EReal) :=
        (hB l hl).2.2.2.2.1 ⟨t, ht⟩
      rw [h2] at h1; exact h1
    refine ⟨hcoef, ?_⟩
    have e1 : ∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p =
        (∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p +
          ∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p) -
          ∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p := by abel
    rw [e1]
    refine le_trans (le_min ?_ ?_) (differentialVal_sub S.tieField _ _)
    · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hr
    · apply le_differentialVal_finsetSum
      rintro ⟨x, t⟩ hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hp1, hp2⟩ := hp
      dsimp only at hp2
      subst hp2
      obtain ⟨_, h2⟩ := (memI _).mp hp1
      have hc1 := sub_le_nu_of_le_nu_add (hcoef t h2)
      have hw := add_le_differentialVal_smul hc1 (ω_v _ hp1).le
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hw
      dsimp only; linarith
  have hdesc : ∀ n : ℕ, n ≤ m → ((a - n * e : ℝ) : EReal) ≤
      differentialVal S.tieField (∑ p ∈ I.filter (fun p => p.1 < m - n), c p • ω p) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, sub_zero, Nat.sub_zero, hfilt_m, ← hδI]; exact ha
    | succ n ih =>
      intro hn
      have h1 := ih (Nat.le_of_succ_le hn)
      have hl : m - (n + 1) < m := by omega
      rw [show m - n = (m - (n + 1)) + 1 by omega] at h1
      have h2 := (level (m - (n + 1)) hl _ h1).2
      have e2 : a - ((n + 1 : ℕ) : ℝ) * e = a - n * e - e := by push_cast; ring
      rw [e2]; exact h2
  have hcoefI : ∀ p ∈ I, ((a - ((m - 1 - p.1 : ℕ) : ℝ) * e : ℝ) : EReal) ≤
      addVal (c p) + ((C.breadth S.φ' p.1 p.2 : ℝ) : EReal) := by
    intro p hp
    obtain ⟨h1, h2⟩ := (memI p).mp hp
    have h3 := hdesc (m - 1 - p.1) (by omega)
    rw [show m - (m - 1 - p.1) = p.1 + 1 by omega] at h3
    exact (level p.1 h1 _ h3).1 p.2 h2

  have hfin : restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation δ) = ∑ p ∈ I, c p •
      restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation (ω p) - boundedDifferential S.tieField (C.cyclicSuccessor F S.φ' p.1 p.2)) := by
    rw [hδI, lieDerivative_finsetSum hD hDL, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := (memI p).mp hp
    rw [lieDerivative_smul hD hDL, map_add, map_smul, map_smul, ω_res_lt p hp m h1, smul_zero, zero_add,
      map_sub (restrictForm S.tieField (C.levelField S.tieField m)), restrictForm_boundedDifferential (L_le m),
      boundedDifferential_eq_zero_of_mem (cyclicBlockData_lev_mono C S.tieField h1 (next_mem p.1 h1 p.2 h2)), sub_zero]

  rw [hfin]
  apply le_differentialVal_finsetSum
  intro p hp
  obtain ⟨h1, h2⟩ := (memI p).mp hp
  have hHp := hH p.1 h1 p.2 h2 (ω p) (ω_mod p hp)
    (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [e0_le p.1 h1])) (ω_v p hp))
  have hHm : ((C.breadth S.φ' p.1 p.2 + S.φ' + C.μ p.1 : ℝ) : EReal) ≤ differentialVal (C.levelField S.tieField m)
      (restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation (ω p) - boundedDifferential S.tieField (C.cyclicSuccessor F S.φ' p.1 p.2))) := by
    have e3 : restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation (ω p) - boundedDifferential S.tieField (C.cyclicSuccessor F S.φ' p.1 p.2)) =
        restrictForm (C.levelField S.tieField p.1) (C.levelField S.tieField m) (restrictForm S.tieField (C.levelField S.tieField p.1) (lieDerivative S.tieField S.splitDerivation (ω p)) -
          boundedDifferential (C.levelField S.tieField p.1) (C.cyclicSuccessor F S.φ' p.1 p.2)) := by
      rw [map_sub, map_sub, restrictForm_restrictForm (L_le p.1) (cyclicBlockData_lev_mono C S.tieField h1.le), restrictForm_boundedDifferential (L_le m),
        restrictForm_boundedDifferential (cyclicBlockData_lev_mono C S.tieField h1.le)]
    rw [e3]; exact le_trans hHp (differentialVal_le_differentialVal_restrictForm_of_le (cyclicBlockData_lev_mono C S.tieField h1.le) _)
  have hc' := sub_le_nu_of_le_nu_add (hcoefI p hp)
  have hw := add_le_differentialVal_smul hc' hHm
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hw
  have hn : ((m - 1 - p.1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  have hne' : ((m - 1 - p.1 : ℕ) : ℝ) * e ≤ m * e := mul_le_mul_of_nonneg_right hn he.le
  linarith [μs_le p.1 h1]

end

end Foliation.Curves.Local.ThickTowers
