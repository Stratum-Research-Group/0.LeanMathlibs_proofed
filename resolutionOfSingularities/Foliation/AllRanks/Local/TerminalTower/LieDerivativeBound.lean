import Foliation.AllRanks.Local.TerminalTower.CyclicBlockStatements
import Foliation.Curves.Local.ThickTowers.LieDerivativeGain

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section

theorem level_succ (C : CyclicBlockData Ω) (L : IntermediateField k Ω) (l : ℕ) :
    C.level L (l + 1) = relAlgClosureAdjoin (C.level L l) (Set.range (C.blockFamily l)) := rfl

theorem level_mono (C : CyclicBlockData Ω) (L : IntermediateField k Ω) : Monotone (C.level L) :=
  monotone_nat_of_le_succ fun l => by rw [level_succ]; exact le_relAlgClosureAdjoin _ _

theorem elem_mem_level_succ (C : CyclicBlockData Ω) (L : IntermediateField k Ω) {l t : ℕ} (ht : t < C.blockSize l) :
    C.elem l t ∈ C.level L (l + 1) := by
  rw [level_succ]; exact subset_relAlgClosureAdjoin _ _ ⟨⟨t, ht⟩, rfl⟩

end

variable {K : IntermediateField k Ω}

theorem lieNextBoundPerturbation (F : MonomialFrame K) (S : SplittingDatum K) : LieNextBoundPerturbation F S := by
  intro hS C m hSj β hβ hφβ l hl t ht ω hmod hv
  beta_reduce at hv ⊢
  obtain ⟨_, hH⟩ := hSj
  have hD : S.splitting ∈ Curves.Local.Derivations.boundedDerivations k Ω := hS.splitting_mem_boundedDerivations
  have hDL := hS.splitting_mapsTo_baseField
  have hβL : ∀ x ∈ S.baseField, β x ∈ S.baseField := fun x hx => by rw [hβ.2 x hx]; exact zero_mem _
  have hM : S.baseField ≤ C.level S.baseField l := level_mono C S.baseField (Nat.zero_le l)
  have hv1 : ((C.β l - C.ε l : ℝ) : EReal) < differentialVal S.baseField ω :=
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [min_le_left (C.ε l) (S.μ0 / 2)])) hv
  have hv2 : ((C.β l - S.μ0 / 2 : ℝ) : EReal) ≤ differentialVal S.baseField ω :=
    le_trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_right (C.ε l) (S.μ0 / 2)])) hv.le
  have h1 := hH l hl t ht ω hmod hv1
  have h2 := le_trans (le_differentialVal_lieDerivative hβ.1 hβL hv2 hφβ) (differentialVal_le_differentialVal_restrictForm_of_le hM _)
  rw [lieDerivative_add_derivation hD hDL hβ.1 hβL, map_add, add_sub_right_comm]
  refine le_trans (le_min ?_ ?_) (differentialVal_add _ _ _)
  · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_left (C.μ l) (S.μ0 / 2)])) h1
  · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith [min_le_right (C.μ l) (S.μ0 / 2)])) h2

theorem lieDerivativeResBound (F : MonomialFrame K) (S : SplittingDatum K) : LieDerivativeResBound F S := by
  intro hS C m hSj δ hδ a ha
  classical
  obtain ⟨hB, hH⟩ := hSj
  have hD : S.splitting ∈ Curves.Local.Derivations.boundedDerivations k Ω := hS.splitting_mem_boundedDerivations
  have hDL : ∀ x ∈ S.baseField, S.splitting x ∈ S.baseField := hS.splitting_mapsTo_baseField
  have L_le : ∀ l, S.baseField ≤ C.level S.baseField l := fun l => level_mono C S.baseField (Nat.zero_le l)
  have L0_le : frameFieldAlgClosure F ≤ S.baseField := by
    obtain ⟨T, _, _, hTJ⟩ := hS.exists_thick_tower
    rw [← hTJ]; exact T.L_mono F (Nat.zero_le T.numBlocks)
  have next_mem : ∀ l, l < m → ∀ t, t < C.blockSize l → C.nextComb l t ∈ C.level S.baseField (l + 1) := by
    intro l hl t _
    unfold CyclicBlockData.nextComb
    refine sum_mem fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    exact mul_mem (L_le (l + 1) (L0_le (residueCoordAlgClosure_le_frameFieldAlgClosure ((hB l hl).2.2.2.2.1 t s))))
      (elem_mem_level_succ C S.baseField hs')
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have h0 : δ = 0 := by
      have h' : δ ∈ spanDifferentials S.baseField S.baseField := hδ
      rw [spanDifferentials_self_eq_bot] at h'; exact (Submodule.mem_bot Ω).mp h'
    rw [h0, lieDerivative_zero_of_mem_boundedDerivations hD hDL, map_zero, Curves.Local.ThickTowers.differentialVal_zero]; exact le_top

  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  obtain ⟨l0, hl0, hμ0⟩ := Finset.exists_mem_eq_inf' hne C.μ
  obtain ⟨l1, hl1, hε1⟩ := Finset.exists_mem_eq_inf' hne C.ε
  have μs_le : ∀ l, l < m → C.μ l0 ≤ C.μ l := fun l hl => by
    rw [← hμ0]; exact Finset.inf'_le _ (Finset.mem_range.mpr hl)
  have e0_le : ∀ l, l < m → C.ε l1 ≤ C.ε l := fun l hl => by
    rw [← hε1]; exact Finset.inf'_le _ (Finset.mem_range.mpr hl)
  have e0_pos : 0 < C.ε l1 := (hB l1 (Finset.mem_range.mp hl1)).2.2.2.2.2.2
  have hmu : C.infMu m = ((C.μ l0 : ℝ) : EReal) :=
    by
    unfold CyclicBlockData.infMu
    exact le_antisymm (le_trans (iInf_le _ l0) (iInf_le _ (Finset.mem_range.mp hl0)))
      (le_iInf₂ fun l hl => EReal.coe_le_coe_iff.mpr (μs_le l hl))
  rw [hmu, ← EReal.coe_add]
  refine ereal_coe_le_of_forall_sub_mul_le (c := (m : ℝ)) e0_pos (Nat.cast_nonneg m) fun e he he' => ?_

  obtain ⟨I, memI⟩ : ∃ I : Finset (ℕ × ℕ), ∀ p, p ∈ I ↔ p.1 < m ∧ p.2 < C.blockSize p.1 := by
    refine ⟨((Finset.range m) ×ˢ (Finset.range (∑ l ∈ Finset.range m, C.blockSize l))).filter
      (fun p => p.2 < C.blockSize p.1), fun p => ?_⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, lt_of_lt_of_le h3 ?_⟩, h3⟩
      exact Finset.single_le_sum (f := C.blockSize) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h1)
  have hA : ∀ p ∈ I, ∃ x, x ∈ C.level S.baseField p.1 ∧
      ((C.β p.1 - e : ℝ) : EReal) < addVal (C.elem p.1 p.2 - x) := by
    intro p hp
    obtain ⟨h1, h2⟩ := (memI p).mp hp
    have hbr : breadth (C.level S.baseField p.1) (C.elem p.1 p.2) = ((C.β p.1 : ℝ) : EReal) :=
      (hB p.1 h1).2.1 ⟨p.2, h2⟩
    have hlt : ((C.β p.1 - e : ℝ) : EReal) < breadth (C.level S.baseField p.1) (C.elem p.1 p.2) := by
      rw [hbr]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    unfold breadth at hlt
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp hlt
    exact ⟨x, x.2, hx⟩
  choose! A hAM hAnu using hA
  obtain ⟨ω, hω⟩ : ∃ ω : ℕ × ℕ → BoundedDifferentials S.baseField, ∀ p, ω p = boundedDifferential S.baseField (C.elem p.1 p.2 - A p) :=
    ⟨_, fun p => rfl⟩

  have ω_v : ∀ p ∈ I, ((C.β p.1 - e : ℝ) : EReal) < differentialVal S.baseField (ω p) := fun p hp => by
    rw [hω]; exact lt_of_lt_of_le (hAnu p hp) (nu_le_differentialVal_boundedDifferential S.baseField _)
  have ω_res_lt : ∀ p ∈ I, ∀ l, p.1 < l → restrictForm S.baseField (C.level S.baseField l) (ω p) = 0 := by
    intro p hp l hl
    obtain ⟨_, h2⟩ := (memI p).mp hp
    rw [hω, restrictForm_boundedDifferential (L_le l)]
    apply boundedDifferential_eq_zero_of_mem
    exact sub_mem (level_mono C S.baseField hl (elem_mem_level_succ C S.baseField h2)) (level_mono C S.baseField hl.le (hAM p hp))
  have ω_res_eq : ∀ p ∈ I, restrictForm S.baseField (C.level S.baseField p.1) (ω p) = boundedDifferential (C.level S.baseField p.1) (C.elem p.1 p.2) := by
    intro p hp
    rw [hω, restrictForm_boundedDifferential (L_le _), boundedDifferential_map_sub, boundedDifferential_eq_zero_of_mem (hAM p hp), sub_zero]
  have ω_mod : ∀ p ∈ I, ω p - boundedDifferential S.baseField (C.elem p.1 p.2) ∈ spanDifferentials S.baseField (C.level S.baseField p.1) := by
    intro p hp
    rw [hω, boundedDifferential_map_sub, sub_sub_cancel_left]
    exact neg_mem (Submodule.subset_span ⟨A p, hAM p hp, rfl⟩)

  have hspan : ∀ l, l ≤ m → spanDifferentials S.baseField (C.level S.baseField l) ≤
      Submodule.span Ω (ω '' ↑(I.filter (fun p => p.1 < l))) := by
    intro l
    induction l with
    | zero =>
      intro _
      have e0 : spanDifferentials S.baseField (C.level S.baseField 0) = ⊥ := spanDifferentials_self_eq_bot S.baseField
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
      have h1 := hS.omegaFacts.boundedDifferential_mem_span_of_mem_relAlgClosureAdjoin S.baseField (C.level S.baseField l) (Set.range (C.blockFamily l)) x hx
      refine (Submodule.span_le.mpr ?_) h1
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with hz | ⟨t, rfl⟩
      · exact hW (ih' (Submodule.subset_span ⟨z, hz, rfl⟩))
      · have hp : (l, (t : ℕ)) ∈ I := (memI _).mpr ⟨hl, t.2⟩
        have e1 : boundedDifferential S.baseField (C.blockFamily l t) = ω (l, t) - (ω (l, t) - boundedDifferential S.baseField (C.elem l t)) := by
          rw [sub_sub_cancel]; rfl
        rw [e1]
        have hm : ω (l, (t : ℕ)) - boundedDifferential S.baseField (C.elem l t) ∈ spanDifferentials S.baseField (C.level S.baseField l) := ω_mod (l, (t : ℕ)) hp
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
      (Finset.range (C.blockSize l)).image (fun t => (l, t)) := by
    intro l hl
    ext p
    rw [Finset.mem_filter, Finset.mem_image, memI]
    constructor
    · rintro ⟨⟨_, ht⟩, hpl⟩
      exact ⟨p.2, Finset.mem_range.mpr (hpl ▸ ht), by rw [← hpl]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨hl, Finset.mem_range.mp ht⟩, rfl⟩
  have level : ∀ l, l < m → ∀ r : ℝ,
      (r : EReal) ≤ differentialVal S.baseField (∑ p ∈ I.filter (fun p => p.1 < l + 1), c p • ω p) →
      (∀ t, t < C.blockSize l → (r : EReal) ≤ addVal (c (l, t)) + ((C.β l : ℝ) : EReal)) ∧
      ((r - e : ℝ) : EReal) ≤ differentialVal S.baseField (∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p) := by
    intro l hl r hr
    rw [hsplit l] at hr
    have hres0 : restrictForm S.baseField (C.level S.baseField l) (∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [map_smul, ω_res_lt p hp.1 l hp.2, smul_zero]
    have hres1 : restrictForm S.baseField (C.level S.baseField l) (∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p) =
        ∑ t : Fin (C.blockSize l), c (l, t) • boundedDifferential (C.level S.baseField l) (C.elem l t) := by
      rw [hblk l hl, Finset.sum_image (fun t _ t' _ h => (Prod.mk.inj h).2), map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun t ht => ?_)
        (Finset.sum_range (fun t => c (l, t) • boundedDifferential (C.level S.baseField l) (C.elem l t)))
      rw [map_smul, ω_res_eq (l, t) ((memI _).mpr ⟨hl, Finset.mem_range.mp ht⟩)]
    have hres2 : restrictForm S.baseField (C.level S.baseField l) (∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p +
        ∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p) =
        ∑ t : Fin (C.blockSize l), c (l, t) • boundedDifferential (C.level S.baseField l) (C.elem l t) := by
      rw [map_add, hres0, zero_add, hres1]
    have hres : (r : EReal) ≤ differentialVal (C.level S.baseField l) (∑ t : Fin (C.blockSize l), c (l, t) • boundedDifferential (C.level S.baseField l) (C.elem l t)) := by
      rw [← hres2]; exact le_trans hr (differentialVal_le_differentialVal_restrictForm_of_le (L_le l) _)
    rw [(hB l hl).2.2.1 (fun t => c (l, t))] at hres
    have hcoef : ∀ t, t < C.blockSize l → (r : EReal) ≤ addVal (c (l, t)) + ((C.β l : ℝ) : EReal) := by
      intro t ht
      have h1 : (r : EReal) ≤ addVal (c (l, t)) + differentialVal (C.level S.baseField l) (boundedDifferential (C.level S.baseField l) (C.elem l t)) :=
        le_trans hres (iInf_le (fun t : Fin (C.blockSize l) =>
          addVal (c (l, (t : ℕ))) + differentialVal (C.level S.baseField l) (boundedDifferential (C.level S.baseField l) (C.elem l t))) ⟨t, ht⟩)
      have h2 : differentialVal (C.level S.baseField l) (boundedDifferential (C.level S.baseField l) (C.elem l t)) = ((C.β l : ℝ) : EReal) :=
        (hB l hl).2.2.2.1 ⟨t, ht⟩
      rw [h2] at h1; exact h1
    refine ⟨hcoef, ?_⟩
    have e1 : ∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p =
        (∑ p ∈ I.filter (fun p => p.1 < l), c p • ω p +
          ∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p) -
          ∑ p ∈ I.filter (fun p => p.1 = l), c p • ω p := by abel
    rw [e1]
    refine le_trans (le_min ?_ ?_) (differentialVal_sub S.baseField _ _)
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
      differentialVal S.baseField (∑ p ∈ I.filter (fun p => p.1 < m - n), c p • ω p) := by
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
      addVal (c p) + ((C.β p.1 : ℝ) : EReal) := by
    intro p hp
    obtain ⟨h1, h2⟩ := (memI p).mp hp
    have h3 := hdesc (m - 1 - p.1) (by omega)
    rw [show m - (m - 1 - p.1) = p.1 + 1 by omega] at h3
    exact (level p.1 h1 _ h3).1 p.2 h2

  have hfin : restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting δ) = ∑ p ∈ I, c p •
      restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting (ω p) - boundedDifferential S.baseField (C.nextComb p.1 p.2)) := by
    rw [hδI, lieDerivative_finsetSum hD hDL, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := (memI p).mp hp
    rw [lieDerivative_smul hD hDL, map_add, map_smul, map_smul, ω_res_lt p hp m h1, smul_zero, zero_add,
      map_sub (restrictForm S.baseField (C.level S.baseField m)), restrictForm_boundedDifferential (L_le m),
      boundedDifferential_eq_zero_of_mem (level_mono C S.baseField h1 (next_mem p.1 h1 p.2 h2)), sub_zero]

  rw [hfin]
  apply le_differentialVal_finsetSum
  intro p hp
  obtain ⟨h1, h2⟩ := (memI p).mp hp
  have hHp := hH p.1 h1 p.2 h2 (ω p) (ω_mod p hp)
    (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [e0_le p.1 h1])) (ω_v p hp))
  have hHm : ((C.β p.1 + C.μ p.1 : ℝ) : EReal) ≤ differentialVal (C.level S.baseField m)
      (restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting (ω p) - boundedDifferential S.baseField (C.nextComb p.1 p.2))) := by
    have e3 : restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting (ω p) - boundedDifferential S.baseField (C.nextComb p.1 p.2)) =
        restrictForm (C.level S.baseField p.1) (C.level S.baseField m) (restrictForm S.baseField (C.level S.baseField p.1) (lieDerivative S.baseField S.splitting (ω p)) -
          boundedDifferential (C.level S.baseField p.1) (C.nextComb p.1 p.2)) := by
      rw [map_sub, map_sub, restrictForm_restrictForm (L_le p.1) (level_mono C S.baseField h1.le), restrictForm_boundedDifferential (L_le m),
        restrictForm_boundedDifferential (level_mono C S.baseField h1.le)]
    rw [e3]; exact le_trans hHp (differentialVal_le_differentialVal_restrictForm_of_le (level_mono C S.baseField h1.le) _)
  have hc' := sub_le_nu_of_le_nu_add (hcoefI p hp)
  have hw := add_le_differentialVal_smul hc' hHm
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hw
  have hn : ((m - 1 - p.1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  have hne' : ((m - 1 - p.1 : ℕ) : ℝ) * e ≤ m * e := mul_le_mul_of_nonneg_right hn he.le
  linarith [μs_le p.1 h1]

end

end Foliation.AllRanks.Local.TerminalTower
