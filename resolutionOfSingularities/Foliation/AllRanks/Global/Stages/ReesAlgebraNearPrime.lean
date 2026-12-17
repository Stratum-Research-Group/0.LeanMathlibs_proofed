import Foliation.AllRanks.Global.Stages.LatticeDegreeGenerators
import Foliation.AllRanks.Global.Stages.TrivialInvariantCore

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace Foliation.AllRanks.Global.Stages

open Resolution

variable {M : Type v} [CommRing M]

lemma filtrationLeAt_trans_of_prime {q : Ideal M} (hq : q.IsPrime) {A B C : ℚ → Ideal M} (h1 : FiltrationLeAt q A B)
    (h2 : FiltrationLeAt q B C) : FiltrationLeAt q A C := by
  intro e y hy
  obtain ⟨u, hu, huy⟩ := h1 e y hy
  obtain ⟨u', hu', h'⟩ := h2 e _ huy
  exact ⟨u' * u, fun hm => (hq.mem_or_mem hm).elim hu' hu, by rw [mul_assoc]; exact h'⟩

lemma filtrationEqAt_trans {q : Ideal M} (hq : q.IsPrime) {A B C : ℚ → Ideal M} (h1 : FiltrationEqAt q A B)
    (h2 : FiltrationEqAt q B C) : FiltrationEqAt q A C :=
  ⟨filtrationLeAt_trans_of_prime hq h1.1 h2.1, filtrationLeAt_trans_of_prime hq h2.2 h1.2⟩

lemma filtrationEqAt_symm {q : Ideal M} {A B : ℚ → Ideal M} (h : FiltrationEqAt q A B) : FiltrationEqAt q B A := ⟨h.2, h.1⟩

def saturationAtPrime (P : Ideal M) (hP : P.IsPrime) (I : Ideal M) : Ideal M where
  carrier := {y | ∃ u ∉ P, u * y ∈ I}
  zero_mem' := ⟨1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h), by simp⟩
  add_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨u', hu', hb⟩
    refine ⟨u * u', fun hm => (hP.mem_or_mem hm).elim hu hu', ?_⟩
    rw [mul_add, show u * u' * a = u' * (u * a) by ring, show u * u' * b = u * (u' * b) by ring]
    exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)
  smul_mem' := by
    rintro c y ⟨u, hu, hy⟩
    exact ⟨u, hu, by rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left c hy⟩

lemma filtrationLeAt_map_comap {L : Type v} [CommRing L] (σ : M →+* L) (P : Ideal L) (hP : P.IsPrime)
    (C C' : ℚ → Ideal M) (h : FiltrationLeAt (P.comap σ) C C') :
    FiltrationLeAt P (fun e => (C e).map σ) (fun e => (C' e).map σ) := by
  intro e y hy
  have hle : (C e).map σ ≤ saturationAtPrime P hP ((C' e).map σ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    obtain ⟨u, hu, huc⟩ := h e c hc
    exact ⟨σ u, hu, by rw [← map_mul]; exact Ideal.mem_map_of_mem σ huc⟩
  exact hle hy

lemma filtrationEqAt_map {L : Type v} [CommRing L] (σ : M →+* L) (P : Ideal L) (hP : P.IsPrime)
    (C C' : ℚ → Ideal M) (h : FiltrationEqAt (P.comap σ) C C') :
    FiltrationEqAt P (fun e => (C e).map σ) (fun e => (C' e).map σ) :=
  ⟨filtrationLeAt_map_comap σ P hP C C' h.1, filtrationLeAt_map_comap σ P hP C' C h.2⟩

lemma rees_anti (S : Set (M × ℚ)) {e e' : ℚ} (h : e' ≤ e) : reesOfGens S e ≤ reesOfGens S e' := by
  apply Ideal.span_mono
  rintro y ⟨l, hl, hs, rfl⟩
  exact ⟨l, hl, le_trans h hs, rfl⟩

def imageGens {L : Type v} [CommRing L] (σ : M →+* L) (T : Set (M × ℚ)) : Set (L × ℚ) :=
  (fun p => (σ p.1, p.2)) '' T

lemma rees_imageGens {L : Type v} [CommRing L] (σ : M →+* L) (T : Set (M × ℚ)) (e : ℚ) :
    reesOfGens (imageGens σ T) e = (reesOfGens T e).map σ := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro y ⟨l', hl', hs, rfl⟩
    have key : ∀ l' : List (L × ℚ), (∀ p ∈ l', p ∈ imageGens σ T) → ∃ l : List (M × ℚ), (∀ p ∈ l, p ∈ T) ∧
        l'.map Prod.snd = l.map Prod.snd ∧ (l'.map Prod.fst).prod = σ (l.map Prod.fst).prod := by
      intro l'
      induction l' with
      | nil => intro _; exact ⟨[], by simp, by simp, by simp⟩
      | cons p l' ih =>
        intro hl
        obtain ⟨l, hl1, hl2, hl3⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        obtain ⟨p0, hp0, rfl⟩ := hl p (List.mem_cons_self ..)
        refine ⟨p0 :: l, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp0
          · exact hl1 q hq
        · simp [hl2]
        · simp [hl3]
    obtain ⟨l, hl1, hl2, hl3⟩ := key l' hl'
    rw [hl3]
    apply Ideal.mem_map_of_mem
    exact Ideal.subset_span ⟨l, hl1, by rw [← hl2]; exact hs, rfl⟩
  · rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro y ⟨l, hl, hs, rfl⟩
    show σ (l.map Prod.fst).prod ∈ reesOfGens (imageGens σ T) e
    apply Ideal.subset_span
    refine ⟨l.map (fun p => (σ p.1, p.2)), ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact ⟨p0, hl p0 hp0, rfl⟩
    · have e : (l.map (fun p => (σ p.1, p.2))).map Prod.snd = l.map Prod.snd := by
        simp [List.map_map, Function.comp_def]
      rw [e]; exact hs
    · rw [map_list_prod, List.map_map, List.map_map]; rfl

lemma act_baseChange {L : Type v} [CommRing L] (Δ : DerivationDatum M) (σ : M →+* L) (Dh : Fin Δ.rank → IntDerivation L)
    (η : Fin Δ.rank → L) (y : L) : (Δ.baseChange σ Dh).action η y = ∑ j, η j * Dh j y := rfl

lemma act_map_add (Δ : DerivationDatum M) (η : Fin Δ.rank → M) (a b : M) : Δ.action η (a + b) = Δ.action η a + Δ.action η b := by
  unfold DerivationDatum.action; simp [mul_add, Finset.sum_add_distrib]

lemma hasDegree_map {L : Type v} [CommRing L] (Δ : DerivationDatum M) (σ : M →+* L) (Dh : Fin Δ.rank → IntDerivation L)
    (hc : Δ.CompatibleDerivations σ Dh) (T : Set (M × ℚ)) (ζ : Fin Δ.rank → M) (d : ℚ) (hd : 0 ≤ d) (u : M)
    (hu : IsUnit (σ u)) (hζ : ∀ e, ∀ y ∈ reesOfGens T e, ∃ n : ℕ, u ^ n * Δ.action ζ y ∈ reesOfGens T (e - d))
    (c : L) : (Δ.baseChange σ Dh).HasDegree (reesOfGens (imageGens σ T)) (c • fun j => σ (ζ j)) d := by
  intro e y hy
  rw [rees_imageGens] at hy ⊢
  have hact : ∀ z, (Δ.baseChange σ Dh).action (c • fun j => σ (ζ j)) z =
      c * (Δ.baseChange σ Dh).action (fun j => σ (ζ j)) z := by
    intro z
    simp only [act_baseChange, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hact]
  apply Ideal.mul_mem_left
  have hc' : ∀ i f, Dh i (σ f) = σ (Δ.derivation i f) := hc
  have hmap : ∀ g, (Δ.baseChange σ Dh).action (fun j => σ (ζ j)) (σ g) = σ (Δ.action ζ g) := by
    intro g
    rw [act_baseChange]
    simp only [hc']
    unfold DerivationDatum.action
    rw [map_sum]
    simp only [map_mul]
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, hg, rfl⟩ := hz
    rw [hmap]
    obtain ⟨n, hn⟩ := hζ e g hg
    have h1 : σ (u ^ n * Δ.action ζ g) ∈ (reesOfGens T (e - d)).map σ := Ideal.mem_map_of_mem σ hn
    rw [map_mul, map_pow] at h1
    have hun : IsUnit (σ u ^ n) := hu.pow n
    have key : σ (Δ.action ζ g) = ↑hun.unit⁻¹ * (σ u ^ n * σ (Δ.action ζ g)) := by
      rw [← mul_assoc, hun.val_inv_mul, one_mul]
    rw [key]
    exact Ideal.mul_mem_left _ _ h1
  | zero =>
    simp [act_baseChange]
  | add a b _ _ ha hb =>
    simp only [act_baseChange, map_add, mul_add, Finset.sum_add_distrib] at ha hb ⊢
    exact Ideal.add_mem _ ha hb
  | smul a b hb ihb =>
    simp only [act_baseChange, smul_eq_mul, StageRestriction.derivation_mul, mul_add, Finset.sum_add_distrib] at ihb ⊢
    have e1 : ∑ j, σ (ζ j) * (a * Dh j b) = a * ∑ j, σ (ζ j) * Dh j b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have e2 : ∑ j, σ (ζ j) * (b * Dh j a) = b * ∑ j, σ (ζ j) * Dh j a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e1, e2]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ihb) ?_
    have hb' : b ∈ (reesOfGens T (e - d)).map σ :=
      Ideal.map_mono (rees_anti T (by linarith)) hb
    exact Ideal.mul_mem_right _ _ hb'

variable (Δ : DerivationDatum M)

lemma one_le_nextStageInvariant (q : Ideal M) (hD : Δ.IsLieDatum) (hq : q.IsPrime) (hR : Δ.ideal ≤ q) (ys : List M)
    (hc : Δ.IsContactSystem q ys) : 1 ≤ Δ.nextStageInvariant q ys := by
  have := (AnyUniverse.nextOrderAndContactExist Δ q hD hq hR ys hc).2.2.2.1
  exact le_trans (le_max_right _ _) this

lemma one_le_of_mem_invariantList (q : Ideal M) (hD : Δ.IsLieDatum) (hq : q.IsPrime) (hR : Δ.ideal ≤ q) :
    ∀ xs : List M, Δ.IsContactSystem q xs → ∀ c ∈ Δ.invariantList q xs, 1 ≤ c
  | [] => fun _ c hc => by simp [DerivationDatum.invariantList] at hc
  | x :: ys => fun hc c hcm => by
    obtain ⟨hcys, hne, -, -⟩ := id hc
    simp only [DerivationDatum.invariantList, List.mem_append, List.mem_singleton] at hcm
    rcases hcm with hcm | rfl
    · exact one_le_of_mem_invariantList q hD hq hR ys hcys c hcm
    · have h1 := one_le_nextStageInvariant Δ q hD hq hR ys hcys
      revert h1 hne
      cases Δ.nextStageInvariant q ys with
      | top => intro h; exact absurd rfl h
      | coe a => intro _ h1; simpa [untopOrZero] using h1

lemma contact_mem_C (q : Ideal M) (hD : Δ.IsLieDatum) (hq : q.IsPrime) (hR : Δ.ideal ≤ q) :
    ∀ xs : List M, Δ.IsContactSystem q xs → ∀ (l : ℕ) (hl : l < xs.length),
      xs.reverse[l]'(by simpa using hl) ∈
        Δ.stageRees q xs (1 / (Δ.invariantList q xs)[l]'(by rw [invariantList_length]; exact hl))
  | [] => fun _ l hl => absurd hl (by simp)
  | x :: ys => fun hc l hl => by
    obtain ⟨hcys, hne, hxmem, -⟩ := id hc
    have hpos : (0 : WithTop ℚ) < Δ.nextStageInvariant q ys :=
      lt_of_lt_of_le (by norm_num) (one_le_nextStageInvariant Δ q hD hq hR ys hcys)
    have hmono : ∀ e, Δ.stageRees q ys e ≤ Δ.stageRees q (x :: ys) e := fun e =>
      ((AnyUniverse.reesClosureIsLeastStable Δ q hD hq hR ys hcys (Δ.nextStageInvariant q ys) hpos).1.2.1 e)
    have hlen : (Δ.invariantList q ys).length = ys.length := invariantList_length Δ q ys
    simp only [List.length_cons] at hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
    · have := contact_mem_C q hD hq hR ys hcys l hl'
      have e1 : ∀ h1 h2, (ys.reverse ++ [x])[l]'h1 = ys.reverse[l]'h2 := fun _ _ =>
        List.getElem_append_left _
      have e2 : ∀ h1 h2, (Δ.invariantList q ys ++ [untopOrZero (Δ.nextStageInvariant q ys)])[l]'h1 = (Δ.invariantList q ys)[l]'h2 :=
        fun _ _ => List.getElem_append_left _
      simp only [List.reverse_cons, DerivationDatum.invariantList]
      rw [e1 _ (by simpa using hl'), e2 _ (by rw [hlen]; exact hl')]
      exact hmono _ this
    · have e3 : ∀ h1, (ys.reverse ++ [x])[ys.length]'h1 = x := by
        intro h1; simp [List.getElem_append]
      have e4 : ∀ h1, (Δ.invariantList q ys ++ [untopOrZero (Δ.nextStageInvariant q ys)])[ys.length]'h1 = untopOrZero (Δ.nextStageInvariant q ys) := by
        intro h1; simp [List.getElem_append, hlen]
      simp only [List.reverse_cons, DerivationDatum.invariantList]
      rw [e3, e4]
      obtain ⟨a, ha⟩ : ∃ a : ℚ, Δ.nextStageInvariant q ys = a := by
        revert hne
        cases Δ.nextStageInvariant q ys with
        | top => intro h; exact absurd rfl h
        | coe a => intro _; exact ⟨a, rfl⟩
      have e : Δ.stageRees q (x :: ys) = Δ.stageCoeffRees q ys (Δ.nextStageInvariant q ys) := rfl
      rw [e, ha]
      rw [ha] at hxmem
      exact hxmem

def reciprocalsCommonDenominator (v : List ℚ) : ℕ := max 1 (v.map (fun c => c.num.natAbs)).prod

lemma commonDenominator_spec (v : List ℚ) (hv : ∀ c ∈ v, 1 ≤ c) :
    1 ≤ reciprocalsCommonDenominator v ∧ ∀ c ∈ v, 0 ≤ c ∧ ∃ n : ℕ, (reciprocalsCommonDenominator v : ℚ) * (1 / c) = n := by
  refine ⟨le_max_left _ _, fun c hc => ⟨le_trans (by norm_num) (hv c hc), ?_⟩⟩
  have hc1 := hv c hc
  have hnum : 0 < c.num := Rat.num_pos.mpr (by linarith)
  have hdvd : c.num.natAbs ∣ reciprocalsCommonDenominator v := by
    have h1 : c.num.natAbs ∣ (v.map (fun c => c.num.natAbs)).prod :=
      List.dvd_prod (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hpos : 0 < (v.map (fun c => c.num.natAbs)).prod := by
      apply List.prod_pos
      intro a ha
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp ha
      have : 0 < c'.num := Rat.num_pos.mpr (by linarith [hv c' hc'])
      omega
    unfold reciprocalsCommonDenominator
    rw [max_eq_right (by omega)]
    exact h1
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m * c.den, ?_⟩
  have key : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc1; norm_num at hc1
  have hna : ((c.num.natAbs : ℕ) : ℚ) = (c.num : ℚ) := by
    have h : (c.num.natAbs : ℤ) = c.num := Int.natAbs_of_nonneg hnum.le
    rw [← Int.cast_natCast (R := ℚ), h]
  have hnum0 : (c.num : ℚ) ≠ 0 := by exact_mod_cast hnum.ne'
  have hden0 : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  rw [hm]
  push_cast
  rw [hna, key, show (c * c.den * m * (1 / c) : ℚ) = (c * (1 / c)) * (m * c.den) by ring,
    mul_one_div_cancel hc0, one_mul]

end Foliation.AllRanks.Global.Stages

end
