import Foliation.AllRanks.Global.Stages.ReesAlgebraNearPrime

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace Foliation.AllRanks.Global.Stages

open Resolution

variable {M : Type v} [CommRing M] (Δ : DerivationDatum M)

lemma isContactSystem_drop (q : Ideal M) : ∀ (xs : List M) (k : ℕ), Δ.IsContactSystem q xs → Δ.IsContactSystem q (xs.drop k)
  | [], k, _ => by rw [List.drop_nil]; trivial
  | _ :: _, 0, h => h
  | _ :: ys, k + 1, h => isContactSystem_drop q ys k h.1

lemma recipWithTop_nonneg {a : WithTop ℚ} (h : 1 ≤ a) : 0 ≤ recipWithTop a := by
  cases a with
  | top => exact le_rfl
  | coe c =>
    have : (1 : ℚ) ≤ c := by exact_mod_cast h
    show 0 ≤ 1 / c
    positivity

lemma invariantList_getElem (q : Ideal M) : ∀ (xs : List M) (i : ℕ) (hi : i < xs.length),
    (Δ.invariantList q xs)[i]'(by rw [invariantList_length]; exact hi) = untopOrZero (Δ.nextStageInvariant q (xs.drop (xs.length - i)))
  | [], i, hi => absurd hi (by simp)
  | x :: ys, i, hi => by
    have hlen := invariantList_length Δ q ys
    simp only [List.length_cons] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · have e2 : ∀ h1 h2, (Δ.invariantList q ys ++ [untopOrZero (Δ.nextStageInvariant q ys)])[i]'h1 = (Δ.invariantList q ys)[i]'h2 := fun _ _ =>
        List.getElem_append_left _
      simp only [DerivationDatum.invariantList]
      rw [e2 _ (by rw [hlen]; exact hi'), invariantList_getElem q ys i hi']
      simp only [List.length_cons]
      rw [show ys.length + 1 - i = (ys.length - i) + 1 by omega, List.drop_succ_cons]
    · have e4 : ∀ h1, (Δ.invariantList q ys ++ [untopOrZero (Δ.nextStageInvariant q ys)])[ys.length]'h1 = untopOrZero (Δ.nextStageInvariant q ys) := by
        intro h1; simp [List.getElem_append, hlen]
      simp only [DerivationDatum.invariantList]
      rw [e4]
      simp

section hd

variable {L : Type v} [CommRing L]

lemma hasDegree_zero (Δ' : DerivationDatum L) (C : ℚ → Ideal L) (d : ℚ) : Δ'.HasDegree C 0 d := fun e y _ => by
  simp [DerivationDatum.action]

lemma hasDegree_add (Δ' : DerivationDatum L) (C : ℚ → Ideal L) (d : ℚ) (η1 η2 : Fin Δ'.rank → L)
    (h1 : Δ'.HasDegree C η1 d) (h2 : Δ'.HasDegree C η2 d) : Δ'.HasDegree C (η1 + η2) d := fun e y hy => by
  have : Δ'.action (η1 + η2) y = Δ'.action η1 y + Δ'.action η2 y := by
    simp [DerivationDatum.action, add_mul, Finset.sum_add_distrib]
  rw [this]; exact Ideal.add_mem _ (h1 e y hy) (h2 e y hy)

lemma hasDegree_sum (Δ' : DerivationDatum L) (C : ℚ → Ideal L) (d : ℚ) {ι : Type*} (s : Finset ι)
    (f : ι → Fin Δ'.rank → L) (h : ∀ i ∈ s, Δ'.HasDegree C (f i) d) : Δ'.HasDegree C (∑ i ∈ s, f i) d :=
  Finset.sum_induction f (fun η => Δ'.HasDegree C η d) (fun a b ha hb => hasDegree_add Δ' C d a b ha hb)
    (hasDegree_zero Δ' C d) h

end hd

theorem exists_rootPiece_chart (v : List ℚ) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (hR : Δ.ideal ≤ q)
    (hv : Δ.invariantAt q = v) :
    ∃ h ∉ q, ∃ Dh : Fin Δ.rank → IntDerivation (Localization.Away h),
      Δ.CompatibleDerivations (algebraMap M (Localization.Away h)) Dh ∧
      ∃ ci : BlowupChartData (Localization.Away h) Δ.rank,
        ci.ChartHypotheses (Δ.baseChange (algebraMap M (Localization.Away h)) Dh) rfl v ∧ ci.denominator = reciprocalsCommonDenominator v ∧
          ci.exponent = (reciprocalsCommonDenominator v).factorial := by
  classical

  obtain ⟨xs, hrun, hlen⟩ := (AnyUniverse.contactsLeRankAndRunExists Δ q hD hq hR).2
  have hal : Δ.invariantList q xs = v := by
    rw [← hv]; exact ((AnyUniverse.invariantIndependentOfContacts Δ q hD hq hR).2 xs hrun).1.symm
  have hAl : (Δ.invariantList q xs).length = xs.length := invariantList_length Δ q xs
  have hge : ∀ c ∈ v, 1 ≤ c := by rw [← hal]; exact one_le_of_mem_invariantList Δ q hD hq hR xs hrun.1
  obtain ⟨hw1, hwv⟩ := commonDenominator_spec v hge
  have hwv' : ∀ c ∈ Δ.invariantList q xs, 0 ≤ c ∧ ∃ n : ℕ, (reciprocalsCommonDenominator v : ℚ) * (1 / c) = n := by rw [hal]; exact hwv

  have hlat : HasLatticeDegrees (reciprocalsCommonDenominator v) (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop ⊤)) :=
    hasLatticeDegrees_J Δ q (reciprocalsCommonDenominator v) xs hrun.1 hwv'
  have hnoeth : IsNoetherianRing M := hD.1
  obtain ⟨T, hTS, hTJ⟩ := exists_finite_rees_generators (reciprocalsCommonDenominator v) hw1 _ hlat
  have hJT : Δ.stageCoeffRees q xs ⊤ = reesOfGens (T : Set (M × ℚ)) := funext fun e => (hTJ e).symm

  have hRL1a := AnyUniverse.reesClosureIsLeastStable Δ q hD hq hR xs hrun.1 ⊤ (by simp)
  have hstabA : ∀ k < xs.length, Δ.StableAt q (reesOfGens (T : Set (M × ℚ))) (Δ.fieldsVanishingOn (xs.drop (k + 1)))
      (recipWithTop (Δ.stageInvariant q (xs.drop k))) := by
    intro k hk
    have := hRL1a.2.2 le_top k hk
    rwa [hJT] at this
  have hb := AnyUniverse.nextOrderAndContactExist Δ q hD hq hR xs hrun.1
  have hstabB : Δ.StableAt q (reesOfGens (T : Set (M × ℚ))) (Δ.fieldsVanishingOn xs) 0 := by
    have := hb.2.2.2.2.2.2
    rw [hrun.2, hJT] at this
    exact this
  have hNB := (AnyUniverse.pointwiseNearPrimeUniform Δ q hD hq).2
  have hdrop : ∀ (k : ℕ) (hk : k < xs.length), xs.drop k = xs[k]'hk :: xs.drop (k + 1) := fun k hk =>
    List.drop_eq_getElem_cons hk
  have hrec : ∀ k : Fin xs.length, 0 ≤ recipWithTop (Δ.stageInvariant q (xs.drop k)) := by
    intro k
    rw [hdrop k k.2]
    exact recipWithTop_nonneg (one_le_nextStageInvariant Δ q hD hq hR _ (isContactSystem_drop Δ q xs (k + 1) hrun.1))
  choose uA huA hA using fun k : Fin xs.length => hNB T (xs.drop (k + 1)) _ (hrec k) (hstabA k k.2)
  obtain ⟨uB, huB, hB⟩ := hNB T xs 0 le_rfl hstabB
  obtain ⟨h6, hh6, h6P⟩ := (AnyUniverse.invariantUpperSemicontinuous Δ hD).2.2 q hq hR xs hrun
  obtain ⟨u0, hu0, Y0, β0, hY0, hβ0G, -, hdec0, huniq0⟩ := AnyUniverse.freeBasisAdaptedToContacts Δ q hD hq hR xs hrun.1

  set h : M := u0 * h6 * uB * ∏ k, uA k with hdef
  have hprodA : ∏ k, uA k ∉ q :=
    Finset.prod_induction _ (· ∉ q) (fun a b ha hb hab => (hq.mem_or_mem hab).elim ha hb)
      (fun h1 => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)) (fun k _ => huA k)
  have hh : h ∉ q := by
    intro hm
    rcases hq.mem_or_mem hm with hm | hm
    · rcases hq.mem_or_mem hm with hm | hm
      · rcases hq.mem_or_mem hm with hm | hm
        · exact hu0 hm
        · exact hh6 hm
      · exact huB hm
    · exact hprodA hm
  set σ : M →+* Localization.Away h := algebraMap M (Localization.Away h) with hσ
  have hunit : ∀ a : M, a ∣ h → IsUnit (σ a) := fun a ha =>
    isUnit_of_dvd_unit (map_dvd σ ha) (IsLocalization.Away.algebraMap_isUnit h)
  have hu0d : u0 ∣ h := ⟨h6 * uB * ∏ k, uA k, by rw [hdef]; ring⟩
  have h6d : h6 ∣ h := ⟨u0 * uB * ∏ k, uA k, by rw [hdef]; ring⟩
  have huBd : uB ∣ h := ⟨u0 * h6 * ∏ k, uA k, by rw [hdef]; ring⟩
  have huAd : ∀ k, uA k ∣ h := fun k => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem uA (Finset.mem_univ k)
    exact ⟨u0 * h6 * uB * c, by rw [hdef, hc]; ring⟩
  obtain ⟨Dh, hcomp, hDh⟩ := exists_datum_localization Δ hD h
  have hc' : ∀ i f, Dh i (σ f) = σ (Δ.derivation i f) := hcomp
  set μ : Localization.Away h := ↑(hunit u0 hu0d).unit⁻¹ with hμ
  have hμu : μ * σ u0 = 1 := (hunit u0 hu0d).val_inv_mul

  set x' : Fin xs.length → Localization.Away h := fun l => σ (xs.get (Fin.rev l)) with hx'
  set Y' : Fin xs.length → Fin Δ.rank → Localization.Away h := fun l j => μ * σ (Y0 (Fin.rev l) j) with hY'
  set β' : Fin (Δ.rank - xs.length) → Fin Δ.rank → Localization.Away h := fun t j => σ (β0 t j) with hβ'
  let aF : Fin xs.length → ℚ := fun i => (Δ.invariantList q xs).get (Fin.cast hAl.symm i)
  have haF : ∀ i, aF i ∈ Δ.invariantList q xs := fun i => List.mem_iff_get.mpr ⟨_, rfl⟩
  choose waF hwaF using fun i => (hwv' (aF i) (haF i)).2
  let SJ : List (Localization.Away h × ℕ) :=
    T.toList.map (fun pr => (σ pr.1, ⌊(reciprocalsCommonDenominator v : ℚ) * pr.2⌋₊))
  let ci : BlowupChartData (Localization.Away h) Δ.rank :=
    ⟨xs.length, Δ.rank - xs.length, aF, x', Y', β', reciprocalsCommonDenominator v, (reciprocalsCommonDenominator v).factorial, waF, SJ, 0⟩
  refine ⟨h, hh, Dh, hcomp, ci, ?_, rfl, rfl⟩

  have hfloor : ∀ pr ∈ (T : Set (M × ℚ)),
      ((⌊(reciprocalsCommonDenominator v : ℚ) * pr.2⌋₊ : ℕ) : ℚ) = (reciprocalsCommonDenominator v : ℚ) * pr.2 := by
    intro pr hpr
    obtain ⟨⟨z, hz⟩, hd0, -⟩ := hlat pr (hTS hpr)
    have hw0 : (0 : ℚ) < reciprocalsCommonDenominator v := by exact_mod_cast hw1
    have hz0 : 0 ≤ z := by
      have : (0 : ℚ) ≤ z := by rw [← hz]; positivity
      exact_mod_cast this
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    rw [hz, Int.cast_natCast, Nat.floor_natCast]
  have hgens : ci.reesGens = imageGens σ (T : Set (M × ℚ)) := by
    have hw0 : (reciprocalsCommonDenominator v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext ⟨g', e⟩
    constructor
    · rintro ⟨g, n, hgn, heq⟩
      obtain ⟨pr, hpr, hpe⟩ := List.mem_map.mp hgn
      have hprT : pr ∈ (T : Set (M × ℚ)) := Finset.mem_toList.mp hpr
      refine ⟨pr, hprT, ?_⟩
      simp only [Prod.mk.injEq] at hpe heq ⊢
      obtain ⟨rfl, rfl⟩ := hpe
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨rfl, ?_⟩
      show pr.2 = (⌊(reciprocalsCommonDenominator v : ℚ) * pr.2⌋₊ : ℚ) / (reciprocalsCommonDenominator v : ℚ)
      rw [hfloor pr hprT]; field_simp
    · rintro ⟨pr, hpr, hpe⟩
      refine ⟨σ pr.1, ⌊(reciprocalsCommonDenominator v : ℚ) * pr.2⌋₊, List.mem_map.mpr ⟨pr, Finset.mem_toList.mpr hpr, rfl⟩, ?_⟩
      rw [← hpe]
      show (σ pr.1, pr.2) = (σ pr.1, (⌊(reciprocalsCommonDenominator v : ℚ) * pr.2⌋₊ : ℚ) / (reciprocalsCommonDenominator v : ℚ))
      rw [hfloor pr hpr]
      congr 1
      field_simp
  have hJrF : ci.reesIdeal = reesOfGens (imageGens σ (T : Set (M × ℚ))) := by
    show reesOfGens ci.reesGens = _
    rw [hgens]
  have hJr : ∀ e, ci.reesIdeal e = (Δ.terminalRees q xs e).map σ := by
    intro e
    rw [hJrF, rees_imageGens]
    show _ = (Δ.stageCoeffRees q xs ⊤ e).map σ
    rw [hJT]
  have hYx : ∀ l i, (Δ.baseChange σ Dh).action (Y' l) (x' i) = if l = i then 1 else 0 := by
    intro l i
    rw [act_baseChange]
    simp only [hY', hx', hc']
    have e : ∑ j, μ * σ (Y0 (Fin.rev l) j) * σ (Δ.derivation j (xs.get (Fin.rev i))) =
        μ * σ (Δ.action (Y0 (Fin.rev l)) (xs.get (Fin.rev i))) := by
      unfold DerivationDatum.action
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by rw [map_mul]; ring)
    rw [e, hY0]
    by_cases hli : l = i
    · subst hli; simp [hμu]
    · have hr : Fin.rev l ≠ Fin.rev i := fun e => hli (Fin.rev_injective e)
      simp [hr, hli]
  have hβx : ∀ t i, (Δ.baseChange σ Dh).action (β' t) (x' i) = 0 := by
    intro t i
    rw [act_baseChange]
    simp only [hβ', hx', hc']
    have e : ∑ j, σ (β0 t j) * σ (Δ.derivation j (xs.get (Fin.rev i))) = σ (Δ.action (β0 t) (xs.get (Fin.rev i))) := by
      unfold DerivationDatum.action
      rw [map_sum]
      simp only [map_mul]
    rw [e, hβ0G t _ (List.mem_iff_get.mpr ⟨_, rfl⟩), map_zero]
  have hlin : ∀ (c : Fin xs.length → Localization.Away h) (d : Fin (Δ.rank - xs.length) → Localization.Away h)
      (y : Localization.Away h),
      (Δ.baseChange σ Dh).action (∑ l, c l • Y' l + ∑ t, d t • β' t) y =
        ∑ l, c l * (Δ.baseChange σ Dh).action (Y' l) y + ∑ t, d t * (Δ.baseChange σ Dh).action (β' t) y := by
    intro c d y
    simp only [act_baseChange, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> rw [Finset.sum_comm] <;>
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hcoef : ∀ (c : Fin xs.length → Localization.Away h) (d : Fin (Δ.rank - xs.length) → Localization.Away h)
      (m : Fin xs.length), (Δ.baseChange σ Dh).action (∑ l, c l • Y' l + ∑ t, d t • β' t) (x' m) = c m := by
    intro c d m
    rw [hlin]
    simp [hYx, hβx]

  have hdecL : ∀ η : Fin Δ.rank → Localization.Away h, ∃ (c : Fin xs.length → Localization.Away h)
      (d : Fin (Δ.rank - xs.length) → Localization.Away h), η = ∑ l, c l • Y' l + ∑ t, d t • β' t := by
    intro η
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h)
      (Finset.univ : Finset (Fin Δ.rank)) η
    have hb' : ∀ j, ∃ a, σ a = (b : M) • η j := fun j =>
      RingHom.mem_rangeS.mp (hb j (Finset.mem_univ j))
    choose a ha using hb'
    obtain ⟨n, c0, d0, hn⟩ := hdec0 a
    have ub : IsUnit (σ (b : M)) := IsLocalization.map_units _ b
    have un : IsUnit (σ u0 ^ n) := (hunit u0 hu0d).pow n
    set κ : Localization.Away h := ↑ub.unit⁻¹ * ↑un.unit⁻¹ with hκ
    have hk : κ * (σ u0 ^ n * σ (b : M)) = 1 := by
      rw [hκ, show ↑ub.unit⁻¹ * ↑un.unit⁻¹ * (σ u0 ^ n * σ (b : M)) =
        (↑ub.unit⁻¹ * σ (b : M)) * (↑un.unit⁻¹ * σ u0 ^ n) by ring, ub.val_inv_mul, un.val_inv_mul, one_mul]
    refine ⟨fun l => κ * σ (c0 (Fin.rev l)) * σ u0, fun t => κ * σ (d0 t), ?_⟩
    funext j
    have e1 := congrFun hn j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply] at e1
    have e2 := congrArg σ e1
    simp only [map_mul, map_pow, map_add, map_sum] at e2
    rw [ha j, Algebra.smul_def] at e2
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY', hβ']
    have e3 : ∑ l, κ * σ (c0 (Fin.rev l)) * σ u0 * (μ * σ (Y0 (Fin.rev l) j)) =
        ∑ l, κ * (σ (c0 l) * σ (Y0 l j)) := by
      apply Fintype.sum_equiv Fin.revPerm
      intro l
      rw [Fin.revPerm_apply]
      linear_combination (κ * σ (c0 (Fin.rev l)) * σ (Y0 (Fin.rev l) j)) * hμu
    rw [e3]
    have e4 : ∑ t, κ * σ (d0 t) * σ (β0 t j) = ∑ t, κ * (σ (d0 t) * σ (β0 t j)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e4, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← e2]
    linear_combination (-(η j)) * hk
  have huniqL : ∀ (c c' : Fin xs.length → Localization.Away h)
      (d d' : Fin (Δ.rank - xs.length) → Localization.Away h),
      ∑ l, c l • Y' l + ∑ t, d t • β' t = ∑ l, c' l • Y' l + ∑ t, d' t • β' t → c = c' ∧ d = d' := by
    intro c c' d d' heq
    have hcc : c = c' := funext fun m => by
      have := congrArg (fun η => (Δ.baseChange σ Dh).action η (x' m)) heq
      simpa only [hcoef] using this
    subst hcc
    refine ⟨rfl, ?_⟩
    have hβ0 : ∑ t, (d t - d' t) • β' t = 0 := by
      have := sub_eq_zero.mpr heq
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at this
      simpa [sub_smul] using this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h)
      (Finset.univ : Finset (Fin (Δ.rank - xs.length))) (fun t => d t - d' t)
    have hb' : ∀ t, ∃ a, σ a = (b : M) • (d t - d' t) := fun t =>
      RingHom.mem_rangeS.mp (hb t (Finset.mem_univ t))
    choose a ha using hb'
    have hj : ∀ j, σ (∑ t, a t * β0 t j) = 0 := by
      intro j
      have := congrFun hβ0 j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hβ'] at this
      rw [map_sum]
      simp only [map_mul, ha, Algebra.smul_def]
      rw [show ∑ t, σ (b : M) * (d t - d' t) * σ (β0 t j) = σ (b : M) * ∑ t, (d t - d' t) * σ (β0 t j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), this, mul_zero]
    choose s hs using fun j => (IsLocalization.map_eq_zero_iff (Submonoid.powers h) _ _).mp (hj j)
    set S : M := ∏ j, (s j : M) with hSdef
    have hS : ∀ j, S * ∑ t, a t * β0 t j = 0 := fun j => by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (s j : M)) (Finset.mem_univ j)
      rw [hSdef, hc, mul_comm (s j : M) c, mul_assoc, hs j, mul_zero]
    have hz : ∑ l, (0 : M) • Y0 l + ∑ t, (S * a t) • β0 t = 0 := by
      funext j
      simp only [zero_smul, Finset.sum_const_zero, zero_add, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      rw [← hS j, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    obtain ⟨n, -, hn⟩ := huniq0 0 (fun t => S * a t) hz
    funext t
    have h1 := congrArg σ (hn t)
    rw [map_zero, map_mul, map_mul, map_pow] at h1
    have hSu : IsUnit (σ S) :=
      IsLocalization.map_units _ (⟨S, (Submonoid.powers h).prod_mem (fun j _ => (s j).2)⟩ : Submonoid.powers h)
    have h2 : σ (a t) = 0 := by
      have hu := ((hunit u0 hu0d).pow n).mul hSu
      rw [← mul_assoc] at h1
      exact (hu.mul_right_eq_zero).mp h1
    rw [ha t, Algebra.smul_def] at h2
    have hbu : IsUnit (σ (b : M)) := IsLocalization.map_units _ b
    exact sub_eq_zero.mp ((hbu.mul_right_eq_zero).mp h2)

  have hrecEq : ∀ i : Fin xs.length, recipWithTop (Δ.stageInvariant q (xs.drop (xs.length - 1 - i))) = 1 / aF i := by
    intro i
    have hk : xs.length - 1 - i < xs.length := by omega
    have hc := isContactSystem_drop Δ q xs (xs.length - 1 - i) hrun.1
    rw [hdrop _ hk] at hc ⊢
    have hne := hc.2.1
    have e1 : aF i = untopOrZero (Δ.nextStageInvariant q (xs.drop (xs.length - 1 - i + 1))) := by
      show (Δ.invariantList q xs)[(i : ℕ)]'_ = _
      rw [invariantList_getElem Δ q xs i i.2]
      congr 3
      omega
    rw [e1]
    show recipWithTop (Δ.nextStageInvariant q _) = _
    revert hne
    cases Δ.nextStageInvariant q (xs.drop (xs.length - 1 - i + 1)) with
    | top => intro h; exact absurd rfl h
    | coe c => intro _; rfl
  have hofn : List.ofFn x' = (xs.map σ).reverse := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.getElem_map, hx', List.get_eq_getElem,
      Fin.val_rev, List.length_map]
    congr 2
    simp only [List.length_ofFn] at h1
    omega
  have hxs : ci.contactList = xs.map σ := by
    show (List.ofFn x').reverse = _
    rw [hofn, List.reverse_reverse]
  refine ⟨hDh, hw1, Nat.factorial_pos _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [← hal]
    apply List.ext_getElem (by simp only [List.length_ofFn]; exact hAl)
    intro n h1 h2
    simp only [List.getElem_ofFn]
    rfl
  · show xs.length + (Δ.rank - xs.length) = Δ.rank
    omega
  · intro l i
    exact hYx l i
  · intro t i
    exact hβx t i
  · intro η
    obtain ⟨c, d, hcd⟩ := hdecL η
    refine ⟨(c, d), hcd, ?_⟩
    rintro ⟨c', d'⟩ h'
    obtain ⟨h1, h2⟩ := huniqL c' c d' d (h'.symm.trans hcd)
    rw [h1, h2]
  · intro l
    show (waF l : ℚ) = (reciprocalsCommonDenominator v : ℚ) / aF l
    rw [← hwaF l, mul_one_div]
  · intro qq hqq
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hqq
    have hprT : pr ∈ (T : Set (M × ℚ)) := Finset.mem_toList.mp hpr
    obtain ⟨⟨z, hz⟩, hd0, hd1⟩ := hlat pr (hTS hprT)
    have hw0 : (0 : ℚ) < reciprocalsCommonDenominator v := by exact_mod_cast hw1
    have hz0 : 0 < z := by
      have : (0 : ℚ) < z := by rw [← hz]; positivity
      exact_mod_cast this
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0.le
    have hfl : ⌊(reciprocalsCommonDenominator v : ℚ) * pr.2⌋₊ = k := by rw [hz, Int.cast_natCast, Nat.floor_natCast]
    have hk0 : 0 < k := by exact_mod_cast hz0
    have hkw : k ≤ reciprocalsCommonDenominator v := by
      have : (k : ℚ) ≤ reciprocalsCommonDenominator v := by
        have : (reciprocalsCommonDenominator v : ℚ) * pr.2 ≤ reciprocalsCommonDenominator v * 1 := mul_le_mul_of_nonneg_left hd1 hw0.le
        rw [hz, Int.cast_natCast] at this; linarith
      exact_mod_cast this
    show 0 < ⌊(reciprocalsCommonDenominator v : ℚ) * pr.2⌋₊ ∧ ∃ m : ℕ, (reciprocalsCommonDenominator v).factorial * reciprocalsCommonDenominator v = m * ⌊(reciprocalsCommonDenominator v : ℚ) * pr.2⌋₊
    rw [hfl]
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk0 hkw
    exact ⟨hk0, c * reciprocalsCommonDenominator v, by rw [hc]; ring⟩
  · exact Ideal.zero_mem _
  · intro l
    show x' l ∈ ci.reesIdeal (1 / aF l)
    rw [hJr]
    apply Ideal.mem_map_of_mem
    have hcm := contact_mem_C Δ q hD hq hR xs hrun.1 l l.2
    have hl2 : (l : ℕ) < xs.length := l.2
    have e1 : xs.reverse[(l : ℕ)]'(by rw [List.length_reverse]; exact hl2) = xs.get (Fin.rev l) := by
      rw [List.getElem_reverse]
      simp only [List.get_eq_getElem, Fin.val_rev]
      congr 1
      omega
    rw [e1] at hcm
    exact hRL1a.1.2.1 _ hcm
  · intro f hf
    rw [hJr]
    have hle : (Δ.baseChange σ Dh).ideal ≤ (Δ.terminalRees q xs 1).map σ := by
      show Δ.ideal.map σ ≤ _
      apply Ideal.map_mono
      intro g hg
      exact R_mem_Cof Δ q xs ⊤ g hg
    exact hle hf
  ·
    intro i η hη
    have hi : (i : ℕ) < xs.length := i.2
    obtain ⟨c, d, rfl⟩ := hdecL η
    have hc0 : ∀ m : Fin xs.length, (m : ℕ) < i → c m = 0 := by
      intro m hm
      have hm2 : (m : ℕ) < xs.length := m.2
      have hmem : x' m ∈ ((List.ofFn x').take i).reverse := by
        rw [List.mem_reverse, List.mem_take_iff_getElem]
        refine ⟨m, by simp only [List.length_ofFn]; omega, ?_⟩
        simp
      have := hη (x' m) hmem
      rwa [hcoef] at this
    set k : Fin xs.length := ⟨xs.length - 1 - i, by omega⟩ with hkdef
    have hd0 : 0 ≤ 1 / aF i := by rw [← hrecEq i]; exact hrec k
    show (Δ.baseChange σ Dh).HasDegree ci.reesIdeal _ (1 / aF i)
    rw [hJrF]
    apply hasDegree_add
    · apply hasDegree_sum
      intro l _
      by_cases hl : (l : ℕ) < i
      · rw [hc0 l hl, zero_smul]; exact hasDegree_zero _ _ _
      · have e : c l • Y' l = (c l * μ) • fun j => σ (Y0 (Fin.rev l) j) := by
          funext j; simp only [hY', Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        apply hasDegree_map Δ σ Dh hcomp _ _ _ hd0 (uA k) (hunit _ (huAd k))
        have hG : Y0 (Fin.rev l) ∈ Δ.fieldsVanishingOn (xs.drop (k + 1)) := by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hy
          have := hY0 (Fin.rev l) ⟨_, hj⟩
          rw [List.get_eq_getElem] at this
          simp only [show ((k : ℕ) + 1 + j) = j + ((k : ℕ) + 1) by omega]
          rw [this, if_neg]
          intro he
          have he' := congrArg Fin.val he
          have hl2 : (l : ℕ) < xs.length := l.2
          simp only [Fin.val_rev, hkdef] at he'
          omega
        have := hA k (Y0 (Fin.rev l)) hG
        rw [hrecEq i] at this
        exact this
    · apply hasDegree_sum
      intro t _
      apply hasDegree_map Δ σ Dh hcomp _ _ _ hd0 (uA k) (hunit _ (huAd k))
      have hG : β0 t ∈ Δ.fieldsVanishingOn (xs.drop (k + 1)) := fun y hy => hβ0G t y (List.mem_of_mem_drop hy)
      have := hA k (β0 t) hG
      rw [hrecEq i] at this
      exact this
  ·
    intro η hη
    obtain ⟨c, d, rfl⟩ := hdecL η
    have hc0 : ∀ m, c m = 0 := by
      intro m
      have hmem : x' m ∈ ci.contactList := by
        show x' m ∈ (List.ofFn x').reverse
        rw [List.mem_reverse, List.mem_ofFn]
        exact ⟨m, rfl⟩
      have := hη (x' m) hmem
      rwa [hcoef] at this
    rw [hJrF]
    apply hasDegree_add
    · apply hasDegree_sum
      intro l _
      rw [hc0 l, zero_smul]; exact hasDegree_zero _ _ _
    · apply hasDegree_sum
      intro t _
      exact hasDegree_map Δ σ Dh hcomp _ _ _ le_rfl uB (hunit _ huBd) (hB (β0 t) (hβ0G t)) (d t)
  ·
    intro P hP hRP
    have hP' : (P.comap σ).IsPrime := Ideal.comap_isPrime σ P
    have hRP' : Δ.ideal ≤ P.comap σ := Ideal.map_le_iff_le_comap.mp hRP
    have h6P' : h6 ∉ P.comap σ := fun hm => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (hunit h6 h6d))
    obtain ⟨hle, heq, hlt⟩ := h6P (P.comap σ) hP' hRP' h6P'
    have hRL3 := AnyUniverse.invariantBaseChange Δ σ Dh (P.comap σ) P hD hDh hcomp hP' hRP' hP rfl
    have hinv : (Δ.baseChange σ Dh).invariantAt P = Δ.invariantAt (P.comap σ) := hRL3.2.1
    refine ⟨by rw [hinv, ← hv]; exact hle, fun hPv => ?_, fun hPlt => ?_⟩
    · rw [hinv, ← hv] at hPv
      obtain ⟨hrunP, -, hEq⟩ := heq hPv
      refine ⟨?_, ?_⟩
      · have e : ci.reesIdeal = fun e => (Δ.terminalRees q xs e).map σ := funext hJr
        rw [e]
        exact filtrationEqAt_trans hP (filtrationEqAt_map σ P hP _ _ hEq) (filtrationEqAt_symm hRL3.2.2)
      · rw [hxs]
        exact (hRL3.1 xs hrunP).1
    · rw [hinv, ← hv] at hPlt
      have htriv := hlt hPlt
      intro e hle'
      apply htriv e
      intro y hy
      have : σ y ∈ ci.reesIdeal e := by rw [hJr]; exact Ideal.mem_map_of_mem σ hy
      exact hle' this

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

theorem existsChartInputCover_holds : ExistsChartInputCover.{v} := by
  intro vv
  refine ⟨reciprocalsCommonDenominator vv, (reciprocalsCommonDenominator vv).factorial, le_max_left _ _, Nat.factorial_pos _, ?_⟩
  intro M _ Δ hD q hq hnot
  rcases lowInv_nhd_or_inv_eq Δ hD q hq vv hnot with hk2 | ⟨hR, hv⟩
  · exact Or.inl hk2
  · right
    obtain ⟨h, hh, Dh, hc, ci, hci, hw, hN⟩ := exists_rootPiece_chart Δ vv hD q hq hR hv
    exact ⟨hR, hv, h, hh, Dh, hc, ci, hci, hw, hN⟩

end Foliation.AllRanks.Global.Stages

end
