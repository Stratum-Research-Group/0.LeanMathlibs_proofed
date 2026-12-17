import Foliation.AllRanks.Global.Stages.StageDataStep

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages

open Polynomial Resolution

section tr

variable {M : Type*} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

lemma radicalInv_mul_radical_eq_one : ci.radicalInv * ci.radical = 1 := by
  unfold BlowupChartData.radical BlowupChartData.radicalInv
  rw [IsLocalization.mk'_spec]
  exact _root_.map_one _

lemma radical_mul_radicalInv : ci.radical * ci.radicalInv = 1 := by rw [mul_comm]; exact radicalInv_mul_radical_eq_one ci

def adjoinedRootUnit : ci.AdjoinRadicalAwayˣ := ⟨ci.radical, ci.radicalInv, radical_mul_radicalInv ci, radicalInv_mul_radical_eq_one ci⟩

lemma radicalZpow_nat (k : ℕ) : ci.radicalZpow (k : ℤ) = ci.radical ^ k := by
  unfold BlowupChartData.radicalZpow
  simp

lemma radicalZpow_neg_nat (k : ℕ) : ci.radicalZpow (-(k : ℤ)) = ci.radicalInv ^ k := by
  unfold BlowupChartData.radicalZpow
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [if_neg (by omega)]
    simp

lemma radicalZpow_eq_adjoinedRootUnit_zpow (n : ℤ) : ci.radicalZpow n = ((adjoinedRootUnit ci ^ n : ci.AdjoinRadicalAwayˣ) : ci.AdjoinRadicalAway) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [radicalZpow_nat, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  · rw [radicalZpow_neg_nat, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; rfl

lemma radicalZpow_add (m n : ℤ) : ci.radicalZpow (m + n) = ci.radicalZpow m * ci.radicalZpow n := by
  rw [radicalZpow_eq_adjoinedRootUnit_zpow, radicalZpow_eq_adjoinedRootUnit_zpow, radicalZpow_eq_adjoinedRootUnit_zpow, zpow_add, Units.val_mul]

lemma radicalZpow_mem_of_nonneg {n : ℤ} (hn : 0 ≤ n) : ci.radicalZpow n ∈ ci.chartRing := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [radicalZpow_nat]
  exact pow_mem ci.radical_mem_chartRing k

lemma ι_mem (f : M) : ci.toAdjoinRadicalAway f ∈ ci.chartRing := ci.chartRing.algebraMap_mem f

lemma ι_apply (f : M) : ci.toAdjoinRadicalAway f = algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.of ci.radicalPolynomial f) := by
  unfold BlowupChartData.toAdjoinRadicalAway
  rw [IsScalarTower.algebraMap_apply M ci.AdjoinRadical ci.AdjoinRadicalAway, AdjoinRoot.algebraMap_eq]

lemma radical_pow_wN : ci.radical ^ (ci.denominator * ci.exponent) = ci.toAdjoinRadicalAway ci.radicand := by
  have h : (AdjoinRoot.mk ci.radicalPolynomial) (X ^ (ci.denominator * ci.exponent) - C ci.radicand) = 0 := AdjoinRoot.mk_self
  rw [RingHom.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  have h2 : AdjoinRoot.root ci.radicalPolynomial ^ (ci.denominator * ci.exponent) = AdjoinRoot.of ci.radicalPolynomial ci.radicand := sub_eq_zero.mp h
  rw [ι_apply, ← h2, _root_.map_pow]
  rfl

lemma transform_prod_mem (hw : 1 ≤ ci.denominator) : ∀ (l : List (M × ℚ)) (n : ℤ), (∀ p ∈ l, p ∈ ci.reesGens) →
    (n : ℚ) / ci.denominator ≤ (l.map Prod.snd).sum →
    ci.toAdjoinRadicalAway (l.map Prod.fst).prod * ci.radicalZpow (-n) ∈ ci.chartRing := by
  have hw' : (0 : ℚ) < ci.denominator := by exact_mod_cast hw
  intro l
  induction l with
  | nil =>
    intro n _ hn
    simp only [List.map_nil, List.sum_nil, List.prod_nil, _root_.map_one, one_mul] at hn ⊢
    apply radicalZpow_mem_of_nonneg
    have : (n : ℚ) ≤ 0 := by
      have := (div_le_iff₀ hw').mp hn
      simpa using this
    have : n ≤ 0 := by exact_mod_cast this
    omega
  | cons p l ih =>
    intro n hl hn
    obtain ⟨g, m, hgm, hp⟩ := hl p (List.mem_cons_self ..)
    subst hp
    simp only [List.map_cons, List.prod_cons, List.sum_cons, _root_.map_mul] at hn ⊢
    have hsplit : ci.radicalZpow (-n) = ci.radicalZpow (-(m : ℤ)) * ci.radicalZpow (-(n - m)) := by
      rw [← radicalZpow_add]; congr 1; ring
    rw [hsplit]
    have h1 : ci.toAdjoinRadicalAway g * ci.radicalZpow (-(m : ℤ)) ∈ ci.chartRing :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨(g, m), hgm, rfl⟩)
    have h2 : ci.toAdjoinRadicalAway (l.map Prod.fst).prod * ci.radicalZpow (-(n - m)) ∈ ci.chartRing := by
      apply ih (n - m) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      push_cast
      rw [sub_div]
      linarith
    rw [show ci.toAdjoinRadicalAway g * ci.toAdjoinRadicalAway (l.map Prod.fst).prod * (ci.radicalZpow (-(m : ℤ)) * ci.radicalZpow (-(n - m)))
        = (ci.toAdjoinRadicalAway g * ci.radicalZpow (-(m : ℤ))) * (ci.toAdjoinRadicalAway (l.map Prod.fst).prod * ci.radicalZpow (-(n - m))) by ring]
    exact mul_mem h1 h2

lemma transform_mem_chartRing (hw : 1 ≤ ci.denominator) {n : ℤ} {f : M} (hf : f ∈ ci.reesIdeal ((n : ℚ) / ci.denominator)) :
    ci.toAdjoinRadicalAway f * ci.radicalZpow (-n) ∈ ci.chartRing := by
  unfold BlowupChartData.reesIdeal reesOfGens at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, hsum, rfl⟩ := hy
    exact transform_prod_mem ci hw l n hl hsum
  | zero => simp
  | add x y _ _ hx hy => rw [_root_.map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, _root_.map_mul, mul_assoc]
    exact mul_mem (ι_mem ci a) hx

end tr

section leib

variable {A E : Type*} [CommRing A] [Field E] (φ : A →+* E)

def IsDerivationAlong (δ : A → E) : Prop :=
  (∀ a b, δ (a + b) = δ a + δ b) ∧ ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a

lemma IsDerivationAlong.map_one {δ : A → E} (h : IsDerivationAlong φ δ) : δ 1 = 0 := by
  have := h.2 1 1
  simp only [mul_one, _root_.map_one, one_mul] at this
  linear_combination -this

lemma IsDerivationAlong.map_pow_succ {δ : A → E} (h : IsDerivationAlong φ δ) (a : A) :
    ∀ n : ℕ, δ (a ^ (n + 1)) = ((n + 1 : ℕ) : E) * φ a ^ n * δ a
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, h.2, map_pow_succ h a n, _root_.map_pow]
    push_cast
    ring

lemma derivationAlong_eq_pow {δ1 δ2 : A → E} (h1 : IsDerivationAlong φ δ1) (h2 : IsDerivationAlong φ δ2) (a : A) (ha : δ1 a = δ2 a) :
    ∀ n : ℕ, δ1 (a ^ n) = δ2 (a ^ n)
  | 0 => by simp [h1.map_one, h2.map_one]
  | n + 1 => by rw [pow_succ, h1.2, h2.2, derivationAlong_eq_pow h1 h2 a ha n, ha]

lemma derivationAlong_eq_of_mul {δ1 δ2 : A → E} (h1 : IsDerivationAlong φ δ1) (h2 : IsDerivationAlong φ δ2) (c y : A) (hc : δ1 c = δ2 c)
    (hcy : δ1 (c * y) = δ2 (c * y)) (hφ : φ c ≠ 0) : δ1 y = δ2 y := by
  rw [h1.2, h2.2, hc] at hcy
  exact mul_left_cancel₀ hφ (by linear_combination hcy)

end leib

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Polynomial Resolution Stages

theorem liftInValuationSpanStep_holds : LiftInValuationSpanStep := by
  intro E _ M _ Δ r hr ci v hH π π1 hπ1 ht Dt hE D1 hD1 Ov hOv θ hθ hL
  subst hr
  obtain ⟨hD, hw, hN, -, -, hY, hβ, hdec, hwa, -, -, hx, -⟩ := hH
  obtain ⟨h, hDc, -, -⟩ := hD1
  obtain ⟨η, hηO, hηθ⟩ := hL
  have hY' : ∀ l i, Δ.action (ci.transversalField l) (ci.contact i) = if l = i then 1 else 0 := fun l i => by
    simpa using hY l i
  have hβ' : ∀ t i, Δ.action (ci.β t) (ci.contact i) = 0 := fun t i => by simpa using hβ t i
  have hE' : ∀ i f, Dt i (algebraMap M ci.AdjoinRadicalAway f) = algebraMap M ci.AdjoinRadicalAway (Δ.derivation i f) := fun i f => by
    simpa [BlowupChartData.toAdjoinRadicalAway] using hE i f
  have hπO : ∀ f, π f ∈ Ov := fun f => by rw [← hπ1]; exact hOv _

  obtain ⟨c, d, hdO, hηdec⟩ : ∃ (c : Fin ci.numContacts → E) (d : Fin ci.complementRank → E), (∀ t, d t ∈ Ov) ∧
      ∀ j, η j = ∑ l, c l * π (ci.transversalField l j) + ∑ t, d t * π (ci.β t j) := by
    have hcd : ∀ i : Fin Δ.rank, ∃ cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
        (Pi.single i 1 : Fin Δ.rank → M) = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t :=
      fun i => (hdec (Pi.single i 1)).exists
    choose cd hcd using hcd
    refine ⟨fun l => ∑ i, η i * π ((cd i).1 l), fun t => ∑ i, η i * π ((cd i).2 t), ?_, ?_⟩
    · intro t
      exact Subring.sum_mem _ (fun i _ => mul_mem (hηO i) (hπO _))
    · intro j
      have e1 : η j = ∑ i, η i * π ((Pi.single i 1 : Fin Δ.rank → M) j) := by
        simp [Pi.single_apply]
      rw [e1]
      have e2 : ∀ i, π ((Pi.single i 1 : Fin Δ.rank → M) j) =
          ∑ l, π ((cd i).1 l) * π (ci.transversalField l j) + ∑ t, π ((cd i).2 t) * π (ci.β t j) := by
        intro i
        rw [hcd i]
        simp [Finset.sum_apply, _root_.map_sum]
      simp only [e2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hexp : ∀ f, ∑ i, η i * π (Δ.derivation i f) =
      ∑ l, c l * π (Δ.action (ci.transversalField l) f) + ∑ t, d t * π (Δ.action (ci.β t) f) := by
    intro f
    simp only [hηdec, DerivationDatum.action, _root_.map_sum, _root_.map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hc : ∀ l, c l = θ (π (ci.contact l)) := by
    intro l
    rw [← hηθ (ci.contact l), hexp]
    simp [hY', hβ']

  have hxm : ∀ l, ∃ m : ci.chartRing, m * ci.radicalInChart ^ (ci.scaledWeight l) = algebraMap M ci.chartRing (ci.contact l) := by
    intro l
    have hw0 : (ci.denominator : ℚ) ≠ 0 := by have : (0 : ℚ) < ci.denominator := by exact_mod_cast hw
                                              exact this.ne'
    have hxl : ci.contact l ∈ ci.reesIdeal (((ci.scaledWeight l : ℤ) : ℚ) / ci.denominator) := by
      have e : (((ci.scaledWeight l : ℤ) : ℚ) / ci.denominator) = 1 / ci.invariant l := by
        rw [Int.cast_natCast, hwa l, div_div, mul_comm, ← div_div, div_self hw0]
      rw [e]; exact hx l
    refine ⟨⟨ci.toAdjoinRadicalAway (ci.contact l) * ci.radicalZpow (-((ci.scaledWeight l : ℕ) : ℤ)), transform_mem_chartRing ci hw hxl⟩, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    rw [radicalZpow_neg_nat, mul_assoc, show ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) = ci.radical from rfl, ← mul_pow,
      radicalInv_mul_radical_eq_one, one_pow, mul_one]
    rfl
  set t := π1 ci.radicalInChart with ht_def
  have hcO : ∀ l, c l / t ^ ci.scaledWeight l ∈ Ov := by
    intro l
    obtain ⟨m, hm⟩ := hxm l
    have e : π (ci.contact l) = π1 m * t ^ ci.scaledWeight l := by rw [← hπ1, ← hm, _root_.map_mul, _root_.map_pow]
    obtain ⟨g, hg, hθg⟩ := hθ (π (ci.contact l)) (hπO _)
    have htw : t ^ ci.scaledWeight l ≠ 0 := pow_ne_zero _ ht
    rw [hc l, hθg, e, show π1 m * t ^ ci.scaledWeight l * g / t ^ ci.scaledWeight l = π1 m * g by field_simp]
    exact mul_mem (hOv m) hg

  let η' : Fin D1.rank → E := fun j => Fin.addCases (fun l => c l / t ^ ci.scaledWeight l) d (Fin.cast h j)
  have hη'O : ∀ j, η' j ∈ Ov := by
    intro j
    simp only [η']
    generalize Fin.cast h j = J
    induction J using Fin.addCases with
    | left l => simpa using hcO l
    | right t' => simpa using hdO t'
  let δ1 : ci.chartRing → E := fun m => ∑ j, η' j * π1 (D1.derivation j m)
  let δ2 : ci.chartRing → E := fun m => θ (π1 m)
  have hδ1 : IsDerivationAlong π1 δ1 := by
    constructor
    · intro a b
      simp only [δ1, _root_.map_add, mul_add, Finset.sum_add_distrib]
    · intro a b
      simp only [δ1, Derivation.leibniz, smul_eq_mul, _root_.map_add, _root_.map_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hδ2 : IsDerivationAlong π1 δ2 := by
    constructor
    · intro a b
      simp only [δ2, RingHom.map_add, map_add θ]
    · intro a b
      simp only [δ2, _root_.map_mul, Derivation.leibniz, smul_eq_mul]
      try ring

  have halg : ∀ f, δ1 (algebraMap M ci.chartRing f) = δ2 (algebraMap M ci.chartRing f) := by
    intro f
    have hι : ∀ g, ci.toAdjoinRadicalAway g = algebraMap M ci.AdjoinRadicalAway g := fun g => rfl
    have hsc : ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) = ci.radical := rfl
    have hDj : ∀ j, π1 (D1.derivation j (algebraMap M ci.chartRing f)) =
        Fin.addCases (fun l => t ^ ci.scaledWeight l * π (Δ.action (ci.transversalField l) f))
          (fun t' => π (Δ.action (ci.β t') f)) (Fin.cast h j) := by
      intro j
      have hcoe := hDc j (algebraMap M ci.chartRing f)
      generalize Fin.cast h j = J at hcoe ⊢
      induction J using Fin.addCases with
      | left l =>
        have e : D1.derivation j (algebraMap M ci.chartRing f) =
            ci.radicalInChart ^ ci.scaledWeight l * algebraMap M ci.chartRing (Δ.action (ci.transversalField l) f) := by
          apply Subtype.ext
          rw [hcoe, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
            Subalgebra.coe_algebraMap]
          simp only [BlowupChartData.actionLocal, BlowupChartData.chartBasis, Fin.addCases_left, hE', hι, hsc,
            DerivationDatum.action, _root_.map_sum, _root_.map_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [e, _root_.map_mul, _root_.map_pow, hπ1]
        simp only [Fin.addCases_left, ht_def]
      | right t' =>
        have e : D1.derivation j (algebraMap M ci.chartRing f) = algebraMap M ci.chartRing (Δ.action (ci.β t') f) := by
          apply Subtype.ext
          rw [hcoe, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
          simp only [BlowupChartData.actionLocal, BlowupChartData.chartBasis, Fin.addCases_right, hE', hι,
            DerivationDatum.action, _root_.map_sum, _root_.map_mul]
        rw [e, hπ1]
        simp
    show ∑ j, η' j * π1 (D1.derivation j (algebraMap M ci.chartRing f)) = θ (π1 (algebraMap M ci.chartRing f))
    rw [hπ1, ← hηθ f, hexp f]
    simp only [hDj, η']
    rw [Fintype.sum_equiv (finCongr h) _
      (fun J => Fin.addCases (fun l => c l / t ^ ci.scaledWeight l) d J *
        Fin.addCases (fun l => t ^ ci.scaledWeight l * π (Δ.action (ci.transversalField l) f)) (fun t' => π (Δ.action (ci.β t') f)) J)
      (fun j => by simp [finCongr_apply])]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by
      have htw : t ^ ci.scaledWeight l ≠ 0 := pow_ne_zero _ ht
      field_simp)

  have hs : δ1 ci.radicalInChart = δ2 ci.radicalInChart := by
    have hF : ci.radicalInChart ^ (ci.denominator * ci.exponent) = algebraMap M ci.chartRing ci.radicand := by
      apply Subtype.ext
      simp only [Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
      rw [show ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) = ci.radical from rfl, radical_pow_wN]
      rfl
    obtain ⟨n, hn⟩ : ∃ n, ci.denominator * ci.exponent = n + 1 := ⟨ci.denominator * ci.exponent - 1, by
      have := Nat.mul_pos (show 0 < ci.denominator by omega) (show 0 < ci.exponent by omega); omega⟩
    have hcast : ((n + 1 : ℕ) : E) ≠ 0 := by
      have hu := (hD.2.1 (n + 1) (by omega)).map π
      rw [_root_.map_natCast] at hu
      exact hu.ne_zero
    have key : ((n + 1 : ℕ) : E) * t ^ n * δ1 ci.radicalInChart = ((n + 1 : ℕ) : E) * t ^ n * δ2 ci.radicalInChart := by
      rw [← hδ1.map_pow_succ, ← hδ2.map_pow_succ, ← hn, hF]
      exact halg _
    exact mul_left_cancel₀ (mul_ne_zero hcast (pow_ne_zero _ ht)) key

  have key : ∀ x (hx : x ∈ Algebra.adjoin M ({ci.radical} ∪
      {y | ∃ q ∈ ci.idealGens, y = ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))})),
      δ1 (⟨x, hx⟩ : ci.chartRing) = δ2 (⟨x, hx⟩ : ci.chartRing) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨q, hq, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hs
      · have hm : ci.radicalInChart ^ q.2 * (⟨ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)), Algebra.subset_adjoin
            (Set.mem_union_right _ ⟨q, hq, rfl⟩)⟩ : ci.chartRing) = algebraMap M ci.chartRing q.1 := by
          apply Subtype.ext
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
          rw [show ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) = ci.radical from rfl, radicalZpow_neg_nat, mul_left_comm, ← mul_pow,
            radical_mul_radicalInv, one_pow, mul_one]
          rfl
        apply derivationAlong_eq_of_mul π1 hδ1 hδ2 (ci.radicalInChart ^ q.2)
        · exact derivationAlong_eq_pow π1 hδ1 hδ2 _ hs _
        · rw [hm]; exact halg _
        · rw [_root_.map_pow]; exact pow_ne_zero _ ht
    | algebraMap f =>
      exact halg f
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, add_mem hx hy⟩ : ci.chartRing) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, hδ1.1, hδ2.1, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, mul_mem hx hy⟩ : ci.chartRing) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [e, hδ1.2, hδ2.2, ihx, ihy]
  exact ⟨η', hη'O, fun m => key m.1 m.2⟩

end Foliation.AllRanks.Global.Stages

end
