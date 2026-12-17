import Foliation.AllRanks.Resolution.InvariantChartStatements
namespace Foliation.AllRanks.Resolution end Foliation.AllRanks.Resolution

noncomputable section

namespace Foliation.AllRanks.Resolution.Examples

open Polynomial Resolution

def derivativeDerivation : IntDerivation ℚ[X] := (derivative' : Derivation ℚ ℚ[X] ℚ[X]).restrictScalars ℤ

abbrev lineDatum (R : Ideal ℚ[X]) : DerivationDatum ℚ[X] := ⟨1, fun _ => derivativeDerivation, fun _ _ _ => 0, R⟩

abbrev lineDatumXSq : DerivationDatum ℚ[X] := lineDatum (Ideal.span {X ^ 2})

def spanX : Ideal ℚ[X] := Ideal.span {X}

lemma derivativeDerivation_apply (f : ℚ[X]) : derivativeDerivation f = derivative f := rfl

lemma lineDatum_act {R : Ideal ℚ[X]} (η : Fin 1 → ℚ[X]) (f : ℚ[X]) :
    (lineDatum R).action η f = η 0 * derivative f := by
  simp [DerivationDatum.action, derivativeDerivation_apply]

lemma lineDatum_brk {R : Ideal ℚ[X]} (η ζ : Fin 1 → ℚ[X]) :
    (lineDatum R).bracket η ζ = fun k => η 0 * derivative (ζ k) - ζ 0 * derivative (η k) := by
  funext k
  simp only [DerivationDatum.bracket]
  rw [lineDatum_act, lineDatum_act]
  simp

theorem lineDatum_isLieDatum (R : Ideal ℚ[X]) : (lineDatum R).IsLieDatum := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro n hn
    rw [← _root_.map_natCast Polynomial.C n]
    exact Polynomial.isUnit_C.mpr (by simpa using hn)
  · intro a b f
    rw [lineDatum_brk, lineDatum_act, lineDatum_act, lineDatum_act, lineDatum_act, lineDatum_act]
    simp only [derivative_mul, derivative_sub]
    ring

theorem lineDatumXSq_isLieDatum : lineDatumXSq.IsLieDatum := lineDatum_isLieDatum _

theorem spanX_isPrime : spanX.IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

theorem lineDatumXSq_R_le_spanX : lineDatumXSq.ideal ≤ spanX := by
  show Ideal.span {X ^ 2} ≤ Ideal.span {X}
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
  exact dvd_pow_self X two_ne_zero

theorem two_mem_lineDatumXSq_orderRatios : (2 : ℚ) ∈ lineDatumXSq.orderRatios (lineDatumXSq.fieldsVanishingOn []) (lineDatumXSq.stageGens spanX []) spanX := by
  refine ⟨X ^ 2, 1, 2, ?_, ?_, by norm_num⟩
  · exact ⟨Ideal.subset_span rfl, rfl⟩
  · refine ⟨lineDatumXSq.action (fun _ => 1) (lineDatumXSq.action (fun _ => 1) (X ^ 2)), ⟨fun _ => 1, by simp [DerivationDatum.fieldsVanishingOn], _,
      ⟨fun _ => 1, by simp [DerivationDatum.fieldsVanishingOn], X ^ 2, rfl, rfl⟩, rfl⟩, ?_⟩
    have h2 : lineDatumXSq.action (fun _ => 1) (lineDatumXSq.action (fun _ => 1) (X ^ 2)) = Polynomial.C 2 := by
      rw [lineDatum_act, lineDatum_act]
      simp only [one_mul, derivative_X_pow, derivative_mul, derivative_C, derivative_X]
      simp
    rw [h2, spanX, Ideal.mem_span_singleton, X_dvd_iff, coeff_C_zero]
    norm_num

theorem lineDatumXSq_hypotheses : lineDatumXSq.IsLieDatum ∧ spanX.IsPrime ∧ lineDatumXSq.ideal ≤ spanX ∧ lineDatumXSq.IsContactSystem spanX [] :=
  ⟨lineDatumXSq_isLieDatum, spanX_isPrime, lineDatumXSq_R_le_spanX, trivial⟩

abbrev trivialDatumX : DerivationDatum ℚ[X] := ⟨0, Fin.elim0, fun i => Fin.elim0 i, Ideal.span {X}⟩

abbrev chartInputRankZero : BlowupChartData ℚ[X] 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 1, 1, Fin.elim0, [(X, 1)], X⟩

lemma trivialDatumX_act_eq_zero (η : Fin 0 → ℚ[X]) (f : ℚ[X]) : trivialDatumX.action η f = 0 := by
  simp [DerivationDatum.action]

theorem trivialDatumX_isLieDatum : trivialDatumX.IsLieDatum := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro n hn
    rw [← _root_.map_natCast Polynomial.C n]
    exact Polynomial.isUnit_C.mpr (by simpa using hn)
  · intro a b f; simp [trivialDatumX_act_eq_zero]

lemma _root_.Foliation.AllRanks.Resolution.rees_mul_le_rees_add {M : Type*} [CommRing M] (S : Set (M × ℚ)) (e f : ℚ) :
    reesOfGens S e * reesOfGens S f ≤ reesOfGens S (e + f) := by
  unfold reesOfGens
  rw [Ideal.span_mul_span]
  apply Ideal.span_mono
  rintro _ ⟨y, ⟨l, hl, he, rfl⟩, z, ⟨l', hl', hf, rfl⟩, rfl⟩
  refine ⟨l ++ l', ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_append.mp hp with h | h; exacts [hl p h, hl' p h]
  · simp only [List.map_append, List.sum_append]; linarith
  · simp [List.map_append, List.prod_append]

lemma _root_.Foliation.AllRanks.Resolution.rees_le_rees_of_le' {M : Type*} [CommRing M] (S : Set (M × ℚ)) {e e' : ℚ} (h : e ≤ e') :
    reesOfGens S e' ≤ reesOfGens S e := by
  apply Ideal.span_mono
  rintro _ ⟨l, hl, he, rfl⟩
  exact ⟨l, hl, le_trans h he, rfl⟩

lemma _root_.Foliation.AllRanks.Resolution.rees_le_rees_of_forall_mem {M : Type*} [CommRing M] (S S' : Set (M × ℚ))
    (h : ∀ p ∈ S', p.1 ∈ reesOfGens S p.2) (e : ℚ) : reesOfGens S' e ≤ reesOfGens S e := by
  rw [reesOfGens, Ideal.span_le]
  rintro _ ⟨l, hl, he, rfl⟩
  have key : ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ S') →
      (l.map Prod.fst).prod ∈ reesOfGens S (l.map Prod.snd).sum := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact Ideal.subset_span ⟨[], by simp, le_refl _, rfl⟩
    | cons p l ih =>
      intro hl
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact rees_mul_le_rees_add S _ _ (Ideal.mul_mem_mul (h p (hl p (by simp)))
        (ih (fun q hq => hl q (by simp [hq]))))
  exact rees_le_rees_of_le' S he (key l hl)

lemma trivialDatumX_words_eq_or_eq_zero (G : Set (Fin trivialDatumX.rank → ℚ[X])) (g : ℚ[X]) (m : ℕ) (y : ℚ[X])
    (hy : y ∈ trivialDatumX.iteratedActions G g m) : y = g ∨ y = 0 := by
  cases m with
  | zero => exact Or.inl hy
  | succ m =>
    obtain ⟨θ, _, z, _, rfl⟩ := hy
    exact Or.inr (trivialDatumX_act_eq_zero θ z)

lemma eq_nil_of_trivialDatumX_isContactSystem (P : Ideal ℚ[X]) (hP : P.IsPrime) (xs : List ℚ[X]) (h : trivialDatumX.IsContactSystem P xs) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨_, _, _, θ, _, hθ⟩ := h
    exact absurd (by rw [trivialDatumX_act_eq_zero]; exact P.zero_mem) hθ

lemma trivialDatumX_orderRatios_eq_empty (P : Ideal ℚ[X]) (hR : trivialDatumX.ideal ≤ P) :
    trivialDatumX.orderRatios (trivialDatumX.fieldsVanishingOn []) (trivialDatumX.stageGens P []) P = ∅ := by
  ext ρ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨g, b, m, hg, ⟨y, hy, hyP⟩, -⟩
  rcases trivialDatumX_words_eq_or_eq_zero _ g m y hy with rfl | rfl
  · exact hyP (hR hg.1)
  · exact hyP P.zero_mem

lemma trivialDatumX_nextStageInvariant_nil_eq_top (P : Ideal ℚ[X]) (hR : trivialDatumX.ideal ≤ P) : trivialDatumX.nextStageInvariant P [] = ⊤ := by
  unfold DerivationDatum.nextStageInvariant DerivationDatum.nextInvariant
  rw [trivialDatumX_orderRatios_eq_empty P hR]
  simp only [dite_eq_right_iff]
  intro h
  obtain ⟨x, hx⟩ := h
  exact absurd hx.1 (Set.notMem_empty x)

lemma trivialDatumX_isCompleteContactSystem_nil (P : Ideal ℚ[X]) (hR : trivialDatumX.ideal ≤ P) : trivialDatumX.IsCompleteContactSystem P [] := ⟨trivial, trivialDatumX_nextStageInvariant_nil_eq_top P hR⟩

lemma trivialDatumX_inv_eq_nil (P : Ideal ℚ[X]) (hP : P.IsPrime) : trivialDatumX.invariantAt P = [] := by
  unfold DerivationDatum.invariantAt
  split_ifs with h
  · rw [eq_nil_of_trivialDatumX_isContactSystem P hP _ (Classical.choose_spec h).1]; rfl
  · rfl

lemma trivialDatumX_Jq_eq_J_nil (P : Ideal ℚ[X]) (hP : P.IsPrime) (hR : trivialDatumX.ideal ≤ P) : trivialDatumX.terminalReesAt P = trivialDatumX.terminalRees P [] := by
  unfold DerivationDatum.terminalReesAt
  split_ifs with h
  · rw [eq_nil_of_trivialDatumX_isContactSystem P hP _ (Classical.choose_spec h).1]
  · exact absurd ⟨[], trivialDatumX_isCompleteContactSystem_nil P hR⟩ h

lemma X_mem_chartInputRankZero_Jr : (X : ℚ[X]) ∈ chartInputRankZero.reesIdeal 1 := by
  refine Ideal.subset_span ⟨[(X, 1)], ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨X, 1, by simp, by norm_num⟩
  · simp
  · simp

lemma trivialDatumX_R_le_chartInputRankZero_Jr : ∀ f ∈ trivialDatumX.ideal, f ∈ chartInputRankZero.reesIdeal 1 := by
  intro f hf
  have : trivialDatumX.ideal ≤ chartInputRankZero.reesIdeal 1 := by
    show Ideal.span {X} ≤ chartInputRankZero.reesIdeal 1
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact X_mem_chartInputRankZero_Jr
  exact this hf

lemma trivialDatumX_filtrationEqAt_Jq (P : Ideal ℚ[X]) (hP : P.IsPrime) (hR : trivialDatumX.ideal ≤ P) :
    FiltrationEqAt P chartInputRankZero.reesIdeal (trivialDatumX.terminalReesAt P) := by
  rw [trivialDatumX_Jq_eq_J_nil P hP hR]
  have one_nmem : (1 : ℚ[X]) ∉ P := (Ideal.ne_top_iff_one P).mp hP.ne_top
  have h1 : ∀ p ∈ chartInputRankZero.reesGens, p.1 ∈ reesOfGens (trivialDatumX.coeffGens (trivialDatumX.fieldsVanishingOn []) (trivialDatumX.stageGens P []) (recipWithTop ⊤)) p.2 := by
    rintro p ⟨g, n, hg, rfl⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    refine Ideal.subset_span ⟨[(X, 1)], ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨X, 1, 0, ⟨Ideal.subset_span rfl, rfl⟩, rfl, ?_, by norm_num⟩
      simp
    · simp
    · simp
  have h2 : ∀ p ∈ trivialDatumX.coeffGens (trivialDatumX.fieldsVanishingOn []) (trivialDatumX.stageGens P []) (recipWithTop ⊤), p.1 ∈ chartInputRankZero.reesIdeal p.2 := by
    rintro ⟨y, d⟩ ⟨g, b, m, ⟨hgR, hb⟩, hy, hd, -⟩
    simp only at hy hd hb
    subst hb
    have hd1 : d = 1 := by rw [hd]; simp [recipWithTop]
    subst hd1
    rcases trivialDatumX_words_eq_or_eq_zero _ g m y hy with rfl | rfl
    · exact trivialDatumX_R_le_chartInputRankZero_Jr y hgR
    · exact (chartInputRankZero.reesIdeal 1).zero_mem
  refine ⟨fun e y hy => ⟨1, one_nmem, ?_⟩, fun e y hy => ⟨1, one_nmem, ?_⟩⟩
  · rw [one_mul]; exact rees_le_rees_of_forall_mem _ _ h1 e hy
  · rw [one_mul]; exact rees_le_rees_of_forall_mem _ _ h2 e hy

theorem chartInputRankZero_hyp : chartInputRankZero.ChartHypotheses trivialDatumX rfl [] := by
  refine ⟨trivialDatumX_isLieDatum, le_refl _, le_refl _, by simp, rfl, fun l => Fin.elim0 l,
    fun t => Fin.elim0 t, ?_, fun l => Fin.elim0 l, ?_, ?_, fun l => Fin.elim0 l, trivialDatumX_R_le_chartInputRankZero_Jr,
    fun i => Fin.elim0 i, ?_, ?_⟩
  · intro η
    refine ⟨(Fin.elim0, Fin.elim0), _root_.funext fun i => Fin.elim0 i, fun cd _ => ?_⟩
    exact Prod.ext (_root_.funext fun i => Fin.elim0 i) (_root_.funext fun i => Fin.elim0 i)
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨by norm_num, 1, by norm_num⟩
  · simpa using X_mem_chartInputRankZero_Jr
  · intro η _ e y _
    rw [trivialDatumX_act_eq_zero]; exact zero_mem _
  · intro P hP hR
    refine ⟨Or.inl (trivialDatumX_inv_eq_nil P hP), fun _ => ⟨trivialDatumX_filtrationEqAt_Jq P hP hR, ?_⟩, fun h => ?_⟩
    · have : chartInputRankZero.contactList = [] := by simp [BlowupChartData.contactList]
      rw [this]; exact trivialDatumX_isCompleteContactSystem_nil P hR
    · rw [trivialDatumX_inv_eq_nil P hP] at h
      exact absurd h (lt_irrefl _)

abbrev rationalsZeroDatum : DerivationDatum ℚ := ⟨0, Fin.elim0, fun i => Fin.elim0 i, (Ideal.span {(X : ℚ[X])}).map (evalRingHom 0)⟩

theorem rationalsZeroDatum_isLieDatum : rationalsZeroDatum.IsLieDatum := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro n hn; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
  · intro a b f; simp [DerivationDatum.action]

lemma eq_zero_of_mem_lineDatumX_G_X (η : Fin (lineDatum (Ideal.span {X})).rank → ℚ[X]) (h : η ∈ (lineDatum (Ideal.span {X})).fieldsVanishingOn [(X : ℚ[X])]) :
    η = 0 := by
  have h0 : η 0 = 0 := by
    have := h X (by simp)
    rw [lineDatum_act, derivative_X, mul_one] at this
    exact this
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk; exact h0

theorem lineDatumX_isRestriction_rationalsZeroDatum :
    IsRestrictionDatum (lineDatum (Ideal.span {X})) X (fun _ => 1) rationalsZeroDatum (evalRingHom 0) (fun _ => Fin.elim0) := by
  refine ⟨Ideal.subset_span rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [lineDatum_act, derivative_X, mul_one]
  · intro c; exact ⟨Polynomial.C c, by simp⟩
  · rw [Polynomial.ker_evalRingHom, _root_.map_zero, sub_zero]
  · intro η'; refine ⟨0, ?_, _root_.funext fun i => Fin.elim0 i⟩
    intro x _; simp [DerivationDatum.action]
  · intro η _ ζ _ f; funext i; exact Fin.elim0 i
  · intro η hη
    constructor
    · intro _; exact ⟨0, by intro x _; simp [DerivationDatum.action], by rw [eq_zero_of_mem_lineDatumX_G_X η hη]; simp⟩
    · intro _; funext i; exact Fin.elim0 i
  · intro η hη f
    rw [eq_zero_of_mem_lineDatumX_G_X η hη]
    simp [DerivationDatum.action]
  · intro η _ ζ _; funext i; exact Fin.elim0 i

abbrev lineDatumX : DerivationDatum ℚ[X] := lineDatum (Ideal.span {X})

lemma lineDatumX_words_zero_eq_or_eq_zero (g : ℚ[X]) (m : ℕ) (y : ℚ[X]) (hy : y ∈ lineDatumX.iteratedActions {η | η = 0} g m) :
    y = g ∨ y = 0 := by
  cases m with
  | zero => exact Or.inl hy
  | succ m =>
    obtain ⟨θ, hθ, z, _, rfl⟩ := hy
    right; simp only [Set.mem_setOf_eq] at hθ; subst hθ; simp [DerivationDatum.action]

lemma one_le_of_mem_lineDatumX_orderRatios : ∀ ρ ∈ lineDatumX.orderRatios (lineDatumX.fieldsVanishingOn []) (lineDatumX.stageGens spanX []) spanX, 1 ≤ ρ := by
  rintro ρ ⟨g, b, m, ⟨hg, hb⟩, ⟨y, hy, hyq⟩, rfl⟩
  simp only at hb; subst hb
  cases m with
  | zero =>
    have h' : y = g := hy
    subst h'; exact (hyq hg).elim
  | succ m => simp

lemma one_mem_lineDatumX_orderRatios : (1 : ℚ) ∈ lineDatumX.orderRatios (lineDatumX.fieldsVanishingOn []) (lineDatumX.stageGens spanX []) spanX := by
  refine ⟨X, 1, 1, ⟨Ideal.subset_span rfl, rfl⟩, ⟨lineDatumX.action (fun _ => 1) X, ⟨fun _ => 1, by simp [DerivationDatum.fieldsVanishingOn], X, rfl, rfl⟩, ?_⟩, by norm_num⟩
  rw [lineDatum_act]; simp [spanX, Ideal.mem_span_singleton, X_dvd_iff]

lemma lineDatumX_nextStageInvariant_nil_eq_one : lineDatumX.nextStageInvariant spanX [] = 1 := by
  have hl : IsLeast (lineDatumX.orderRatios (lineDatumX.fieldsVanishingOn []) (lineDatumX.stageGens spanX []) spanX) 1 := ⟨one_mem_lineDatumX_orderRatios, one_le_of_mem_lineDatumX_orderRatios⟩
  unfold DerivationDatum.nextStageInvariant DerivationDatum.nextInvariant
  rw [dif_pos ⟨1, hl⟩]
  have := Classical.choose_spec (⟨1, hl⟩ : ∃ ρ, IsLeast (lineDatumX.orderRatios (lineDatumX.fieldsVanishingOn []) (lineDatumX.stageGens spanX []) spanX) ρ)
  rw [this.unique hl]; rfl

theorem lineDatumX_isContactSystem_X : lineDatumX.IsContactSystem spanX (X :: []) := by
  refine ⟨trivial, by rw [lineDatumX_nextStageInvariant_nil_eq_one]; exact WithTop.coe_ne_top, ?_, ⟨fun _ => 1, by simp [DerivationDatum.fieldsVanishingOn], ?_⟩⟩
  · rw [lineDatumX_nextStageInvariant_nil_eq_one]
    refine Ideal.subset_span ⟨[(X, 1)], ?_, by simp [recipWithTop], by simp⟩
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨X, 1, 0, ⟨Ideal.subset_span rfl, rfl⟩, rfl, by simp [recipWithTop], by norm_num⟩
  · rw [lineDatum_act]; simp [spanX, Ideal.mem_span_singleton, X_dvd_iff]

lemma lineDatumX_G_singleton_eq_zero (y : ℚ[X]) (hy : derivative y ≠ 0) : lineDatumX.fieldsVanishingOn [y] = {η | η = 0} := by
  ext η; simp only [DerivationDatum.fieldsVanishingOn, List.mem_singleton, forall_eq, Set.mem_setOf_eq, lineDatum_act]
  constructor
  · intro h; funext i; have : i = 0 := Subsingleton.elim _ _; subst this
    exact (mul_eq_zero.mp h).resolve_right hy
  · rintro rfl; simp

lemma lineDatumX_nextStageInvariant_singleton_eq_top (y : ℚ[X]) (hc : lineDatumX.IsContactSystem spanX [y]) : lineDatumX.nextStageInvariant spanX [y] = ⊤ := by
  obtain ⟨-, -, -, θ, -, hθ⟩ := hc
  have hy : derivative y ≠ 0 := by
    intro h; apply hθ; rw [lineDatum_act, h, mul_zero]; exact Ideal.zero_mem spanX
  have hempty : lineDatumX.orderRatios (lineDatumX.fieldsVanishingOn [y]) (lineDatumX.stageGens spanX [y]) spanX = ∅ := by
    ext ρ; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨g, b, m, hgS, ⟨z, hz, hzq⟩, -⟩
    rw [lineDatumX_G_singleton_eq_zero y hy] at hz
    rcases lineDatumX_words_zero_eq_or_eq_zero g m z hz with rfl | rfl
    · obtain ⟨g0, b0, m0, ⟨hg0, hb0⟩, hw, hd, hpos⟩ := hgS
      simp only at hw hd hpos hb0
      have ha : lineDatumX.nextInvariant (lineDatumX.fieldsVanishingOn []) (lineDatumX.stageGens spanX []) spanX = 1 := lineDatumX_nextStageInvariant_nil_eq_one
      rw [ha] at hd
      have hm0 : m0 = 0 := by
        subst hb0; subst hd; simp [recipWithTop] at hpos; exact hpos
      subst hm0
      exact hzq (hw ▸ hg0)
    · exact hzq (Ideal.zero_mem spanX)
  unfold DerivationDatum.nextStageInvariant DerivationDatum.nextInvariant
  rw [hempty]; simp only [dite_eq_right_iff]; intro h; obtain ⟨x, hx⟩ := h; exact absurd hx.1 (Set.notMem_empty x)

theorem lineDatumX_isCompleteContactSystem_X : lineDatumX.IsCompleteContactSystem spanX (X :: []) := ⟨lineDatumX_isContactSystem_X, lineDatumX_nextStageInvariant_singleton_eq_top X lineDatumX_isContactSystem_X⟩

lemma length_le_one_of_lineDatumX_isContactSystem : ∀ xs, lineDatumX.IsContactSystem spanX xs → xs.length ≤ 1
  | [], _ => by simp
  | [_], _ => by simp
  | y :: z :: rest, h => by
    have h2 : lineDatumX.IsContactSystem spanX (z :: rest) := h.1
    have := length_le_one_of_lineDatumX_isContactSystem (z :: rest) h2
    have hr : rest = [] := by simpa using this
    subst hr
    exact absurd (lineDatumX_nextStageInvariant_singleton_eq_top z h2) h.2.1

theorem lineDatumX_inv_eq_one : lineDatumX.invariantAt spanX = [1] := by
  have key : ∀ xs, lineDatumX.IsCompleteContactSystem spanX xs → lineDatumX.invariantList spanX xs = [1] := by
    intro xs hs
    match xs, hs with
    | [], hs => exact absurd hs.2 (by rw [lineDatumX_nextStageInvariant_nil_eq_one]; exact WithTop.coe_ne_top)
    | [y], _ => simp [DerivationDatum.invariantList, lineDatumX_nextStageInvariant_nil_eq_one, untopOrZero]
    | y :: z :: rest, hs => exact absurd (length_le_one_of_lineDatumX_isContactSystem _ hs.1) (by simp)
  have hex : ∃ xs, lineDatumX.IsCompleteContactSystem spanX xs := Exists.intro (X :: []) lineDatumX_isCompleteContactSystem_X
  unfold DerivationDatum.invariantAt
  rw [dif_pos hex]
  exact key _ (Classical.choose_spec hex)

abbrev chartInputRankOne : BlowupChartData ℚ[X] 1 :=
  ⟨1, 0, fun _ => 1, fun _ => X, fun _ _ => 1, Fin.elim0, 1, 1, fun _ => 1, [(X, 1)], X⟩

lemma chartInputRankOne_reesGens_prod_sum (l : List (ℚ[X] × ℚ)) (hl : ∀ p ∈ l, p ∈ chartInputRankOne.reesGens) :
    (l.map Prod.fst).prod = X ^ l.length ∧ (l.map Prod.snd).sum = l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := ih (fun q hq => hl q (by simp [hq]))
    obtain ⟨g, n, hg, hp⟩ := hl p (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    subst hp
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, h1, h2]
    push_cast
    constructor
    · ring
    · norm_num; ring

lemma X_pow_mem_chartInputRankOne_Jr (m : ℕ) : (X : ℚ[X]) ^ m ∈ chartInputRankOne.reesIdeal m := by
  refine Ideal.subset_span ⟨List.replicate m (X, 1), ?_, ?_, ?_⟩
  · intro p hp
    rw [List.eq_of_mem_replicate hp]
    exact ⟨X, 1, by simp, by norm_num⟩
  · simp
  · simp

lemma X_mem_chartInputRankOne_Jr : (X : ℚ[X]) ∈ chartInputRankOne.reesIdeal 1 := by
  simpa using X_pow_mem_chartInputRankOne_Jr 1

lemma lineDatumX_R_le_chartInputRankOne_Jr : lineDatumX.ideal ≤ chartInputRankOne.reesIdeal 1 := by
  show Ideal.span {X} ≤ chartInputRankOne.reesIdeal 1
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact X_mem_chartInputRankOne_Jr

lemma derivative_mem_chartInputRankOne_Jr_sub_one (e : ℚ) (y : ℚ[X]) (hy : y ∈ chartInputRankOne.reesIdeal e) : derivative y ∈ chartInputRankOne.reesIdeal (e - 1) := by
  have hanti : chartInputRankOne.reesIdeal e ≤ chartInputRankOne.reesIdeal (e - 1) := rees_le_rees_of_le' _ (by linarith)
  unfold BlowupChartData.reesIdeal reesOfGens at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, he, rfl⟩ := hz
    obtain ⟨hprod, hsum⟩ := chartInputRankOne_reesGens_prod_sum l hl
    rw [hprod]
    rw [hsum] at he
    cases hn : l.length with
    | zero => simp
    | succ k =>
      rw [derivative_X_pow]
      apply Ideal.mul_mem_left
      have hk : (X : ℚ[X]) ^ (k + 1 - 1) ∈ chartInputRankOne.reesIdeal k := by simpa using X_pow_mem_chartInputRankOne_Jr k
      refine rees_le_rees_of_le' _ ?_ hk
      rw [hn] at he
      push_cast at he
      linarith
  | zero => simp
  | add a b _ _ ha hb => rw [derivative_add]; exact add_mem ha hb
  | smul a z hz ih =>
    rw [smul_eq_mul, derivative_mul]
    refine add_mem (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ih)
    exact hanti hz

lemma lineDatumX_hasDegree_chartInputRankOne_Jr_one (η : Fin 1 → ℚ[X]) : lineDatumX.HasDegree chartInputRankOne.reesIdeal η 1 := by
  intro e y hy
  rw [lineDatum_act]
  exact Ideal.mul_mem_left _ _ (derivative_mem_chartInputRankOne_Jr_sub_one e y hy)

lemma spanX_isMaximal : spanX.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X

lemma eq_spanX_of_isPrime_of_R_le (P : Ideal ℚ[X]) (hP : P.IsPrime) (hR : lineDatumX.ideal ≤ P) : P = spanX :=
  (spanX_isMaximal.eq_of_le hP.ne_top hR).symm

lemma chartInputRankOne_xs_eq : chartInputRankOne.contactList = X :: [] := by
  simp [BlowupChartData.contactList]

lemma lineDatumX_filtrationEqAt_Jq : FiltrationEqAt spanX chartInputRankOne.reesIdeal (lineDatumX.terminalReesAt spanX) := by
  have hex : ∃ xs, lineDatumX.IsCompleteContactSystem spanX xs := ⟨X :: [], lineDatumX_isCompleteContactSystem_X⟩
  unfold DerivationDatum.terminalReesAt
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  generalize Classical.choose hex = xs at hs ⊢
  have one_nmem : (1 : ℚ[X]) ∉ spanX := (Ideal.ne_top_iff_one spanX).mp spanX_isPrime.ne_top
  match xs, hs with
  | [], hs => exact absurd hs.2 (by rw [lineDatumX_nextStageInvariant_nil_eq_one]; exact WithTop.coe_ne_top)
  | y :: z :: rest, hs => exact absurd (length_le_one_of_lineDatumX_isContactSystem _ hs.1) (by simp)
  | y :: [], hs =>
    have hc := hs.1
    have hy : derivative y ≠ 0 := by
      obtain ⟨-, -, -, θ, -, hθ⟩ := hc
      intro h; apply hθ; rw [lineDatum_act, h, mul_zero]; exact Ideal.zero_mem spanX
    have h1 : ∀ p ∈ chartInputRankOne.reesGens,
        p.1 ∈ reesOfGens (lineDatumX.coeffGens (lineDatumX.fieldsVanishingOn (y :: [])) (lineDatumX.stageGens spanX (y :: [])) (recipWithTop ⊤)) p.2 := by
      rintro p ⟨g, n, hg, rfl⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      refine Ideal.subset_span ⟨[(X, 1)], ?_, by simp, by simp⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      have hS : ((X : ℚ[X]), (1 : ℚ)) ∈ lineDatumX.stageGens spanX (y :: []) := by
        refine ⟨X, 1, 0, ⟨Ideal.subset_span rfl, rfl⟩, rfl, by simp, by norm_num⟩
      exact ⟨X, 1, 0, hS, rfl, by simp [recipWithTop], by norm_num⟩
    have h2 : ∀ p ∈ lineDatumX.coeffGens (lineDatumX.fieldsVanishingOn (y :: [])) (lineDatumX.stageGens spanX (y :: [])) (recipWithTop ⊤), p.1 ∈ chartInputRankOne.reesIdeal p.2 := by
      rintro ⟨z, d⟩ ⟨g, b, m, hgS, hz, hd, hpos⟩
      simp only at hz hd hpos
      rw [lineDatumX_G_singleton_eq_zero y hy] at hz
      obtain ⟨g0, b0, m0, ⟨hg0, hb0⟩, hw, hd0, hpos0⟩ := hgS
      simp only at hw hd0 hpos0 hb0
      have ha : lineDatumX.nextInvariant (lineDatumX.fieldsVanishingOn []) (lineDatumX.stageGens spanX []) spanX = 1 := lineDatumX_nextStageInvariant_nil_eq_one
      rw [ha] at hd0
      have hm0 : m0 = 0 := by
        subst hb0; subst hd0; simp [recipWithTop] at hpos0; exact hpos0
      subst hm0
      have hgR : g ∈ lineDatumX.ideal := by have h' : g = g0 := hw; rw [h']; exact hg0
      have hb : b = 1 := by rw [hd0, hb0]; simp
      have hd1 : d = 1 := by rw [hd, hb]; simp [recipWithTop]
      subst hd1
      rcases lineDatumX_words_zero_eq_or_eq_zero g m z hz with rfl | rfl
      · exact lineDatumX_R_le_chartInputRankOne_Jr hgR
      · exact (chartInputRankOne.reesIdeal 1).zero_mem
    refine ⟨fun e y hy => ⟨1, one_nmem, ?_⟩, fun e y hy => ⟨1, one_nmem, ?_⟩⟩
    · rw [one_mul]; exact rees_le_rees_of_forall_mem _ _ h1 e hy
    · rw [one_mul]; exact rees_le_rees_of_forall_mem _ _ h2 e hy

theorem chartInputRankOne_hyp : chartInputRankOne.ChartHypotheses lineDatumX rfl [1] := by
  refine ⟨lineDatum_isLieDatum _, le_refl _, le_refl _, by simp, rfl, ?_, fun t => Fin.elim0 t, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l i
    have hl : l = 0 := Subsingleton.elim _ _
    have hi : i = 0 := Subsingleton.elim _ _
    subst hl; subst hi
    rw [lineDatum_act]; simp
  · intro η
    refine ⟨(fun _ => η 0, Fin.elim0), ?_, ?_⟩
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi; simp
    · rintro ⟨c, d⟩ hcd
      have h0 := congrFun hcd 0
      simp at h0
      refine Prod.ext (_root_.funext fun l => ?_) (_root_.funext fun t => Fin.elim0 t)
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl; simp [h0]
  · intro l; simp
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨by norm_num, 1, by norm_num⟩
  · simpa using X_mem_chartInputRankOne_Jr
  · intro l; simpa using X_mem_chartInputRankOne_Jr
  · intro f hf; exact lineDatumX_R_le_chartInputRankOne_Jr hf
  · intro i η _
    show lineDatumX.HasDegree chartInputRankOne.reesIdeal η (1 / 1)
    rw [div_one]; exact lineDatumX_hasDegree_chartInputRankOne_Jr_one η
  · intro η hη e y _
    rw [chartInputRankOne_xs_eq] at hη
    have h0 : η 0 = 0 := by
      have := hη X (by simp)
      rw [lineDatum_act, derivative_X, mul_one] at this
      exact this
    rw [lineDatum_act, h0, zero_mul]; exact zero_mem _
  · intro P hP hR
    have hPq := eq_spanX_of_isPrime_of_R_le P hP hR
    subst hPq
    refine ⟨Or.inl lineDatumX_inv_eq_one, fun _ => ⟨lineDatumX_filtrationEqAt_Jq, ?_⟩, fun h => ?_⟩
    · rw [chartInputRankOne_xs_eq]; exact lineDatumX_isCompleteContactSystem_X
    · rw [lineDatumX_inv_eq_one] at h
      exact absurd h (lt_irrefl _)

end Foliation.AllRanks.Resolution.Examples

end
