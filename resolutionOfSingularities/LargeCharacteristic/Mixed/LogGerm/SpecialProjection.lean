import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Mixed.LogGerm.Defs
import LargeCharacteristic.Mixed.LogGerm.SpecialBase
import LargeCharacteristic.Mixed.LogGerm.MuDecomposition
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.Mixed.LogGerm.ClassDDComponents
import LargeCharacteristic.Mixed.LogGerm.LocalMuSum
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.ClassDD
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Mixed.LogGerm.BasicMu
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Invariant.SepParamFinite
import LargeCharacteristic.Mixed.LogGerm.StratumInv
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.LocalInvariant.RootIdeal
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Mixed.LogGerm.SolveCoreSteps
import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.LocalInvariant.ImprovementSteps
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section SpecialProjection

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

def logSpecialIdeal (e : Fin s → D) (y : Ideal D) : Ideal D :=
  (Ideal.span (e '' {j | e j ∈ y})).radical

theorem logSpecialIdeal_le (e : Fin s → D) (y : Ideal D) [hy : y.IsPrime] :
    logSpecialIdeal e y ≤ y := by
  refine (Ideal.radical_le_radical_iff.mpr ?_).trans (hy.isRadical.radical).le
  refine (Ideal.span_le.mpr ?_).trans Ideal.le_radical
  rintro _ ⟨j, hj, rfl⟩
  exact hj

abbrev logSpecialQuot (e : Fin s → D) (y : Ideal D) : Type u := D ⧸ logSpecialIdeal e y

instance logSpecialQuot.nontrivial (e : Fin s → D) (y : Ideal D) [y.IsPrime] :
    Nontrivial (logSpecialQuot e y) :=
  Ideal.Quotient.nontrivial_iff.mpr fun h =>
    Ideal.IsPrime.ne_top inferInstance (top_le_iff.mp (h ▸ logSpecialIdeal_le e y))

instance logSpecialQuot.isLocalRing (e : Fin s → D) (y : Ideal D) [y.IsPrime] :
    IsLocalRing (logSpecialQuot e y) :=
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

def logSpecialPrime (e : Fin s → D) (y : Ideal D) : Ideal (logSpecialQuot e y) :=
  y.map (Ideal.Quotient.mk _)

instance logSpecialPrime.isPrime (e : Fin s → D) (y : Ideal D) [y.IsPrime] :
    (logSpecialPrime e y).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact logSpecialIdeal_le e y)

abbrev logSpecialCompletion (e : Fin s → D) (y : Ideal D) [y.IsPrime] : Type u :=
  logCompletion (Localization.AtPrime (logSpecialPrime e y))

private theorem logSpecialProj_nc_natWeight (q : ℚ) (hq : 0 ≤ q) {N : ℕ} (hN : q.den ∣ N) :
    ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (q : ℝ) := by
  obtain ⟨c, rfl⟩ := hN
  refine ⟨c * q.num.toNat, ?_⟩
  have h1 : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  have h2 : ((c * q.num.toNat : ℕ) : ℚ) = ((q.den * c : ℕ) : ℚ) * q := by
    push_cast
    rw [show ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) by norm_cast, h1,
      ← Rat.mul_den_eq_num q]
    ring
  exact_mod_cast h2

private theorem logSpecialProj_nc_pow_mem {R : Type*} [CommRing R] [IsReduced R]
    [IsNoetherianRing R] {a : ℕ} (z : Fin a → R) (w : Fin a → ℚ) (hw : ∀ j, 0 ≤ w j) {g : R}
    (hg : g ∈ valuativeLevel z (fun j => (w j : ℝ)) 1) :
    ∃ m : ℕ, g ^ m ∈ Ideal.span (Set.range z) := by
  set N : ℕ := ∏ j, (w j).den with hNdef
  have hN : 0 < N := Finset.prod_pos fun j _ => (w j).den_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : ∀ j, ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (w j : ℝ) := fun j =>
    logSpecialProj_nc_natWeight (w j) (hw j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  choose nn hnn using hnn
  have h2 : g ∈ valuativeLevel z (fun j => (nn j : ℝ)) N := by
    have e1 : (fun j => (nn j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
      funext j
      rw [hnn j, Pi.smul_apply, smul_eq_mul]
    rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
    exact hg
  obtain ⟨m, c, -, hc, heq⟩ := (valuativeLevel_iff_equation z nn N g).1 h2
  refine ⟨m, ?_⟩
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
  have hl1 : 1 ≤ l * N := Nat.mul_pos (Finset.mem_Icc.1 hl).1 hN
  refine (show valuativeMonomialIdeal z nn (l * N) ≤ Ideal.span (Set.range z) from ?_) (hc l)
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  have hpos : 0 < ∑ i, nn i * β i := lt_of_lt_of_le hl1 hβ
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hbi : β i ≠ 0 := (mul_ne_zero_iff.1 hi).2
  obtain ⟨c', hc'⟩ := (dvd_pow_self (z i) hbi).trans
    (Finset.dvd_prod_of_mem (fun j => z j ^ β j) (Finset.mem_univ i))
  rw [SetLike.mem_coe, hc']
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem logSpecialProj_exists [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) {N : ℕ} (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {u : Fin f → D} {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w) :
    ∃ φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y,
      IsProjection (logSpecialQuot e y) φ ∧ IsTorsionFreeVia (logSpecialQuot e y) φ ∧
      (∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j)) ∧
      (∀ k, φ (MvPowerSeries.X (Sum.inl (Sum.inr k))) = Ideal.Quotient.mk _ (u k)) ∧
      (∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j)) ∧
      Function.Surjective (MvPolynomial.eval₂Hom φ fun i => Ideal.Quotient.mk _ (x i)) := by
  classical
  have := hD.isAdicComplete
  set I := logSpecialIdeal e y with hIdef
  set π : D →+* logSpecialQuot e y := Ideal.Quotient.mk I with hπ
  set p := ringChar (ResidueField D) with hp
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  obtain ⟨j₀, hj₀⟩ := hJ
  have heI : ∀ j, e j ∈ y → π (e j) = 0 := fun j hj =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.subset_span ⟨j, hj, rfl⟩))
  have hpI : ((p : ℕ) : D) ∈ I := by
    rcases hD.vertical with h0 | ⟨-, hpe⟩
    · rw [h0]
      exact I.zero_mem
    · refine Ideal.le_radical (Ideal.span_mono ?_ (hpe j₀))
      rw [Set.singleton_subset_iff]
      exact ⟨j₀, hj₀, rfl⟩
  have hIne : I ≠ ⊤ := fun h =>
    (inferInstance : y.IsPrime).ne_top (top_le_iff.mp (h ▸ logSpecialIdeal_le e y))
  have : IsAdicComplete (maximalIdeal (logSpecialQuot e y)) (logSpecialQuot e y) :=
    sepFinite_quotient_isAdicComplete _ hIne
  have : CharP (logSpecialQuot e y) p := (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2
    (by rw [← map_natCast π]; exact Ideal.Quotient.eq_zero_iff_mem.2 hpI)
  have : CharP (ResidueField (logSpecialQuot e y)) p :=
    (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2
      (by rw [← map_natCast (residue (logSpecialQuot e y)), CharP.cast_eq_zero, map_zero])
  have : IsReduced (logSpecialQuot e y) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := logSpecialQuot e y)
  let tσ : (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y} → logSpecialQuot e y :=
    Sum.elim (Sum.elim (fun j => π (Y j)) (fun k => π (u k))) (fun j => π (e j.1))
  set ε := Fintype.equivFin ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) with hε
  set n := Fintype.card ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) with hn
  let t : Fin n → logSpecialQuot e y := fun k => tσ (ε.symm k)
  have hrange : Set.range t = Set.range tσ := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨ε k, by simp [t]⟩
  have hmax : (maximalIdeal D).map π = maximalIdeal (logSpecialQuot e y) :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hspan : Ideal.span (Set.range (fun i => π (x i)) ∪ Set.range t) =
      maximalIdeal (logSpecialQuot e y) := by
    rw [← hmax, ← hL.1, Ideal.map_span, hrange]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩)
      · exact Ideal.subset_span ⟨x i, Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), rfl⟩
      · rcases k with (j | k) | ⟨j, hj⟩
        · exact Ideal.subset_span ⟨Y j, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), rfl⟩
        · exact Ideal.subset_span ⟨u k, Or.inl (Or.inr ⟨k, rfl⟩), rfl⟩
        · exact Ideal.subset_span ⟨e j, Or.inr ⟨j, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩
      · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      · exact Ideal.subset_span (Or.inr ⟨Sum.inl (Sum.inl j), rfl⟩)
      · exact Ideal.subset_span (Or.inr ⟨Sum.inl (Sum.inr k), rfl⟩)
      · by_cases hj : e j ∈ y
        · rw [SetLike.mem_coe, heI j hj]
          exact zero_mem _
        · exact Ideal.subset_span (Or.inr ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

  have hYe : Ideal.span (Set.range Y ∪ Set.range e) ≤
      (Ideal.span (Set.range t)).radical.comap π := by
    rw [Ideal.span_le]
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Ideal.le_radical (by rw [hrange]; exact Ideal.subset_span ⟨Sum.inl (Sum.inl j), rfl⟩)
    · by_cases hj : e j ∈ y
      · rw [SetLike.mem_coe, Ideal.mem_comap, heI j hj]
        exact zero_mem _
      · exact Ideal.le_radical (by rw [hrange]; exact Ideal.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩)
  have hxrad : ∀ i, x i ∈ (Ideal.span (Set.range Y ∪ Set.range e)).radical := by
    intro i
    have : IsReduced (logStratum D e) := logStratumInv_isReduced
    obtain ⟨k, hk⟩ := logSpecialProj_nc_pow_mem (fun j => logStratumMk D e (Y j)) w
      (fun j => (hL.2.2.1 j).1.le) (hL.2.2.2.2 i)
    have hk' : x i ^ k ∈ Ideal.comap (logStratumMk D e)
        ((Ideal.span (Set.range Y)).map (logStratumMk D e)) := by
      rw [Ideal.mem_comap, map_pow, Ideal.map_span, ← Set.range_comp]
      exact hk
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hk'
    suffices hk2 : x i ^ k ∈ (Ideal.span (Set.range Y ∪ Set.range e)).radical by
      obtain ⟨r, hr⟩ := hk2
      exact ⟨k * r, by rw [pow_mul]; exact hr⟩
    refine (show Ideal.span (Set.range Y) ⊔ Ideal.comap (logStratumMk D e) ⊥ ≤
        (Ideal.span (Set.range Y ∪ Set.range e)).radical from sup_le ?_ ?_) hk'
    · exact (Ideal.span_mono Set.subset_union_left).trans Ideal.le_radical
    · rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact Ideal.radical_mono (Ideal.span_mono Set.subset_union_right)
  have hnil : ∀ i, ∃ r : ℕ, π (x i) ^ r ∈ Ideal.span (Set.range t) := by
    intro i
    have h1 : (Ideal.span (Set.range Y ∪ Set.range e)).radical ≤
        (Ideal.span (Set.range t)).radical.comap π := by
      rw [Ideal.comap_radical]
      refine Ideal.radical_le_radical_iff.mpr ?_
      rw [← Ideal.comap_radical]
      exact hYe
    exact h1 (hxrad i)

  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal (logSpecialQuot e y) := by
    have ht : ∀ k, t k ∈ maximalIdeal (logSpecialQuot e y) := fun k => by
      rw [← hspan]
      exact Ideal.subset_span (Or.inr ⟨k, rfl⟩)
    refine le_antisymm ?_ ?_
    · rw [← (maximalIdeal.isMaximal _).isPrime.radical]
      exact Ideal.radical_mono (Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ht k))
    · rw [← hspan, Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩)
      · exact hnil i
      · exact Ideal.le_radical (Ideal.subset_span ⟨k, rfl⟩)

  set Jf := Finset.univ.filter fun j => e j ∈ y with hJf
  have hcardJ : n + Jf.card = a + f + s := by
    have h1 : Fintype.card {j // e j ∉ y} = s - Jf.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
    have h2 : Jf.card ≤ s := by
      simpa using Finset.card_le_univ Jf
    rw [hn, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, h1]
    omega
  have hdimD : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞) := hL.2.1
  have hspanJ : Ideal.span (e '' (Jf : Set (Fin s))) = Ideal.span (e '' {j | e j ∈ y}) := by
    congr 2
    ext j
    simp [Jf]
  have hPdim : ∀ P ∈ minimalPrimes (logSpecialQuot e y),
      ringKrullDim (logSpecialQuot e y ⧸ P) = ((n : ℕ) : WithBot ℕ∞) := by
    intro P hP
    have hQ : P.comap π ∈ (Ideal.span (e '' (Jf : Set (Fin s)))).minimalPrimes := by
      rw [hspanJ, ← Ideal.radical_minimalPrimes, Ideal.minimalPrimes_eq_comap]
      exact ⟨P, hP, rfl⟩
    have hdQ := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD Jf hQ
    have hIQ : I ≤ P.comap π := fun z hz => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hz]
      exact P.zero_mem
    have hmapP : (P.comap π).map π = P :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P
    have e1 : ringKrullDim (logSpecialQuot e y ⧸ P) = ringKrullDim (D ⧸ P.comap π) := by
      have := DoubleQuot.quotQuotEquivQuotOfLE hIQ
      rw [hmapP] at this
      exact ringKrullDim_eq_of_ringEquiv this
    have e2 : ringKrullDim (D ⧸ P.comap π) = ((n : ℕ) : WithBot ℕ∞) := by
      rw [hdimD, ← hcardJ] at hdQ
      generalize ringKrullDim (D ⧸ P.comap π) = X at hdQ ⊢
      induction X using WithBot.recBotCoe with
      | bot =>
        rw [WithBot.bot_add] at hdQ
        exact absurd hdQ WithBot.bot_ne_coe
      | coe X =>
        induction X using ENat.recTopCoe with
        | top =>
          exfalso
          have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((Jf.card : ℕ) : WithBot ℕ∞) =
              (((⊤ + Jf.card : ℕ∞)) : WithBot ℕ∞) := rfl
          rw [h3] at hdQ
          have h4 : ((⊤ + Jf.card : ℕ∞)) = ((n + Jf.card : ℕ) : ℕ∞) := WithBot.coe_injective hdQ
          rw [top_add] at h4
          exact ENat.top_ne_natCast _ h4
        | coe k =>
          have h4 : k + Jf.card = n + Jf.card := by exact_mod_cast hdQ
          have h5 : k = n := by omega
          subst h5
          rfl
    rw [e1, e2]
  have hge : ((n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (logSpecialQuot e y) := by
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (R := logSpecialQuot e y) (I := ⊥) bot_ne_top
    rw [← hPdim P hP]
    exact ringKrullDim_quotient_le P
  have hle : ringKrullDim (logSpecialQuot e y) ≤ ((n : ℕ) : WithBot ℕ∞) := by
    have hmin : maximalIdeal (logSpecialQuot e y) ∈ (Ideal.span (Set.range t)).minimalPrimes := by
      refine ⟨⟨(maximalIdeal.isMaximal _).isPrime, ?_⟩, fun q hq _ => ?_⟩
      · rw [← hrad]
        exact Ideal.le_radical
      · rw [← hrad]
        exact (Ideal.IsPrime.radical_le_iff hq.1).mpr hq.2
    have h1 := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ hmin
    have hfg : (Ideal.span (Set.range t)).FG := Submodule.fg_span (Set.finite_range t)
    have h2 : (Ideal.span (Set.range t)).spanRank.toENat =
        ((Ideal.span (Set.range t)).spanFinrank : ℕ∞) := by
      rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr hfg, map_natCast]
    have h3 : (Ideal.span (Set.range t)).spanFinrank ≤ n := by
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range t)).trans ?_
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    have h4 : (maximalIdeal (logSpecialQuot e y)).height ≤ (n : ℕ∞) := by
      rw [h2] at h1
      exact h1.trans (by exact_mod_cast h3)
    exact_mod_cast h4
  have hdimJ : ringKrullDim (logSpecialQuot e y) = ((n : ℕ) : WithBot ℕ∞) := le_antisymm hle hge
  obtain ⟨Φ, hΦC, hΦX, hΦ, hsurj⟩ := Descent.liftProjection_exists_projection ι hι hdimJ t
    (fun i => π (x i)) hspan hnil
  let ren : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
      →+* MvPowerSeries (Fin n) (ResidueField (logSpecialQuot e y)) :=
    (MvPowerSeries.renameEquiv (ResidueField (logSpecialQuot e y)) ε).toRingEquiv.toRingHom
  have hrenX : ∀ k, ren (MvPowerSeries.X k) = MvPowerSeries.X (ε k) := fun k => by
    simp [ren, MvPowerSeries.rename_X]
  have hrenC : ∀ c, ren (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by
    simp [ren, MvPowerSeries.rename_C]
  have hrenbij : Function.Bijective ren :=
    (MvPowerSeries.renameEquiv (ResidueField (logSpecialQuot e y)) ε).bijective
  have hφX : ∀ k, (Φ.comp ren) (MvPowerSeries.X k) = tσ k := fun k => by
    rw [RingHom.comp_apply, hrenX, hΦX]
    simp [t]
  have hfin : (Φ.comp ren).Finite :=
    hΦ.finite.comp (RingHom.Finite.of_surjective ren hrenbij.2)
  have hinj : Function.Injective (Φ.comp ren) := hΦ.injective.comp hrenbij.1
  have hproj : IsProjection (logSpecialQuot e y) (Φ.comp ren) :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := fun c => by
        rw [RingHom.comp_apply, hrenC]
        exact hΦ.residue_apply_C c
      finite := hfin }
  refine ⟨Φ.comp ren, hproj, ?_, fun j => hφX _, fun k => hφX _, fun j => hφX _, ?_⟩
  ·
    have : IsDomain (MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
        (ResidueField (logSpecialQuot e y))) := NoZeroDivisors.to_isDomain _
    have hV : ringKrullDim (MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
        (ResidueField (logSpecialQuot e y))) = ((n : ℕ) : WithBot ℕ∞) := by
      rw [ringKrullDim_mvPowerSeries]
    intro v d hvd
    by_contra hne
    obtain ⟨hv, hd⟩ := not_or.mp hne
    obtain ⟨P, hP, hdP⟩ : ∃ P ∈ minimalPrimes (logSpecialQuot e y), d ∉ P := by
      by_contra hall
      push Not at hall
      apply hd
      have hmem : d ∈ (⊥ : Ideal (logSpecialQuot e y)).radical :=
        (Ideal.sInf_minimalPrimes (I := (⊥ : Ideal (logSpecialQuot e y)))).le
          (Ideal.mem_sInf.2 fun q hq => hall q hq)
      obtain ⟨k, hk⟩ := hmem
      exact IsReduced.eq_zero d ⟨k, Ideal.mem_bot.1 hk⟩
    have hPp : P.IsPrime := hP.1.1
    have hΦv : (Φ.comp ren) v ∈ P :=
      (hPp.mem_or_mem (by rw [hvd]; exact P.zero_mem)).resolve_right hdP
    have hq : P.comap (Φ.comp ren) ≠ ⊥ := fun h => hv (by
      have : v ∈ P.comap (Φ.comp ren) := hΦv
      rwa [h, Ideal.mem_bot] at this)
    let θ := Ideal.quotientMap P (Φ.comp ren) le_rfl
    have hθinj : Function.Injective θ := Ideal.quotientMap_injective
    have hθfin : θ.Finite := by
      refine RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (P.comap (Φ.comp ren))) ?_
      have hc : θ.comp (Ideal.Quotient.mk (P.comap (Φ.comp ren))) =
          (Ideal.Quotient.mk P).comp (Φ.comp ren) := RingHom.ext fun z => rfl
      rw [hc]
      exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hfin
    let := θ.toAlgebra
    have : Module.Finite _ _ := hθfin
    have : Algebra.IsIntegral (MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
        (ResidueField (logSpecialQuot e y)) ⧸ P.comap (Φ.comp ren))
        (logSpecialQuot e y ⧸ P) := Algebra.IsIntegral.of_finite _ _
    have h1 := ringKrullDim_eq_of_isIntegral hθinj
    have h2 := ringKrullDim_quotient_lt (P.comap (Φ.comp ren)) hq
      (by rw [hV]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    rw [h1, hPdim P hP, hV] at h2
    exact lt_irrefl _ h2
  ·
    intro z
    obtain ⟨Q, hQ⟩ := hsurj z
    refine ⟨MvPolynomial.map
      (MvPowerSeries.renameEquiv (ResidueField (logSpecialQuot e y)) ε).symm.toRingEquiv.toRingHom
      Q, ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, ← hQ, MvPolynomial.coe_eval₂Hom]
    congr 1
    ext c
    simp [ren]

private theorem logSpecialProj_sp2_image_eq (e : Fin s → D) (y : Ideal D) :
    e '' {j | e j ∈ y} = e '' ((Finset.univ.filter fun j => e j ∈ y : Finset (Fin s)) : Set (Fin s)) := by
  simp

private theorem logSpecialProj_sp2_cancel {a b : WithBot ℕ∞} {n : ℕ}
    (h : a + (n : WithBot ℕ∞) = b + (n : WithBot ℕ∞)) : a = b := by
  induction a using WithBot.recBotCoe with
  | bot =>
    induction b using WithBot.recBotCoe with
    | bot => rfl
    | coe b =>
      rw [← WithBot.coe_natCast, ← WithBot.coe_add] at h
      exact absurd h WithBot.bot_ne_coe
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe b =>
      have h' : a + (n : ℕ∞) = b + (n : ℕ∞) := by exact_mod_cast h
      exact congrArg _ ((ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top n)) h')

private theorem logSpecialProj_sp2_dim_le (hD : IsLogGerm D e p₀ N₀) (J : Finset (Fin s)) :
    ringKrullDim (D ⧸ Ideal.span (e '' (J : Set (Fin s)))) + (J.card : WithBot ℕ∞) ≤
      ringKrullDim D := by
  classical
  have := hD.isNoetherianRing
  set I := Ideal.span (e '' (J : Set (Fin s))) with hI
  have hIm : I ≤ maximalIdeal D := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨j, -, rfl⟩
    exact hD.mem_maximalIdeal j
  have : Nontrivial (D ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hIm)
  have : IsLocalRing (D ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  set F : Finset (D ⧸ I) := (Jᶜ).image fun j => Ideal.Quotient.mk I (e j) with hFdef
  have hFj : (F : Set (D ⧸ I)) ⊆ Ring.jacobson (D ⧸ I) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    intro x hx
    rw [hFdef, Finset.coe_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (hD.mem_maximalIdeal j)
  have h2 := ringKrullDim_le_ringKrullDim_quotient_add_card F hFj
  have hsup : I ⊔ Ideal.span (e '' ((Jᶜ : Finset (Fin s)) : Set (Fin s))) =
      Ideal.span (Set.range e) := by
    rw [hI, ← Ideal.span_union, ← Set.image_union, Finset.coe_compl, Set.union_compl_self,
      Set.image_univ]
  have hFspan : Ideal.span (F : Set (D ⧸ I)) =
      (Ideal.span (e '' ((Jᶜ : Finset (Fin s)) : Set (Fin s)))).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_span, hFdef, Finset.coe_image, Set.image_image]
  have h3 : ringKrullDim ((D ⧸ I) ⧸ Ideal.span (F : Set (D ⧸ I))) =
      ringKrullDim (D ⧸ Ideal.span (Set.range e)) := by
    rw [hFspan, ← hsup]
    exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ _)
  have h4 := hD.dim_quotient
  have hcard : F.card + J.card ≤ s := by
    have h : F.card ≤ s - J.card := by
      rw [hFdef]
      exact Finset.card_image_le.trans (by rw [Finset.card_compl, Fintype.card_fin])
    have hJs : J.card ≤ s := by simpa using Finset.card_le_univ J
    omega
  calc ringKrullDim (D ⧸ I) + J.card
      ≤ ringKrullDim ((D ⧸ I) ⧸ Ideal.span (F : Set (D ⧸ I))) + F.card + J.card := by gcongr
    _ = ringKrullDim (D ⧸ Ideal.span (Set.range e)) + ((F.card + J.card : ℕ) : WithBot ℕ∞) := by
        rw [h3, add_assoc]
        push_cast
        rfl
    _ ≤ ringKrullDim (D ⧸ Ideal.span (Set.range e)) + (s : WithBot ℕ∞) := by
        gcongr
    _ = ringKrullDim D := h4

private theorem logSpecialProj_sp2_dims (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime] :
    ringKrullDim (logSpecialQuot e y) +
        ((Finset.univ.filter fun j => e j ∈ y : Finset (Fin s)).card : WithBot ℕ∞) =
          ringKrullDim D ∧
      ∀ P ∈ minimalPrimes (logSpecialQuot e y),
        ringKrullDim (logSpecialQuot e y ⧸ P) = ringKrullDim (logSpecialQuot e y) := by
  have := hD.isNoetherianRing
  set J : Finset (Fin s) := Finset.univ.filter fun j => e j ∈ y with hJdef
  set I := Ideal.span (e '' (J : Set (Fin s))) with hI
  set K := logSpecialIdeal e y with hK
  have hIeq : K = I.radical := by
    rw [hK, logSpecialIdeal, logSpecialProj_sp2_image_eq]
  have hdimS : ringKrullDim (D ⧸ K) = ringKrullDim (D ⧸ I) := by
    rw [hIeq, ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  have hIm : I ≤ maximalIdeal D := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨j, -, rfl⟩
    exact hD.mem_maximalIdeal j
  have hIne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hIm
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes hIne
  have hQdim := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD J hQ
  have hle : ringKrullDim (D ⧸ Q) ≤ ringKrullDim (D ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ.1.2)
      (Ideal.Quotient.factor_surjective hQ.1.2)
  have hfirst : ringKrullDim (D ⧸ K) + (J.card : WithBot ℕ∞) = ringKrullDim D := by
    rw [hdimS]
    refine le_antisymm (logSpecialProj_sp2_dim_le hD J) ?_
    calc ringKrullDim D = ringKrullDim (D ⧸ Q) + (J.card : WithBot ℕ∞) := hQdim.symm
      _ ≤ ringKrullDim (D ⧸ I) + (J.card : WithBot ℕ∞) := by gcongr
  refine ⟨hfirst, fun P hP => ?_⟩
  have hQP : P.comap (Ideal.Quotient.mk K) ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, ← hIeq, Ideal.minimalPrimes_eq_comap]
    exact ⟨P, hP, rfl⟩
  have hKQ : K ≤ P.comap (Ideal.Quotient.mk K) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact P.zero_mem
  have hmap : (P.comap (Ideal.Quotient.mk K)).map (Ideal.Quotient.mk K) = P :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P
  have e1 : ringKrullDim ((D ⧸ K) ⧸ P) = ringKrullDim (D ⧸ P.comap (Ideal.Quotient.mk K)) := by
    have := DoubleQuot.quotQuotEquivQuotOfLE hKQ
    rw [hmap] at this
    exact ringKrullDim_eq_of_ringEquiv this
  apply logSpecialProj_sp2_cancel (n := J.card)
  rw [e1, logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD J hQP, hfirst]

theorem logSpecialProj_isClassDD [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) :
    IsClassDD (logSpecialQuot e y) ∧ ringKrullDim (logSpecialQuot e y) < N₀ ∧
      ringChar (ResidueField (logSpecialQuot e y)) = ringChar (ResidueField D) := by
  set S := logSpecialQuot e y
  set K := logSpecialIdeal e y with hK
  set p := ringChar (ResidueField D) with hp
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have := hD.isAdicComplete
  have hKm : K ≤ maximalIdeal D :=
    (logSpecialIdeal_le e y).trans (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
  have hKne : K ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hKm
  have : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing _
  have hcomp : IsAdicComplete (maximalIdeal S) S := sepFinite_quotient_isAdicComplete _ hKne
  have hp0 : ((p : ℕ) : S) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk K), Ideal.Quotient.eq_zero_iff_mem]
    rcases hD.vertical with h | ⟨-, h⟩
    · rw [h]
      exact Ideal.zero_mem _
    · obtain ⟨j, hj⟩ := hJ
      rw [hK, logSpecialIdeal]
      have hsub : ({e j} : Set D) ⊆ e '' {j | e j ∈ y} := Set.singleton_subset_iff.2 ⟨j, hj, rfl⟩
      exact Ideal.le_radical (Ideal.span_mono hsub (h j))
  have hcharS : CharP S p := (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2 hp0
  have hcharR : CharP (ResidueField S) p := by
    refine (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2 ?_
    rw [← map_natCast (residue S), hp0, map_zero]
  let r : ResidueField D →+* ResidueField S :=
    Ideal.Quotient.lift (maximalIdeal D) ((residue S).comp (Ideal.Quotient.mk K))
      (fun a ha => by
        rw [RingHom.comp_apply, residue_eq_zero_iff,
          ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ ha)
  have := hD.infinite_residueField
  have hinf : Infinite (ResidueField S) := Infinite.of_injective _ r.injective
  have hlt : ringKrullDim S < N₀ := by
    obtain ⟨n, hnN, hn, -⟩ := hD.equidimensional
    calc ringKrullDim S ≤ ringKrullDim D := ringKrullDim_quotient_le _
      _ = n := hn
      _ < N₀ := by exact_mod_cast (show n < N₀ by omega)
  refine ⟨⟨inferInstance, hcomp, hinf, ?_⟩, hlt, ringChar.eq _ p⟩
  have hdims := (logSpecialProj_sp2_dims hD y).2
  have : IsReduced S :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (by rw [logSpecialIdeal]; exact Ideal.radical_isRadical _)
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := S)
  obtain ⟨T, hmin, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal S)
  let t : Fin T.card → S := fun i => (T.equivFin.symm i : S)
  have hrange : Set.range t = (T : Set S) := by
    ext x
    refine ⟨?_, fun hx => ⟨T.equivFin ⟨x, hx⟩, by simp [t]⟩⟩
    rintro ⟨i, rfl⟩
    exact (T.equivFin.symm i).2
  have hspan_le : Ideal.span (T : Set S) ≤ maximalIdeal S := hmin.1.2
  have ht : ∀ i, t i ∈ maximalIdeal S := fun i =>
    hspan_le (Ideal.subset_span (T.equivFin.symm i).2)
  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal S := by
    rw [hrange]
    refine le_antisymm ((maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hspan_le) ?_
    refine le_trans ?_ (Ideal.sInf_minimalPrimes (I := Ideal.span (T : Set S))).le
    exact le_sInf fun q (hq : q ∈ (Ideal.span (T : Set S)).minimalPrimes) =>
      hmin.2 hq.1 (le_maximalIdeal hq.1.1.ne_top)
  have hn : ringKrullDim S = (T.card : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal S) t ht
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn t ht hrad Φ hΦC hΦX
  have hproj : IsProjection S Φ :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := fun c => by
        have h := RingHom.congr_fun hΦC c
        rw [RingHom.comp_apply] at h
        rw [h]
        exact hι c
      finite := hfin }
  have : IsDomain (MvPowerSeries (Fin T.card) (ResidueField S)) := NoZeroDivisors.to_isDomain _
  have hV : ringKrullDim (MvPowerSeries (Fin T.card) (ResidueField S)) =
      (T.card : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPowerSeries, Fintype.card_fin]
  refine ⟨T.card, Φ, hproj, ?_⟩
  intro v d hvd
  by_contra hne
  obtain ⟨hv, hd⟩ := not_or.mp hne
  obtain ⟨P, hP, hdP⟩ : ∃ P ∈ minimalPrimes S, d ∉ P := by
    by_contra hall
    push Not at hall
    apply hd
    have hmem : d ∈ (⊥ : Ideal S).radical :=
      (Ideal.sInf_minimalPrimes (I := (⊥ : Ideal S))).le (Ideal.mem_sInf.2 fun q hq => hall q hq)
    obtain ⟨k, hk⟩ := hmem
    exact IsReduced.eq_zero d ⟨k, Ideal.mem_bot.1 hk⟩
  have hPp : P.IsPrime := hP.1.1
  have hΦv : Φ v ∈ P := (hPp.mem_or_mem (by rw [hvd]; exact P.zero_mem)).resolve_right hdP
  have hq : P.comap Φ ≠ ⊥ := fun h => hv (by
    have : v ∈ P.comap Φ := hΦv
    rwa [h, Ideal.mem_bot] at this)
  let θ := Ideal.quotientMap P Φ le_rfl
  have hθinj : Function.Injective θ := Ideal.quotientMap_injective
  have hθfin : θ.Finite := by
    refine RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (P.comap Φ)) ?_
    have hc : θ.comp (Ideal.Quotient.mk (P.comap Φ)) = (Ideal.Quotient.mk P).comp Φ :=
      RingHom.ext fun x => rfl
    rw [hc]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hfin
  let := θ.toAlgebra
  have : Module.Finite _ _ := hθfin
  have : Algebra.IsIntegral (MvPowerSeries (Fin T.card) (ResidueField S) ⧸ P.comap Φ)
      (S ⧸ P) := Algebra.IsIntegral.of_finite _ _
  have h1 := ringKrullDim_eq_of_isIntegral hθinj
  have h2 := ringKrullDim_quotient_lt (P.comap Φ) hq
    (by rw [hV]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
  rw [h1, hdims P hP, hn, hV] at h2
  exact lt_irrefl _ h2

private theorem logSpecialProjSpst2_comap (e : Fin s → D) (y : Ideal D) [y.IsPrime] :
    y = (logSpecialPrime e y).comap (Ideal.Quotient.mk (logSpecialIdeal e y)) := by
  unfold logSpecialPrime
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker]
  exact (sup_eq_left.2 (logSpecialIdeal_le e y)).symm

private def logSpecialProjSpst2_f (e : Fin s → D) (y : Ideal D) [y.IsPrime] :
    Localization.AtPrime y →+* Localization.AtPrime (logSpecialPrime e y) :=
  Localization.localRingHom y (logSpecialPrime e y) (Ideal.Quotient.mk _)
    (logSpecialProjSpst2_comap e y)

private theorem logSpecialProjSpst2_f_surjective (e : Fin s → D) (y : Ideal D) [y.IsPrime] :
    Function.Surjective (logSpecialProjSpst2_f e y) := by
  intro z
  obtain ⟨⟨a, b, hb⟩, rfl⟩ := IsLocalization.mk'_surjective (logSpecialPrime e y).primeCompl z
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
  have ht : t ∈ y.primeCompl := fun h => hb (Ideal.mem_map_of_mem _ h)
  refine ⟨IsLocalization.mk' _ d ⟨t, ht⟩, ?_⟩
  rw [logSpecialProjSpst2_f, Localization.localRingHom_mk']

private theorem logSpecialProjSpst2_f_ker (e : Fin s → D) (y : Ideal D) [y.IsPrime] :
    RingHom.ker (logSpecialProjSpst2_f e y) =
      (logSpecialIdeal e y).map (algebraMap D (Localization.AtPrime y)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨d, t, ht⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl z
    rw [RingHom.mem_ker, logSpecialProjSpst2_f, Localization.localRingHom_mk',
      IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨c, hc⟩, hcd⟩ := hz
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    have hc' : c' ∈ y.primeCompl := fun h => hc (Ideal.mem_map_of_mem _ h)
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hcd
    have h1 : IsLocalization.mk' (Localization.AtPrime y) d (⟨t, ht⟩ : y.primeCompl) =
        IsLocalization.mk' (Localization.AtPrime y) (c' * d) (⟨c', hc'⟩ * ⟨t, ht⟩) := by
      rw [IsLocalization.mk'_eq_iff_eq]
      congr 1
      simp only [Submonoid.coe_mul]
      ring
    show IsLocalization.mk' (Localization.AtPrime y) d (⟨t, ht⟩ : y.primeCompl) ∈ _
    rw [h1, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hcd)
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, logSpecialProjSpst2_f, Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

private theorem logSpecialProjSpst2_germ [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀)
    (y : Ideal D) [y.IsPrime] (hJ : ∃ j, e j ∈ y) :
    IsLogGerm (logSpecialQuot e y) (Fin.elim0 : Fin 0 → logSpecialQuot e y) p₀ N₀ := by
  obtain ⟨hDD, hdimlt, hchar⟩ := logSpecialProj_isClassDD hD y hJ
  have := hD.isAdicComplete
  have hKtop : logSpecialIdeal e y ≠ ⊤ := fun h =>
    Ideal.IsPrime.ne_top inferInstance (top_le_iff.mp (h ▸ logSpecialIdeal_le e y))
  obtain ⟨n, φ, hφ, htf⟩ := hDD.exists_projection
  have hdim : ringKrullDim (logSpecialQuot e y) = n := unmixed_ringKrullDim hφ htf
  have hpK : ((ringChar (ResidueField D) : ℕ) : D) ∈ logSpecialIdeal e y := by
    obtain ⟨j, hj⟩ := hJ
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h]; exact Ideal.zero_mem _
    · exact Ideal.le_radical (Ideal.span_mono (Set.singleton_subset_iff.2
        (Set.mem_image_of_mem e (show j ∈ {j | e j ∈ y} from hj))) (h j))
  refine ⟨inferInstance, sepFinite_quotient_isAdicComplete _ hKtop,
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _),
    hDD.infinite_residueField, ⟨n, ?_, hdim, fun P hP => ?_⟩, ?_, ?_, Or.inl ?_,
    fun j => j.elim0, ?_⟩
  · have h' := hdimlt
    rw [hdim] at h'
    have h'' : n < N₀ := by exact_mod_cast h'
    omega
  · have hann : Module.annihilator (logSpecialQuot e y) (logSpecialQuot e y) = ⊥ :=
      Module.annihilator_eq_bot.mpr
        ((faithfulSMul_iff_algebraMap_injective _ _).mpr fun {a₁ a₂} a ↦ a)
    refine unmixed_ringKrullDim_quotient hφ htf P
      (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ ?_)
    rw [hann]
    exact hP
  · rw [hchar]; exact hD.prime_residueChar
  · rw [hchar]; exact hD.le_residueChar
  · rw [hchar, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact hpK
  · have h0 : Ideal.span (Set.range (Fin.elim0 : Fin 0 → logSpecialQuot e y)) = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty]
    rw [h0, Nat.cast_zero, add_zero]
    exact RingEquiv.ringKrullDim (RingEquiv.quotientBot _)

theorem logSpecialProj_inv1_eq [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) {N : ℕ}
    (g : Gauge N) :
    logInv1 (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) g =
      ClassDD.inv (logSpecialCompletion e y) g := by
  classical
  set Dy := logCompletion (Localization.AtPrime y) with hDy
  set ey : Fin (Finset.univ.filter fun j => e j ∈ y).card → Dy := fun k =>
    algebraMap D Dy (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k)) with hey
  set K := logSpecialIdeal e y with hKdef
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have hsurj := logSpecialProjSpst2_f_surjective e y
  have hmax : (maximalIdeal (Localization.AtPrime y)).map (logSpecialProjSpst2_f e y) =
      maximalIdeal (Localization.AtPrime (logSpecialPrime e y)) :=
    map_maximalIdeal_of_surjective _ hsurj
  obtain ⟨e1, -⟩ := completionQuotient_exists_ringEquiv (logSpecialProjSpst2_f e y) hsurj _ _ hmax
  have hker : (RingHom.ker (logSpecialProjSpst2_f e y)).map
      (algebraMap (Localization.AtPrime y) Dy) = K.map (algebraMap D Dy) := by
    rw [logSpecialProjSpst2_f_ker, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let E0 : Dy ⧸ K.map (algebraMap D Dy) ≃+* logSpecialCompletion e y :=
    (Ideal.quotEquivOfEq hker.symm).trans e1
  have hred : IsReduced (logSpecialCompletion e y) :=
    logSpecialStep_isReduced (logSpecialProjSpst2_germ hD y hJ) (logSpecialPrime e y)
  have hradK : (K.map (algebraMap D Dy)).IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    haveI := hred
    exact isReduced_of_injective E0 E0.injective
  have hmemJ : ∀ k, e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k) ∈ y := fun k =>
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl k)).2
  have hspanK : Ideal.span (e '' {j | e j ∈ y}) ≤ K := Ideal.le_radical
  have hspan_le : Ideal.span (Set.range ey) ≤ K.map (algebraMap D Dy) := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact Ideal.mem_map_of_mem _ (hspanK (Ideal.subset_span (Set.mem_image_of_mem e (hmemJ k))))
  have hle_span : Ideal.span (e '' {j | e j ∈ y}) ≤
      (Ideal.span (Set.range ey)).comap (algebraMap D Dy) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hjmem : j ∈ ((Finset.univ.filter fun j => e j ∈ y : Finset (Fin s)) : Set (Fin s)) := by
      rw [Finset.coe_filter]
      exact ⟨Finset.mem_univ _, hj⟩
    rw [← Finset.range_orderEmbOfFin (Finset.univ.filter fun j => e j ∈ y) rfl] at hjmem
    obtain ⟨k, hk⟩ := hjmem
    exact Ideal.mem_comap.2 (Ideal.subset_span ⟨k, by simp only [hey, hk]⟩)
  have hR : (Ideal.span (Set.range ey)).radical = K.map (algebraMap D Dy) := by
    apply le_antisymm
    · exact (Ideal.radical_mono hspan_le).trans hradK.radical.le
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨m, hm⟩ := hx
      rw [Ideal.mem_comap]
      exact ⟨m, by rw [← map_pow]; exact hle_span hm⟩
  let E : logStratum Dy ey ≃+* logSpecialCompletion e y := (Ideal.quotEquivOfEq hR).trans E0
  have hnt : Nontrivial (logStratum Dy ey) := E.toEquiv.nontrivial
  haveI := hnt
  rw [logInv1, dif_pos hnt]
  exact (ClassDDTransport.inv_eq E g).symm

theorem logSpecialProj_stratumEquiv [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) :
    ∃ E : logStratum (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) ≃+*
        logSpecialCompletion e y,
      ∀ d : D, E (Ideal.Quotient.mk _ (algebraMap D (logCompletion (Localization.AtPrime y)) d)) =
        algebraMap (Localization.AtPrime (logSpecialPrime e y)) (logSpecialCompletion e y)
          (algebraMap (logSpecialQuot e y) (Localization.AtPrime (logSpecialPrime e y))
            (Ideal.Quotient.mk _ d)) := by
  classical
  set Dy := logCompletion (Localization.AtPrime y) with hDy
  set ey : Fin (Finset.univ.filter fun j => e j ∈ y).card → Dy := fun k =>
    algebraMap D Dy (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k)) with hey
  set K := logSpecialIdeal e y with hKdef
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have hsurj := logSpecialProjSpst2_f_surjective e y
  have hmax : (maximalIdeal (Localization.AtPrime y)).map (logSpecialProjSpst2_f e y) =
      maximalIdeal (Localization.AtPrime (logSpecialPrime e y)) :=
    map_maximalIdeal_of_surjective _ hsurj
  obtain ⟨e1, he1⟩ := completionQuotient_exists_ringEquiv (logSpecialProjSpst2_f e y) hsurj _ _ hmax
  have hker : (RingHom.ker (logSpecialProjSpst2_f e y)).map
      (algebraMap (Localization.AtPrime y) Dy) = K.map (algebraMap D Dy) := by
    rw [logSpecialProjSpst2_f_ker, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let E0 : Dy ⧸ K.map (algebraMap D Dy) ≃+* logSpecialCompletion e y :=
    (Ideal.quotEquivOfEq hker.symm).trans e1
  have hred : IsReduced (logSpecialCompletion e y) :=
    logSpecialStep_isReduced (logSpecialProjSpst2_germ hD y hJ) (logSpecialPrime e y)
  have hradK : (K.map (algebraMap D Dy)).IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    haveI := hred
    exact isReduced_of_injective E0 E0.injective
  have hmemJ : ∀ k, e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k) ∈ y := fun k =>
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl k)).2
  have hspanK : Ideal.span (e '' {j | e j ∈ y}) ≤ K := Ideal.le_radical
  have hspan_le : Ideal.span (Set.range ey) ≤ K.map (algebraMap D Dy) := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact Ideal.mem_map_of_mem _ (hspanK (Ideal.subset_span (Set.mem_image_of_mem e (hmemJ k))))
  have hle_span : Ideal.span (e '' {j | e j ∈ y}) ≤
      (Ideal.span (Set.range ey)).comap (algebraMap D Dy) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hjmem : j ∈ ((Finset.univ.filter fun j => e j ∈ y : Finset (Fin s)) : Set (Fin s)) := by
      rw [Finset.coe_filter]
      exact ⟨Finset.mem_univ _, hj⟩
    rw [← Finset.range_orderEmbOfFin (Finset.univ.filter fun j => e j ∈ y) rfl] at hjmem
    obtain ⟨k, hk⟩ := hjmem
    exact Ideal.mem_comap.2 (Ideal.subset_span ⟨k, by simp only [hey, hk]⟩)
  have hR : (Ideal.span (Set.range ey)).radical = K.map (algebraMap D Dy) := by
    apply le_antisymm
    · exact (Ideal.radical_mono hspan_le).trans hradK.radical.le
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨m, hm⟩ := hx
      rw [Ideal.mem_comap]
      exact ⟨m, by rw [← map_pow]; exact hle_span hm⟩
  refine ⟨(Ideal.quotEquivOfEq hR).trans E0, fun d => ?_⟩
  have h1 := he1 (algebraMap D (Localization.AtPrime y) d)
  have h2 : logSpecialProjSpst2_f e y (algebraMap D (Localization.AtPrime y) d) =
      algebraMap (logSpecialQuot e y) (Localization.AtPrime (logSpecialPrime e y))
        (Ideal.Quotient.mk _ d) :=
    Localization.localRingHom_to_map _ _ _ _ d
  rw [h2] at h1
  simp only [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, E0]
  rw [IsScalarTower.algebraMap_apply D (Localization.AtPrime y) Dy d]
  exact h1

theorem logSpecialProjRed_range_append {α : Type*} {a f : ℕ} (Y : Fin a → α) (u : Fin f → α) :
    Set.range (Fin.append Y u) = Set.range Y ∪ Set.range u := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · exact Or.inl ⟨j, (Fin.append_left _ _ _).symm⟩
    · exact Or.inr ⟨j, (Fin.append_right _ _ _).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd f j, Fin.append_left _ _ _⟩
    · exact ⟨Fin.natAdd a j, Fin.append_right _ _ _⟩

theorem logSpecialProjRed_radical {m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {u : Fin f → D} (hpre : IsLogPreLift (e := e) x Y u) :
    maximalIdeal D ≤ (Ideal.span (Set.range Y ∪ Set.range u ∪ Set.range e)).radical := by
  obtain ⟨-, -, M, hM⟩ := hpre
  intro z hz
  have hzS : (logStratumMk D e z) ^ (M + 1) ∈
      Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
        Set.range (fun k => logStratumMk D e (u k))) := by
    have h1 : (logStratumMk D e z) ^ (M + 1) ∈
        ((maximalIdeal D).map (logStratumMk D e)) ^ (M + 1) :=
      Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hz) _
    rw [hM] at h1
    have hle : Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
          Set.range (fun k => logStratumMk D e (u k))) *
          ((maximalIdeal D).map (logStratumMk D e)) ^ M ≤
        Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
          Set.range (fun k => logStratumMk D e (u k))) := Ideal.mul_le_left
    exact hle h1
  have hpre' : z ^ (M + 1) ∈ (Ideal.span (Set.range Y ∪ Set.range u) ⊔
      (Ideal.span (Set.range e)).radical) := by
    have hmap : Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
        Set.range (fun k => logStratumMk D e (u k))) =
        (Ideal.span (Set.range Y ∪ Set.range u)).map (logStratumMk D e) := by
      rw [Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
      rfl
    rw [hmap, ← map_pow] at hzS
    obtain ⟨a', ha', hEq⟩ :=
      (Ideal.mem_map_iff_of_surjective (logStratumMk D e) Ideal.Quotient.mk_surjective).mp hzS
    have hdiff : z ^ (M + 1) - a' ∈ (Ideal.span (Set.range e)).radical := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      show logStratumMk D e (z ^ (M + 1) - a') = 0
      rw [map_sub, hEq, sub_self]
    have : z ^ (M + 1) = a' + (z ^ (M + 1) - a') := by ring
    rw [this]
    exact Submodule.add_mem_sup ha' hdiff
  have hle : Ideal.span (Set.range Y ∪ Set.range u) ⊔ (Ideal.span (Set.range e)).radical ≤
      (Ideal.span (Set.range Y ∪ Set.range u ∪ Set.range e)).radical :=
    sup_le (le_trans (Ideal.span_mono Set.subset_union_left) Ideal.le_radical)
      (Ideal.radical_mono (Ideal.span_mono Set.subset_union_right))
  exact Ideal.mem_radical_of_pow_mem (hle hpre')

theorem logSpecialProjRed_cancel {d : WithBot ℕ∞} {n : ℕ} (h : d + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) :
    d = (n : WithBot ℕ∞) := by
  induction d using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add] at h; exact absurd h WithBot.bot_ne_coe
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = (((⊤ + 1 : ℕ∞)) : WithBot ℕ∞) := rfl
      rw [h3] at h
      have h4 : ((⊤ + 1 : ℕ∞)) = ((n + 1 : ℕ) : ℕ∞) := WithBot.coe_injective h
      rw [top_add] at h4
      exact absurd h4 (ENat.top_ne_natCast _)
    | coe d =>
      have h4 : (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← h]; rfl
      have h5 : d + 1 = n + 1 := by exact_mod_cast h4
      have h6 : d = n := by omega
      subst h6
      rfl

theorem logSpecialProjRed_psi (hD : IsLogGerm D e p₀ N₀) (j₀ : Fin s) {N : ℕ} (g : Gauge N)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w) :
    ∃ (κ : Type u) (_ : Field κ) (ψ : MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ →+*
        D ⧸ Ideal.span {e j₀}),
      Function.Injective ψ ∧ ψ.Finite ∧
      (∀ z : D ⧸ Ideal.span {e j₀}, ∃! c : κ,
        z - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)) ∧
      (∀ i, ψ (MvPowerSeries.X (Sum.inl i)) = Ideal.Quotient.mk _ (Fin.append Y u i)) ∧
      (∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k.1)) ∧
      (letI := ψ.toModule; genericRank (MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ)
        (D ⧸ Ideal.span {e j₀})) = logMu D e := by
  classical
  have := hD.isNoetherianRing
  have hDc : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  have hJm : Ideal.span {e j₀} ≤ maximalIdeal D :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 (hD.mem_maximalIdeal j₀))
  have hJ : Ideal.span {e j₀} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hJm
  have : IsLocalRing (D ⧸ Ideal.span {e j₀}) := sepFinite_quotient_isLocalRing _ hJ
  have : IsAdicComplete (maximalIdeal (D ⧸ Ideal.span {e j₀})) (D ⧸ Ideal.span {e j₀}) :=
    sepFinite_quotient_isAdicComplete _ hJ
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hpJ : ((p : ℕ) : D) ∈ Ideal.span {e j₀} := by
    rcases hD.vertical with h0 | ⟨-, hp⟩
    · rw [h0]; exact Ideal.zero_mem _
    · exact hp j₀
  have : CharP (D ⧸ Ideal.span {e j₀}) p := (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2
    (by rw [← map_natCast (Ideal.Quotient.mk _)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hpJ)
  have : CharP (ResidueField (D ⧸ Ideal.span {e j₀})) p :=
    (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2
      (by rw [← map_natCast (residue (D ⧸ Ideal.span {e j₀})), CharP.cast_eq_zero, map_zero])
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D ⧸ Ideal.span {e j₀})
  have hmA : (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j₀})) =
      maximalIdeal (D ⧸ Ideal.span {e j₀}) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmk : ∀ z ∈ maximalIdeal D, Ideal.Quotient.mk (Ideal.span {e j₀}) z ∈
      maximalIdeal (D ⧸ Ideal.span {e j₀}) := fun z hz => hmA ▸ Ideal.mem_map_of_mem _ hz
  have hmax : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, z ∈ maximalIdeal D :=
    fun z hz => hL.1 ▸ Ideal.subset_span hz
  have hYum : ∀ i, Fin.append Y u i ∈ maximalIdeal D := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hmax _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]; exact hmax _ (Or.inl (Or.inr ⟨j, rfl⟩))
  set y : Fin (a + f) ⊕ {k : Fin s // k ≠ j₀} → D ⧸ Ideal.span {e j₀} :=
    Sum.elim (fun i => Ideal.Quotient.mk _ (Fin.append Y u i)) (fun k => Ideal.Quotient.mk _ (e k.1))
    with hydef
  have hy : ∀ z, y z ∈ maximalIdeal (D ⧸ Ideal.span {e j₀}) := by
    rintro (i | k)
    · exact hmk _ (hYum i)
    · exact hmk _ (hD.mem_maximalIdeal k.1)
  have hpre := IsLogGermLift.isLogPreLift (g := g) hD hL
  have hprim : (Ideal.span (Set.range y)).radical = maximalIdeal (D ⧸ Ideal.span {e j₀}) := by
    refine le_antisymm ?_ ?_
    · rw [(maximalIdeal.isMaximal _).isPrime.radical_le_iff, Ideal.span_le]
      rintro _ ⟨z, rfl⟩
      exact hy z
    · rw [← hmA]
      refine le_trans (Ideal.map_mono (logSpecialProjRed_radical hpre))
        (le_trans (Ideal.map_radical_le _) (Ideal.radical_mono ?_))
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩)
      · exact Ideal.subset_span ⟨Sum.inl (Fin.castAdd f j), by simp [hydef]⟩
      · exact Ideal.subset_span ⟨Sum.inl (Fin.natAdd a j), by simp [hydef]⟩
      · by_cases hk : k = j₀
        · subst hk
          rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
          exact Ideal.zero_mem _
        · exact Ideal.subset_span ⟨Sum.inr ⟨k, hk⟩, by simp [hydef]⟩

  have hdimA : ringKrullDim (D ⧸ Ideal.span {e j₀}) =
      ((Fintype.card (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) : ℕ) : WithBot ℕ∞) := by
    have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (logBasicMu_mem_nonZeroDivisors hD j₀) (hD.mem_maximalIdeal j₀)
    rw [hL.2.1] at h1
    have hs : 0 < s := Fin.pos_iff_nonempty.mpr ⟨j₀⟩
    have hcard : Fintype.card (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) = a + f + (s - 1) := by
      simp [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin]
    rw [hcard]
    refine logSpecialProjRed_cancel ?_
    rw [h1]
    congr 1
    omega
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι
    (maximalIdeal (D ⧸ Ideal.span {e j₀})) y hy
  let eσ : Fin (Fintype.card (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀})) ≃ (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) := (Fintype.equivFin (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀})).symm
  let R := (MvPowerSeries.renameEquiv (ResidueField (D ⧸ Ideal.span {e j₀})) eσ).toRingEquiv
  let Φ' : MvPowerSeries (Fin (Fintype.card (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}))) (ResidueField (D ⧸ Ideal.span {e j₀})) →+*
      D ⧸ Ideal.span {e j₀} := Φ.comp R.toRingHom
  have hΦ'C : Φ'.comp MvPowerSeries.C = ι := by
    ext c
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.C c)) = ι c
    rw [MvPowerSeries.rename_C]
    exact RingHom.congr_fun hΦC c
  have hΦ'X : ∀ i, Φ' (MvPowerSeries.X i) = (y ∘ eσ) i := by
    intro i
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.X i)) = _
    rw [MvPowerSeries.rename_X, hΦX]
    rfl
  have hprim' : (Ideal.span (Set.range (y ∘ eσ))).radical =
      maximalIdeal (D ⧸ Ideal.span {e j₀}) := by
    rw [Set.range_comp, eσ.range_eq_univ, Set.image_univ]
    exact hprim
  obtain ⟨hfin', hinj'⟩ := cohen_finite_injective ι hι hdimA (y ∘ eσ) (fun i => hy _) hprim' Φ'
    hΦ'C hΦ'X
  have hΦeq : Φ = Φ'.comp R.symm.toRingHom := by
    ext z
    show Φ z = Φ (R (R.symm z))
    rw [RingEquiv.apply_symm_apply]
  have hfin : Φ.Finite := by
    rw [hΦeq]
    exact RingHom.Finite.comp hfin' (RingHom.Finite.of_surjective _ R.symm.surjective)
  have hinj : Function.Injective Φ := by
    rw [hΦeq]
    exact hinj'.comp R.symm.injective
  have hC : ∀ c, Φ (MvPowerSeries.C c) = ι c := fun c => RingHom.congr_fun hΦC c
  have hcoef : ∀ z : D ⧸ Ideal.span {e j₀}, ∃! c : ResidueField (D ⧸ Ideal.span {e j₀}),
      z - Φ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _) := by
    intro z
    refine ⟨residue _ z, ?_, fun c hc => ?_⟩
    · beta_reduce
      rw [hmA, hC, ← residue_eq_zero_iff, map_sub, hι, sub_self]
    · beta_reduce at hc
      rw [hmA, hC, ← residue_eq_zero_iff, map_sub, hι, sub_eq_zero] at hc
      exact hc.symm
  have hinl : ∀ i, Φ (MvPowerSeries.X (Sum.inl i)) = Ideal.Quotient.mk _ (Fin.append Y u i) :=
    fun i => by rw [hΦX]; rfl
  have hinr : ∀ k, Φ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k.1) :=
    fun k => by rw [hΦX]; rfl
  have hs : 0 < s := Fin.pos_iff_nonempty.mpr ⟨j₀⟩
  obtain ⟨-, -, M, hM⟩ := hpre
  have hmem : (letI := Φ.toModule; genericRank (MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀})
      (ResidueField (D ⧸ Ideal.span {e j₀}))) (D ⧸ Ideal.span {e j₀})) ∈ logMuRanks D e := by
    refine ⟨j₀, ResidueField (D ⧸ Ideal.span {e j₀}), inferInstance, a + f, Φ, hL.2.1, hinj, hfin,
      hcoef, fun i => ?_, hinr, ⟨Fin.append Y u, fun i => (hinl i).symm, M, ?_⟩, rfl⟩
    · rw [hinl, hmA]; exact hmk _ (hYum i)
    · have hr : Set.range (fun i => logStratumMk D e (Fin.append Y u i)) =
          Set.range (fun j => logStratumMk D e (Y j)) ∪
            Set.range (fun k => logStratumMk D e (u k)) := by
        have : (fun i => logStratumMk D e (Fin.append Y u i)) =
            Fin.append (fun j => logStratumMk D e (Y j)) (fun k => logStratumMk D e (u k)) := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [Fin.append_left]
          · simp only [Fin.append_right]
        rw [this, logSpecialProjRed_range_append]
      rw [hr]
      exact hM
  exact ⟨ResidueField (D ⧸ Ideal.span {e j₀}), inferInstance, Φ, hinj, hfin, hcoef, hinl, hinr,
    logMu_eq_of_mem hD hs hmem⟩

theorem logSpecialProjRed_prod_le {R : Type*} [CommRing R] (A B : Ideal R) {ι : Type*}
    (T : Finset ι) (Q : ι → Ideal R) (hA : A ≤ B) (hQ : ∀ i ∈ T, Q i ≤ B) (hT : T.Nonempty) :
    ∏ i ∈ T, (A ⊔ Q i) ≤ A * B ^ (T.card - 1) ⊔ ∏ i ∈ T, Q i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rcases T.eq_empty_or_nonempty with hT0 | hT0
    · subst hT0
      simp only [Finset.prod_empty, mul_one, Finset.card_empty, zero_add, Nat.sub_self, pow_zero]
      exact le_rfl
    have ih' := ih (fun i hi => hQ i (Finset.mem_insert_of_mem hi)) hT0
    have hQB : ∏ i ∈ T, Q i ≤ B ^ T.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' fun i hi => hQ i (Finset.mem_insert_of_mem hi)
    have hpos := Finset.card_pos.mpr hT0
    have hcard : T.card + 1 - 1 = (T.card - 1) + 1 := by omega
    rw [hcard]
    calc (A ⊔ Q j) * ∏ i ∈ T, (A ⊔ Q i) ≤ (A ⊔ Q j) * (A * B ^ (T.card - 1) ⊔ ∏ i ∈ T, Q i) :=
          Ideal.mul_mono_right ih'
      _ ≤ A * B ^ (T.card - 1 + 1) ⊔ Q j * ∏ i ∈ T, Q i := by
          rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
          refine sup_le (sup_le ?_ ?_) (sup_le ?_ le_sup_right)
          · refine le_sup_of_le_left ?_
            calc A * (A * B ^ (T.card - 1)) ≤ A * (B * B ^ (T.card - 1)) :=
                  Ideal.mul_mono_right (Ideal.mul_mono_left hA)
              _ = A * B ^ (T.card - 1 + 1) := by rw [pow_succ']
          · refine le_sup_of_le_left (Ideal.mul_mono_right (hQB.trans ?_))
            exact Ideal.pow_le_pow_right (by omega)
          · refine le_sup_of_le_left ?_
            calc Q j * (A * B ^ (T.card - 1)) ≤ B * (A * B ^ (T.card - 1)) :=
                  Ideal.mul_mono_left (hQ j (Finset.mem_insert_self j T))
              _ = A * B ^ (T.card - 1 + 1) := by rw [pow_succ']; ring

theorem logSpecialProjRed_of_minimal {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsReduced R] (I : Ideal R) (hI : I ≤ maximalIdeal R)
    (h : ∀ P ∈ minimalPrimes R, ∃ N : ℕ,
      maximalIdeal R ^ (N + 1) ≤ I * maximalIdeal R ^ N ⊔ P) :
    ∃ N : ℕ, maximalIdeal R ^ (N + 1) = I * maximalIdeal R ^ N := by
  classical
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  set T := hfin.toFinset with hT
  have hTne : T.Nonempty := by
    obtain ⟨P, hP⟩ := Ideal.exists_minimalPrimes_le (J := maximalIdeal R) bot_le
    exact ⟨P, hfin.mem_toFinset.mpr hP.1⟩
  choose! NP hNP using h
  set N := T.sup NP with hN
  have hPN : ∀ P ∈ T, maximalIdeal R ^ (N + 1) ≤
      I * maximalIdeal R ^ N ⊔ (P ⊓ maximalIdeal R ^ (N + 1)) := by
    intro P hP
    have hP' : P ∈ minimalPrimes R := hfin.mem_toFinset.mp hP
    have hle : NP P ≤ N := Finset.le_sup (f := NP) hP
    have h1 : maximalIdeal R ^ (N + 1) ≤ I * maximalIdeal R ^ N ⊔ P := by
      have : maximalIdeal R ^ (N + 1) =
          maximalIdeal R ^ (N - NP P) * maximalIdeal R ^ (NP P + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      refine (Ideal.mul_mono_right (hNP P hP')).trans ?_
      rw [Ideal.mul_sup]
      refine sup_le_sup ?_ Ideal.mul_le_right
      rw [mul_comm, mul_assoc, ← pow_add]
      exact le_of_eq (by congr 2; omega)
    intro z hz
    obtain ⟨a', ha', p', hp', rfl⟩ := Submodule.mem_sup.mp (h1 hz)
    have ha'm : a' ∈ maximalIdeal R ^ (N + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mono_left hI ha'
    refine Submodule.mem_sup.mpr ⟨a', ha', p', ⟨hp', ?_⟩, rfl⟩
    have := Ideal.sub_mem _ hz ha'm
    rwa [add_sub_cancel_left] at this
  have hA : I * maximalIdeal R ^ N ≤ maximalIdeal R ^ (N + 1) := by
    rw [pow_succ']; exact Ideal.mul_mono_left hI
  have hprod := logSpecialProjRed_prod_le (I * maximalIdeal R ^ N) (maximalIdeal R ^ (N + 1)) T
    (fun P => P ⊓ maximalIdeal R ^ (N + 1)) hA (fun P _ => inf_le_right) hTne
  have hzero : ∏ P ∈ T, (P ⊓ maximalIdeal R ^ (N + 1)) = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => ?_
    have hsub : ∏ P ∈ T, (P ⊓ maximalIdeal R ^ (N + 1)) ≤ ∏ P ∈ T, P :=
      Finset.prod_le_prod' fun P _ => inf_le_left
    have hz' : z ∈ T.inf id := Ideal.prod_le_inf (hsub hz)
    have hnil : z ∈ (⊥ : Ideal R).radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro P hP
      exact (Finset.inf_le (hfin.mem_toFinset.mpr hP) : T.inf id ≤ id P) hz'
    obtain ⟨n, hn⟩ := hnil
    exact Ideal.mem_bot.mpr (IsNilpotent.eq_zero ⟨n, Ideal.mem_bot.mp hn⟩)
  have hmain : maximalIdeal R ^ (T.card * (N + 1)) ≤
      I * maximalIdeal R ^ N * (maximalIdeal R ^ (N + 1)) ^ (T.card - 1) := by
    have h1 : maximalIdeal R ^ (T.card * (N + 1)) = ∏ P ∈ T, maximalIdeal R ^ (N + 1) := by
      rw [Finset.prod_const, ← pow_mul, mul_comm]
    rw [h1]
    refine (Finset.prod_le_prod' hPN).trans (hprod.trans ?_)
    rw [hzero, sup_bot_eq]
  have hk := Finset.card_pos.mpr hTne
  refine ⟨N + (N + 1) * (T.card - 1), le_antisymm ?_ ?_⟩
  · have heq : N + (N + 1) * (T.card - 1) + 1 = T.card * (N + 1) := by
      obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [hk']
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    rw [heq]
    refine hmain.trans (le_of_eq ?_)
    rw [mul_assoc, ← pow_mul, ← pow_add]
  · rw [pow_succ']
    exact Ideal.mul_mono_left hI

def logSpecialProjRedSeriesEquiv {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) : MvPowerSeries τ κ' ≃+* MvPowerSeries σ κ :=
  (RingEquiv.ofRingHom (MvPowerSeries.map (lk : κ' →+* κ)) (MvPowerSeries.map (lk.symm : κ →+* κ'))
    (by ext p x; simp) (by ext p x; simp)).trans
    (MvPowerSeries.renameEquiv κ eσ).toRingEquiv

theorem logSpecialProjRedSeriesEquiv_C {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) (c : κ') :
    logSpecialProjRedSeriesEquiv lk eσ (MvPowerSeries.C c) = MvPowerSeries.C (lk c) := by
  simp [logSpecialProjRedSeriesEquiv, MvPowerSeries.map_C]

theorem logSpecialProjRedSeriesEquiv_X {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) (i : τ) :
    logSpecialProjRedSeriesEquiv lk eσ (MvPowerSeries.X i) = MvPowerSeries.X (eσ i) := by
  simp [logSpecialProjRedSeriesEquiv, MvPowerSeries.map_X]

theorem logSpecialProjRed_cancel' {a : WithBot ℕ∞} {b c : ℕ}
    (h : a + (c : WithBot ℕ∞) = ((b + c : ℕ) : WithBot ℕ∞)) : a = b := by
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h WithBot.bot_ne_coe
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast c, ← WithBot.coe_add, top_add, ← WithBot.coe_natCast] at h
      exact absurd (WithBot.coe_injective h) (ENat.top_ne_natCast _)
    | coe a =>
      have h' : a + c = b + c := by exact_mod_cast h
      have h'' : a = b := by omega
      subst h''
      rfl

theorem logSpecialProjRed_component (hD : IsLogGerm D e p₀ N₀) {J : Finset (Fin s)} {j₀ : Fin s}
    (hj₀ : j₀ ∈ J) {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀})
    (hdim : ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞)) (hψfin : ψ.Finite)
    (hψC : ∀ y : D ⧸ Ideal.span {e j₀}, ∃! c : κ,
      y - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _))
    (hψt : ∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _))
    (hψe : ∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    {W : Ideal D} (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W)
    (hμW : haveI := hW.isPrime; haveI := muDecomp_quot_isLocalRing D W
      ClassDD.mu (D ⧸ W) = muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW)) :
    haveI := hW.isPrime; haveI := muDecomp_quot_isLocalRing D W
    ∃ N : ℕ, maximalIdeal (D ⧸ W) ^ (N + 1) ≤
      Ideal.span (Set.range fun v => muDecompSubMap D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW)
        (MvPowerSeries.X v)) * maximalIdeal (D ⧸ W) ^ N := by
  have := hW.isPrime
  have := muDecomp_quot_isLocalRing D W
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  have hsp := muDecomp_span_le D e hj₀ hW
  have : IsNoetherianRing (D ⧸ W) := Ideal.Quotient.isNoetherianRing _
  have hcompS : IsAdicComplete (maximalIdeal (D ⧸ W)) (D ⧸ W) :=
    sepFinite_quotient_isAdicComplete W (Ideal.IsPrime.ne_top inferInstance)
  set φ := muDecompSubMap D e hj₀ ψ W hsp with hφdef
  have hfac : ∀ z ∈ (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j₀})),
      Ideal.Quotient.factor hsp z ∈ maximalIdeal (D ⧸ W) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
    rw [Ideal.Quotient.factor_mk, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk W)
      Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ hx
  have hφC : ∀ c, φ (MvPowerSeries.C c) = Ideal.Quotient.factor hsp (ψ (MvPowerSeries.C c)) := by
    intro c
    simp [hφdef, muDecompSubMap]
  have hφX : ∀ v, φ (MvPowerSeries.X v) =
      Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (muDecompVarEmb (n := n) hj₀ v))) := by
    intro v
    simp [hφdef, muDecompSubMap]
  let f0 : κ →+* ResidueField (D ⧸ W) := (residue (D ⧸ W)).comp (φ.comp MvPowerSeries.C)
  have hf0 : Function.Bijective f0 := by
    refine ⟨f0.injective, fun a' => ?_⟩
    obtain ⟨z, rfl⟩ := residue_surjective a'
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc, -⟩ := hψC (Ideal.Quotient.mk _ d)
    refine ⟨c, ?_⟩
    have h1 := hfac _ hc
    rw [map_sub, Ideal.Quotient.factor_mk] at h1
    simp only [f0, RingHom.comp_apply]
    rw [hφC c, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact h1
  let lam : κ ≃+* ResidueField (D ⧸ W) := RingEquiv.ofBijective f0 hf0
  let m := Fintype.card (Fin n ⊕ {k : Fin s // k ∉ J})
  let eσ : Fin m ≃ (Fin n ⊕ {k : Fin s // k ∉ J}) := (Fintype.equivFin _).symm
  let θ : MvPowerSeries (Fin m) (ResidueField (D ⧸ W)) ≃+*
      MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ J}) κ :=
    logSpecialProjRedSeriesEquiv lam.symm eσ
  let Φ : MvPowerSeries (Fin m) (ResidueField (D ⧸ W)) →+* D ⧸ W := φ.comp (θ : _ →+* _)
  let ιS : ResidueField (D ⧸ W) →+* D ⧸ W := Φ.comp MvPowerSeries.C
  have hιS : ∀ c, residue (D ⧸ W) (ιS c) = c := by
    intro c
    simp only [ιS, Φ, RingHom.comp_apply, RingEquiv.coe_toRingHom, θ,
      logSpecialProjRedSeriesEquiv_C]
    exact lam.apply_symm_apply c
  let t : Fin m → D ⧸ W := fun i => Φ (MvPowerSeries.X i)
  have hΦX : ∀ i, Φ (MvPowerSeries.X i) = t i := fun _ => rfl
  have hte : ∀ v, φ (MvPowerSeries.X v) ∈ maximalIdeal (D ⧸ W) := by
    rintro (a | ⟨k, hk⟩)
    · rw [hφX]
      exact hfac _ (hψt a)
    · rw [hφX]
      simp only [muDecompVarEmb, Sum.map_inr]
      rw [hψe, Ideal.Quotient.factor_mk, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk W)
        Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ (hD.mem_maximalIdeal k)
  have htv : ∀ v, φ (MvPowerSeries.X v) = t (eσ.symm v) := by
    intro v
    simp only [t, Φ, RingHom.comp_apply, RingEquiv.coe_toRingHom, θ,
      logSpecialProjRedSeriesEquiv_X, Equiv.apply_symm_apply]
  have ht : ∀ i, t i ∈ maximalIdeal (D ⧸ W) := by
    intro i
    simp only [t, Φ, RingHom.comp_apply, RingEquiv.coe_toRingHom, θ,
      logSpecialProjRedSeriesEquiv_X]
    exact hte _
  have hJs : J.card ≤ s := by simpa using Finset.card_le_univ J
  have hcard : m = n + (s - J.card) := by
    simp only [m, Fintype.card_sum, Fintype.card_fin]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hn : ringKrullDim (D ⧸ W) = (m : WithBot ℕ∞) := by
    have h1 := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD J hW
    rw [hdim, show n + s = m + J.card by omega] at h1
    exact logSpecialProjRed_cancel' h1
  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal (D ⧸ W) := by
    refine le_antisymm ((maximalIdeal.isMaximal (D ⧸ W)).isPrime.radical_le_iff.mpr
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ht i))) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hPt, hP⟩ => ?_
    let χ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ W :=
      (Ideal.Quotient.factor hsp).comp ψ
    have hχfin : χ.Finite :=
      (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hsp)).comp hψfin
    have hcomap : P.comap χ = maximalIdeal _ := by
      refine le_antisymm (le_maximalIdeal (Ideal.IsPrime.comap χ (hK := hP)).ne_top) ?_
      rw [lengthBounds_maximalIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      show χ (MvPowerSeries.X v) ∈ P
      rcases v with a | ⟨k, hk⟩
      · have h := htv (Sum.inl a)
        rw [hφX] at h
        simp only [muDecompVarEmb, Sum.map_inl, id] at h
        show Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (Sum.inl a))) ∈ P
        rw [h]
        exact hPt (Ideal.subset_span ⟨_, rfl⟩)
      · by_cases hkJ : k ∈ J
        · show Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (Sum.inr ⟨k, hk⟩))) ∈ P
          rw [hψe, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
            (hW.le (Ideal.subset_span (Set.mem_image_of_mem e hkJ)))]
          exact P.zero_mem
        · have h := htv (Sum.inr ⟨k, hkJ⟩)
          rw [hφX] at h
          simp only [muDecompVarEmb, Sum.map_inr] at h
          show Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (Sum.inr ⟨k, hk⟩))) ∈ P
          rw [h]
          exact hPt (Ideal.subset_span ⟨_, rfl⟩)
    have hPmax : P.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' χ hχfin.to_isIntegral P ?_
      rw [hcomap]
      exact maximalIdeal.isMaximal _
    exact le_of_eq (IsLocalRing.eq_maximalIdeal hPmax).symm
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ιS hιS hn t ht hrad Φ rfl hΦX
  have hproj : IsProjection (D ⧸ W) Φ :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := hιS
      finite := hfin }
  have hφfin : φ.Finite := by
    have h : φ = Φ.comp (θ.symm : _ →+* _) := by
      ext x
      simp [Φ]
    rw [h]
    exact hfin.comp (RingHom.Finite.of_surjective _ θ.symm.surjective)
  have hrank : projectionRank (D ⧸ W) Φ = ClassDD.mu (D ⧸ W) := by
    rw [hμW]
    unfold projectionRank muDecompSubRank
    exact logTransport_genericRank_base θ φ hφfin
  have hinf : Infinite (ResidueField (D ⧸ W)) := by
    have := hD.infinite_residueField
    have hloc : IsLocalHom (Ideal.Quotient.mk W) := by
      refine ⟨fun a ha => ?_⟩
      by_contra hna
      have hm : Ideal.Quotient.mk W a ∈ maximalIdeal (D ⧸ W) := by
        rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).mpr hna)
      exact (mem_maximalIdeal _).mp hm ha
    exact Infinite.of_injective _ (ResidueField.map (Ideal.Quotient.mk W)).injective
  have hDD : IsClassDD (D ⧸ W) :=
    ⟨inferInstance, hcompS, hinf, ⟨m, Φ, hproj, fun v d hvd => by
      rcases mul_eq_zero.mp hvd with h | h
      · exact Or.inl (hinj (by rw [h, map_zero]))
      · exact Or.inr h⟩⟩
  obtain ⟨-, N, hN⟩ := ClassDD.isReductionProjection_of_projectionRank_eq_mu hDD hproj hrank
  refine ⟨N, ?_⟩
  rw [hN]
  refine Ideal.mul_mono_left ?_
  · rw [projectionIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.subset_span ⟨eσ i, ?_⟩
    show φ (MvPowerSeries.X (eσ i)) = t i
    rw [htv, Equiv.symm_apply_apply]

theorem logSpecialProjRed_main [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y)
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e)
    {N : ℕ} (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w)
    {φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y}
    (hφ : IsProjection (logSpecialQuot e y) φ)
    (hφY : ∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j))
    (hφu : ∀ k, φ (MvPowerSeries.X (Sum.inl (Sum.inr k))) = Ideal.Quotient.mk _ (u k))
    (hφe : ∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j)) :
    IsReductionProjection (logSpecialQuot e y) φ := by
  classical
  set J : Finset (Fin s) := Finset.univ.filter fun j => e j ∈ y with hJdef
  have hJiff : ∀ j, j ∈ J ↔ e j ∈ y := fun j => by simp [hJdef]
  obtain ⟨j₀, hj₀y⟩ := hJ
  have hj₀ : j₀ ∈ J := (hJiff j₀).2 hj₀y
  obtain ⟨κ, _, ψ, hinj, hfin, hcoef, hinl, hinr, hrank⟩ := logSpecialProjRed_psi hD j₀ g hL
  have hDy := logSpecial_isLogGerm hD y ⟨j₀, hj₀y⟩
  have hmax : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, z ∈ maximalIdeal D :=
    fun z hz => hL.1 ▸ Ideal.subset_span hz
  have hYm : ∀ j, Y j ∈ maximalIdeal D := fun j => hmax _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hum : ∀ k, u k ∈ maximalIdeal D := fun k => hmax _ (Or.inl (Or.inr ⟨k, rfl⟩))
  have hYum : ∀ i, Fin.append Y u i ∈ maximalIdeal D := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hYm j
    · rw [Fin.append_right]; exact hum j
  have hψt : ∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈
      (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j₀})) := fun i => by
    rw [hinl]; exact Ideal.mem_map_of_mem _ (hYum i)
  have hiff := muDecomp_logMu_eq_iff hD y hJiff hj₀ hDy ψ hL.2.1 hinj hfin hcoef hψt hinr hrank
  have hall := hiff.mp hμ
  have hcomp : ∀ W (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W),
      haveI := hW.isPrime; haveI := muDecomp_quot_isLocalRing D W
      ∃ N : ℕ, maximalIdeal (D ⧸ W) ^ (N + 1) ≤
        Ideal.span (Set.range fun v => muDecompSubMap D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW)
          (MvPowerSeries.X v)) * maximalIdeal (D ⧸ W) ^ N := by
    intro W hW
    obtain ⟨hWy, heq⟩ := hall W hW
    have h1 := muDecomp_localMu_le hD y ⟨j₀, hj₀⟩ hW hWy
    have h2 := muDecomp_mu_le_subRank hD hj₀ ψ hL.2.1 hinj hfin hcoef hψt hinr hW
    exact logSpecialProjRed_component hD hj₀ ψ hL.2.1 hfin hcoef hψt hinr hW
      (le_antisymm h2 (heq ▸ h1))

  set K := logSpecialIdeal e y with hKdef
  have hKne : K ≠ ⊤ := fun h =>
    (inferInstance : y.IsPrime).ne_top (top_le_iff.mp (h ▸ logSpecialIdeal_le e y))
  have : IsReduced (logSpecialQuot e y) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have : IsNoetherianRing (logSpecialQuot e y) := Ideal.Quotient.isNoetherianRing _
  set ID : Ideal D := Ideal.span (Set.range Y ∪ Set.range u ∪ {z | ∃ j, e j ∉ y ∧ z = e j})
    with hIDdef
  have hIDm : ID ≤ maximalIdeal D := by
    rw [hIDdef, Ideal.span_le]
    rintro _ ((⟨j, rfl⟩ | ⟨k, rfl⟩) | ⟨j, -, rfl⟩)
    · exact hYm j
    · exact hum k
    · exact hD.mem_maximalIdeal j
  have hmR : (maximalIdeal D).map (Ideal.Quotient.mk K) = maximalIdeal (logSpecialQuot e y) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hIR : projectionIdeal (logSpecialQuot e y) φ = ID.map (Ideal.Quotient.mk K) := by
    rw [projectionIdeal, hIDdef, Ideal.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      rcases v with ((j | k) | ⟨j, hj⟩)
      · exact ⟨Y j, Or.inl (Or.inl ⟨j, rfl⟩), (hφY j).symm⟩
      · exact ⟨u k, Or.inl (Or.inr ⟨k, rfl⟩), (hφu k).symm⟩
      · exact ⟨e j, Or.inr ⟨j, hj, rfl⟩, (hφe ⟨j, hj⟩).symm⟩
    · rintro ⟨z', hz', rfl⟩
      rcases hz' with ((⟨j, rfl⟩ | ⟨k, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact ⟨Sum.inl (Sum.inl j), hφY j⟩
      · exact ⟨Sum.inl (Sum.inr k), hφu k⟩
      · exact ⟨Sum.inr ⟨j, hj⟩, hφe ⟨j, hj⟩⟩
  have hIRm : projectionIdeal (logSpecialQuot e y) φ ≤ maximalIdeal (logSpecialQuot e y) := by
    rw [hIR, ← hmR]
    exact Ideal.map_mono hIDm
  have hmin : ∀ P ∈ minimalPrimes (logSpecialQuot e y), ∃ N : ℕ,
      maximalIdeal (logSpecialQuot e y) ^ (N + 1) ≤
        projectionIdeal (logSpecialQuot e y) φ * maximalIdeal (logSpecialQuot e y) ^ N ⊔ P := by
    intro P hP

    set W := P.comap (Ideal.Quotient.mk K) with hWdef
    have hWK : W ∈ K.minimalPrimes := by
      rw [Ideal.minimalPrimes_eq_comap]
      exact ⟨P, hP, rfl⟩
    have hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W := by
      have h1 : K.minimalPrimes = (Ideal.span (e '' ↑J)).minimalPrimes := by
        rw [hKdef, logSpecialIdeal, Ideal.radical_minimalPrimes]
        congr 2
        ext j
        simp [hJdef]
      have h2 := hWK
      rw [h1] at h2
      exact h2
    have := hW.isPrime
    have := muDecomp_quot_isLocalRing D W
    obtain ⟨NW, hNW⟩ := hcomp W hW
    have hsp := muDecomp_span_le D e hj₀ hW

    have hsub : Ideal.span (Set.range fun v => muDecompSubMap D e hj₀ ψ W hsp
        (MvPowerSeries.X v)) ≤ ID.map (Ideal.Quotient.mk W) := by
      rw [Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      have hX : muDecompSubMap D e hj₀ ψ W hsp (MvPowerSeries.X v) =
          Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (muDecompVarEmb (n := a + f) hj₀ v))) := by
        simp [muDecompSubMap]
      show muDecompSubMap D e hj₀ ψ W hsp (MvPowerSeries.X v) ∈ _
      rw [hX]
      rcases v with i | ⟨k, hk⟩
      · simp only [muDecompVarEmb, Sum.map_inl, id]
        rw [hinl, Ideal.Quotient.factor_mk]
        refine Ideal.mem_map_of_mem _ ?_
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]
          exact Ideal.subset_span (Or.inl (Or.inl ⟨j, rfl⟩))
        · rw [Fin.append_right]
          exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
      · simp only [muDecompVarEmb, Sum.map_inr]
        rw [hinr, Ideal.Quotient.factor_mk]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨k, fun h => hk ((hJiff k).2 h), rfl⟩))
    have hmW : (maximalIdeal D).map (Ideal.Quotient.mk W) = maximalIdeal (D ⧸ W) :=
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    have hkeyD : maximalIdeal D ^ (NW + 1) ≤ ID * maximalIdeal D ^ NW ⊔ W := by
      have h1 : (maximalIdeal D ^ (NW + 1)).map (Ideal.Quotient.mk W) ≤
          (ID * maximalIdeal D ^ NW).map (Ideal.Quotient.mk W) := by
        rw [Ideal.map_pow, hmW, Ideal.map_mul, Ideal.map_pow, hmW]
        exact hNW.trans (Ideal.mul_mono_left hsub)
      have h2 := Ideal.map_le_iff_le_comap.mp h1
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h2
      exact h2
    refine ⟨NW, ?_⟩
    have hPW : P = W.map (Ideal.Quotient.mk K) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P).symm
    rw [hIR, hPW, ← hmR, ← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.map_mul, ← Ideal.map_sup]
    exact Ideal.map_mono hkeyD
  obtain ⟨Nr, hNr⟩ := logSpecialProjRed_of_minimal (projectionIdeal (logSpecialQuot e y) φ) hIRm hmin
  exact ⟨hφ, Nr, hNr⟩

def logSpecialProjMuQ {R : Type u} [CommRing R] [IsLocalRing R] (W : Ideal R) : ℕ :=
  if h : W.IsPrime then (haveI := h; haveI := muDecomp_quot_isLocalRing R W; ClassDD.mu (R ⧸ W))
  else 0

theorem logSpecialProjCmu_sum {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsLocalRing (A ⧸ I.radical)] [IsReduced (A ⧸ I.radical)]
    (hT : IsClassDD (A ⧸ I.radical)) (hfin : I.minimalPrimes.Finite) :
    ClassDD.mu (A ⧸ I.radical) = ∑ W ∈ hfin.toFinset, logSpecialProjMuQ W := by
  classical
  have hfinT : (minimalPrimes (A ⧸ I.radical)).Finite :=
    minimalPrimes.finite_of_isNoetherianRing _
  rw [classDDComp_mu_eq_sum hT hfinT]
  have hF : ∀ P : hfinT.toFinset,
      (haveI := Ideal.minimalPrimes_isPrime ((Set.Finite.mem_toFinset hfinT).mp P.2)
       haveI := muDecomp_quot_isLocalRing (A ⧸ I.radical) P.1
       ClassDD.mu ((A ⧸ I.radical) ⧸ P.1)) = logSpecialProjMuQ P.1 := by
    intro P
    simp only [logSpecialProjMuQ]
    rw [dif_pos (Ideal.minimalPrimes_isPrime ((Set.Finite.mem_toFinset hfinT).mp P.2))]
  rw [Finset.sum_congr rfl fun P _ => hF P, Finset.sum_coe_sort hfinT.toFinset logSpecialProjMuQ]
  have hKmin : I.radical.minimalPrimes = I.minimalPrimes := Ideal.radical_minimalPrimes
  refine Finset.sum_nbij' (fun P => P.comap (Ideal.Quotient.mk I.radical))
    (fun W => W.map (Ideal.Quotient.mk I.radical)) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    rw [Set.Finite.mem_toFinset] at hP ⊢
    rw [← hKmin, Ideal.minimalPrimes_eq_comap]
    exact ⟨P, hP, rfl⟩
  · intro W hW
    rw [Set.Finite.mem_toFinset] at hW ⊢
    rw [← hKmin, Ideal.minimalPrimes_eq_comap] at hW
    obtain ⟨P, hP, rfl⟩ := hW
    rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact hP
  · intro P _
    exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P
  · intro W hW
    rw [Set.Finite.mem_toFinset] at hW
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr (hW.isPrime.radical_le_iff.mpr hW.le)
  · intro P hP
    rw [Set.Finite.mem_toFinset] at hP
    have hPp : P.IsPrime := Ideal.minimalPrimes_isPrime hP
    have hcp : (P.comap (Ideal.Quotient.mk I.radical)).IsPrime := Ideal.IsPrime.comap _
    have hle : I.radical ≤ P.comap (Ideal.Quotient.mk I.radical) := by
      intro z hz
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hz]
      exact P.zero_mem
    have hPeq : P = (P.comap (Ideal.Quotient.mk I.radical)).map (Ideal.Quotient.mk I.radical) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P).symm
    simp only [logSpecialProjMuQ, dif_pos hPp, dif_pos hcp]
    haveI := muDecomp_quot_isLocalRing (A ⧸ I.radical) P
    haveI := muDecomp_quot_isLocalRing A (P.comap (Ideal.Quotient.mk I.radical))
    let E : (A ⧸ I.radical) ⧸ P ≃+* A ⧸ P.comap (Ideal.Quotient.mk I.radical) :=
      (Ideal.quotEquivOfEq hPeq).trans (DoubleQuot.quotQuotEquivQuotOfLE hle)
    exact (ClassDDTransport.mu_eq E).symm

theorem logSpecialProj_localMu_sum [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) {W : Ideal D} (hW : (Ideal.span (e '' {j | e j ∈ y})).IsMinimalPrime W)
    (hWy : W ≤ y)
    (hfin : (W.map (algebraMap D (logCompletion (Localization.AtPrime y)))).minimalPrimes.Finite) :
    muDecompLocalMu D y W hWy = ∑ W' ∈ hfin.toFinset, logSpecialProjMuQ W' := by
  exact localMuSum_eq hD y hJ hW hWy hfin

theorem logSpecialProj_completion_mu_sum [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀)
    (y : Ideal D) [y.IsPrime] (hJ : ∃ j, e j ∈ y)
    (hfin : (Ideal.span (Set.range fun k => algebraMap D (logCompletion (Localization.AtPrime y))
      (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k)))).minimalPrimes.Finite) :
    ClassDD.mu (logSpecialCompletion e y) = ∑ W' ∈ hfin.toFinset, logSpecialProjMuQ W' := by
  have hDy := logSpecial_isLogGerm hD y hJ
  obtain ⟨hnt, hDD⟩ := logStratum_isClassDD hDy
  have : IsNoetherianRing (logCompletion (Localization.AtPrime y)) := hDy.isNoetherianRing
  have := logStratumInv_isReduced (D := logCompletion (Localization.AtPrime y))
    (e := logSubFamily e y)
  have : Nontrivial (logStratum (logCompletion (Localization.AtPrime y)) fun k =>
      algebraMap D (logCompletion (Localization.AtPrime y))
        (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) := hnt
  obtain ⟨E, -⟩ := logSpecialProj_stratumEquiv hD y hJ
  rw [ClassDDTransport.mu_eq E]
  exact logSpecialProjCmu_sum (A := logCompletion (Localization.AtPrime y)) _ hDD hfin

theorem logSpecialProj_quot_mu_sum [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀)
    (y : Ideal D) [y.IsPrime] (hJ : ∃ j, e j ∈ y)
    (hfin : (Ideal.span (e '' {j | e j ∈ y})).minimalPrimes.Finite) :
    ClassDD.mu (logSpecialQuot e y) = ∑ W ∈ hfin.toFinset, logSpecialProjMuQ W := by
  have : IsLocalRing (D ⧸ (Ideal.span (e '' {j | e j ∈ y})).radical) :=
    logSpecialQuot.isLocalRing e y
  have : IsReduced (D ⧸ (Ideal.span (e '' {j | e j ∈ y})).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  exact logSpecialProjCmu_sum (A := D) _ (logSpecialProj_isClassDD hD y hJ).1 hfin

theorem logSpecialProj_completion_mu [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y)
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e)
    {N : ℕ} (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w)
    {φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y}
    (hφ : IsProjection (logSpecialQuot e y) φ)
    (hφY : ∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j))
    (hφu : ∀ k, φ (MvPowerSeries.X (Sum.inl (Sum.inr k))) = Ideal.Quotient.mk _ (u k))
    (hφe : ∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j))
    (hred : IsReductionProjection (logSpecialQuot e y) φ) :
    ClassDD.mu (logSpecialCompletion e y) = ClassDD.mu (logSpecialQuot e y) := by
  classical
  set J : Finset (Fin s) := Finset.univ.filter fun j => e j ∈ y with hJdef
  have hJiff : ∀ j, j ∈ J ↔ e j ∈ y := fun j => by simp [hJdef]
  have hJset : ((J : Set (Fin s))) = {j | e j ∈ y} := by ext j; simp [hJdef]
  obtain ⟨j₀, hj₀y⟩ := hJ
  have hj₀ : j₀ ∈ J := (hJiff j₀).2 hj₀y
  obtain ⟨κ, _, ψ, hinj, hfin, hcoef, hinl, hinr, hrank⟩ := logSpecialProjRed_psi hD j₀ g hL
  have hDy := logSpecial_isLogGerm hD y ⟨j₀, hj₀y⟩
  have hmax : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, z ∈ maximalIdeal D :=
    fun z hz => hL.1 ▸ Ideal.subset_span hz
  have hYum : ∀ i, Fin.append Y u i ∈ maximalIdeal D := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hmax _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]; exact hmax _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have hψt : ∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈
      (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j₀})) := fun i => by
    rw [hinl]; exact Ideal.mem_map_of_mem _ (hYum i)
  have hiff := muDecomp_logMu_eq_iff hD y hJiff hj₀ hDy ψ hL.2.1 hinj hfin hcoef hψt hinr hrank
  have hall := hiff.mp hμ

  have hWeq : ∀ W (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W),
      ∃ hWy : W ≤ y, muDecompLocalMu D y W hWy = logSpecialProjMuQ W := by
    intro W hW
    obtain ⟨hWy, heq⟩ := hall W hW
    have h1 := muDecomp_localMu_le hD y ⟨j₀, hj₀⟩ hW hWy
    have h2 := muDecomp_mu_le_subRank hD hj₀ ψ hL.2.1 hinj hfin hcoef hψt hinr hW
    refine ⟨hWy, ?_⟩
    simp only [logSpecialProjMuQ, dif_pos hW.isPrime]
    exact le_antisymm h1 (heq ▸ h2)

  set D₂ := logCompletion (Localization.AtPrime y) with hD₂
  have : IsNoetherianRing D₂ := hDy.isNoetherianRing
  have : Module.Flat D (Localization.AtPrime y) := IsLocalization.flat _ y.primeCompl
  have : Module.Flat D D₂ := Module.Flat.trans D (Localization.AtPrime y) D₂
  have : Algebra.HasGoingDown D D₂ := inferInstance
  set I : Ideal D := Ideal.span (e '' {j | e j ∈ y}) with hIdef
  set I₂ : Ideal D₂ := Ideal.span (Set.range fun k => algebraMap D D₂
    (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) with hI₂def
  have hset : (algebraMap D D₂) '' (e '' {j | e j ∈ y}) =
      Set.range (fun k => algebraMap D D₂ (e (J.orderEmbOfFin rfl k))) := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      have hjJ : j ∈ J := (hJiff j).2 hj
      have : j ∈ Set.range (J.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hjJ
      obtain ⟨k, hk⟩ := this
      refine ⟨k, ?_⟩
      show algebraMap D D₂ (e (J.orderEmbOfFin rfl k)) = _
      rw [hk]
    · rintro ⟨k, rfl⟩
      exact ⟨e (J.orderEmbOfFin rfl k), ⟨_, (hJiff _).1 (Finset.orderEmbOfFin_mem J rfl k), rfl⟩, rfl⟩
  have hII : I.map (algebraMap D D₂) = I₂ := by
    rw [hIdef, hI₂def, Ideal.map_span, hset]
  have hfinB : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing D I
  have hfinA : I₂.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing D₂ I₂
  have hIJ : Ideal.span (e '' ↑J) = I := by rw [hIdef, hJset]

  have hmaps : ∀ W' ∈ hfinA.toFinset, W'.comap (algebraMap D D₂) ∈ hfinB.toFinset := by
    intro W' hW'
    rw [Set.Finite.mem_toFinset] at hW' ⊢
    rw [← hII] at hW'
    exact muDecomp_isMinimalPrime_comap hW'
  have hfib : ∀ W ∈ hfinB.toFinset, ∀ hfinW : (W.map (algebraMap D D₂)).minimalPrimes.Finite,
      hfinA.toFinset.filter (fun W' => W'.comap (algebraMap D D₂) = W) = hfinW.toFinset := by
    intro W hW hfinW
    rw [Set.Finite.mem_toFinset] at hW
    ext W'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hW'A, hc⟩
      refine ⟨⟨hW'A.isPrime, ?_⟩, fun Q hQ hQW' => hW'A.2 ⟨hQ.1, ?_⟩ hQW'⟩
      · rw [Ideal.map_le_iff_le_comap, hc]
      · rw [← hII]
        exact (Ideal.map_mono hW.le).trans hQ.2
    · intro hW'
      obtain ⟨h1, h2⟩ := muDecomp_isMinimalPrime_of_map hW hW'
      rw [hII] at h1
      exact ⟨h1, h2⟩
  calc ClassDD.mu (logSpecialCompletion e y) = ∑ W' ∈ hfinA.toFinset, logSpecialProjMuQ W' :=
        logSpecialProj_completion_mu_sum hD y ⟨j₀, hj₀y⟩ hfinA
    _ = ∑ W ∈ hfinB.toFinset, ∑ W' ∈ hfinA.toFinset.filter
          (fun W' => W'.comap (algebraMap D D₂) = W), logSpecialProjMuQ W' :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ W ∈ hfinB.toFinset, logSpecialProjMuQ W := by
        refine Finset.sum_congr rfl fun W hW => ?_
        have hW' : (Ideal.span (e '' ↑J)).IsMinimalPrime W := by
          rw [hIJ]; exact (Set.Finite.mem_toFinset hfinB).mp hW
        obtain ⟨hWy, hWeq'⟩ := hWeq W hW'
        have hfinW : (W.map (algebraMap D D₂)).minimalPrimes.Finite :=
          Ideal.finite_minimalPrimes_of_isNoetherianRing D₂ _
        rw [hfib W hW hfinW, ← hWeq',
          logSpecialProj_localMu_sum hD y ⟨j₀, hj₀y⟩ ((Set.Finite.mem_toFinset hfinB).mp hW) hWy
          hfinW]
    _ = ClassDD.mu (logSpecialQuot e y) := (logSpecialProj_quot_mu_sum hD y ⟨j₀, hj₀y⟩ hfinB).symm

theorem logSpecialProj_reduction [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y)
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e)
    {N : ℕ} (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w)
    {φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y}
    (hφ : IsProjection (logSpecialQuot e y) φ)
    (hφY : ∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j))
    (hφu : ∀ k, φ (MvPowerSeries.X (Sum.inl (Sum.inr k))) = Ideal.Quotient.mk _ (u k))
    (hφe : ∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j)) :
    IsReductionProjection (logSpecialQuot e y) φ ∧
      ClassDD.mu (logSpecialCompletion e y) = ClassDD.mu (logSpecialQuot e y) := by
  have h1 := logSpecialProjRed_main hD y hJ hμ g hL hφ hφY hφu hφe
  exact ⟨h1, logSpecialProj_completion_mu hD y hJ hμ g hL hφ hφY hφu hφe h1⟩

private theorem logSpecialProjSp5_hom_ext {k σ S : Type*} [Field k] [Fintype σ] [CommRing S]
    (I : Ideal S) [IsAdicComplete I S] (Φ₁ Φ₂ : MvPowerSeries σ k →+* S)
    (hC : ∀ c, Φ₁ (MvPowerSeries.C c) = Φ₂ (MvPowerSeries.C c))
    (hX : ∀ t, Φ₁ (MvPowerSeries.X t) = Φ₂ (MvPowerSeries.X t))
    (hI : ∀ t, Φ₁ (MvPowerSeries.X t) ∈ I) : Φ₁ = Φ₂ := by
  set E := Fintype.equivFin σ with hE
  set R := (MvPowerSeries.renameEquiv k E).symm with hR
  have hRC : ∀ c : k, R (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by
    rw [hR, MvPowerSeries.renameEquiv_symm]
    exact MvPowerSeries.rename_C _ c
  have hRX : ∀ t, R (MvPowerSeries.X t) = MvPowerSeries.X (E.symm t) := fun t => by
    rw [hR, MvPowerSeries.renameEquiv_symm]
    exact MvPowerSeries.rename_X _ t
  have h := LocalInvariant.improvement_hom_ext I (Φ₁.comp R.toRingEquiv.toRingHom)
    (Φ₂.comp R.toRingEquiv.toRingHom)
    (RingHom.ext fun c => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_ringEquiv]
      rw [hRC, hC])
    (fun t => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_ringEquiv]
      rw [hRX, hX])
    (fun t => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_ringEquiv]
      rw [hRX]
      exact hI _)
  refine RingHom.ext fun q => ?_
  have h2 := RingHom.congr_fun h (MvPowerSeries.renameEquiv k E q)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_ringEquiv, hR, AlgEquiv.symm_apply_apply] at h2
  exact h2

private theorem logSpecialProjSp5_kill_rename {κ ρ τ : Type*} [Field κ] [Fintype τ]
    (q : MvPowerSeries (ρ ⊕ τ) κ) :
    MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (Fintype.card τ))
        (MvPowerSeries.renameEquiv κ (Equiv.sumCongr (Equiv.refl ρ) (Fintype.equivFin τ)) q) =
      MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) q := by
  ext b
  rw [MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_killCompl,
    MvPowerSeries.renameEquiv_apply]
  have hemb : (Function.Embedding.inl : ρ ↪ ρ ⊕ τ).trans
      (Equiv.sumCongr (Equiv.refl ρ) (Fintype.equivFin τ)).toEmbedding =
      (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (Fintype.card τ)) :=
    Function.Embedding.ext fun _ => rfl
  rw [← hemb, Finsupp.embDomain_trans_apply]
  exact MvPowerSeries.coeff_embDomain_rename
    (Equiv.sumCongr (Equiv.refl ρ) (Fintype.equivFin τ)).toEmbedding q _

private theorem logSpecialProjSp5_chain {κ ρ τ ι : Type*} [Field κ] [Fintype ρ] [Fintype τ]
    [Finite ι] {p N : ℕ} [Fact p.Prime] [CharP κ p] [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hcard : Fintype.card ρ + Fintype.card τ ≤ N)
    (F : MonicSystem (MvPowerSeries (ρ ⊕ τ) κ) ι) :
    (F.map (MvPowerSeries.killCompl (R := κ)
        (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)).toRingHom).inv g ≤ F.inv g := by
  set α := (MvPowerSeries.renameEquiv κ
    (Equiv.sumCongr (Equiv.refl ρ) (Fintype.equivFin τ))).toRingEquiv with hα
  have h1 := F.inv_map_ringEquiv α (Equiv.sumCongr (Equiv.refl ρ) (Fintype.equivFin τ)) g
  have h2 := (solveCore_chain g hg (Fintype.card τ) hcard (F.map α.toRingHom)).1
  have hcomp : (MvPowerSeries.killCompl (R := κ)
      (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (Fintype.card τ))).toRingHom.comp α.toRingHom =
      (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)).toRingHom :=
    RingHom.ext fun q => logSpecialProjSp5_kill_rename q
  rw [MonicSystem.map_map, hcomp, h1] at h2
  exact h2

private theorem logSpecialProjSp5_admissible_of_eval {E : Type*} [CommRing E] [IsLocalRing E]
    {σ ι : Type*} [Fintype σ] {Φ : MvPowerSeries σ (ResidueField E) →+* E} (hΦ : IsProjection E Φ)
    {x : ι → E} {F P : MonicSystem (MvPowerSeries σ (ResidueField E)) ι}
    (hF : IsCharacteristicSystem E Φ x F) (hP : ∀ i, Polynomial.eval₂ Φ (x i) (P.f i) = 0)
    {c : ι → MvPowerSeries σ (ResidueField E)} {C : Centre σ (ResidueField E)}
    (h : P.Admissible c C) : F.Admissible c C := by
  classical
  let _ := Φ.toAlgebra
  have hfin : Module.Finite (MvPowerSeries σ (ResidueField E)) E := hΦ.finite
  have hν : ∀ (g : MvPowerSeries σ (ResidueField E)) (a : ℝ), 0 ≤ a → (g ∈ C.ideal a ↔
      (a : WithTop ℝ) ≤ LocalInvariant.rootIdealValuation C (algebraMap
        (MvPowerSeries σ (ResidueField E))
        (AlgebraicClosure (FractionRing (MvPowerSeries σ (ResidueField E)))) g)) :=
    fun g a _ => (LocalInvariant.rootIdealValuation_algebraMap C g a).symm
  rw [F.admissible_iff_roots c C h.1 _ hν]
  have hP' := (P.admissible_iff_roots c C h.1 _ hν).1 h
  intro i θ hθ
  refine hP' i θ ?_
  rw [Polynomial.mem_roots ((P.monic i).map _).ne_zero]
  obtain ⟨S, m, -, hm, -, hprod⟩ :=
    genericCharpoly_eq_prod_geometricPoint (R := MvPowerSeries σ (ResidueField E)) (E := E)
  have hχ : projectionCharpoly E Φ (x i) =
      genericCharpoly (MvPowerSeries σ (ResidueField E)) E (x i) := by
    unfold projectionCharpoly
    rw [dif_pos hfin]
  have hFi : (F.f i).map (algebraMap (MvPowerSeries σ (ResidueField E))
      (AlgebraicClosure (FractionRing (MvPowerSeries σ (ResidueField E))))) =
      ∏ gp ∈ S, (Polynomial.X - Polynomial.C (gp (x i))) ^ m gp := by
    rw [IsScalarTower.algebraMap_eq (MvPowerSeries σ (ResidueField E))
      (FractionRing (MvPowerSeries σ (ResidueField E)))
      (AlgebraicClosure (FractionRing (MvPowerSeries σ (ResidueField E)))),
      ← Polynomial.map_map, hF.map_eq i, hχ, hprod (x i)]
  have hroot := Polynomial.isRoot_of_mem_roots hθ
  rw [hFi, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨gp, hgS, hg0⟩ := hroot
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    pow_eq_zero_iff (by have := hm gp hgS; omega), sub_eq_zero] at hg0
  rw [hg0, Polynomial.IsRoot, Polynomial.eval_map]
  have hcomp : algebraMap (MvPowerSeries σ (ResidueField E))
      (AlgebraicClosure (FractionRing (MvPowerSeries σ (ResidueField E)))) =
      (gp : E →+* AlgebraicClosure (FractionRing (MvPowerSeries σ (ResidueField E)))).comp Φ := by
    refine RingHom.ext fun v => ?_
    rw [RingHom.comp_apply, ← RingHom.algebraMap_toAlgebra Φ]
    exact (gp.commutes v).symm
  rw [hcomp]
  have h2 := Polynomial.hom_eval₂ (P.f i) Φ
    (gp : E →+* AlgebraicClosure (FractionRing (MvPowerSeries σ (ResidueField E)))) (x i)
  rw [hP i, map_zero] at h2
  exact h2.symm

private theorem logSpecialProjSp5_nontrivial (hD : IsLogGerm D e p₀ N₀) :
    Nontrivial (logStratum D e) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.radical_eq_top, Ideal.eq_top_iff_one]
  intro h1
  have hle : Ideal.span (Set.range e) ≤ maximalIdeal D := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hD.mem_maximalIdeal j
  exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 (hle h1))

private theorem logSpecialProjSp5_ideal_le (e : Fin s → D) (y : Ideal D) :
    logSpecialIdeal e y ≤ (Ideal.span (Set.range e)).radical :=
  Ideal.radical_mono (Ideal.span_mono (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩))

private theorem logSpecialProjSp5_le_restrict {N : ℕ} (g : Gauge N) (hD : IsLogGerm D e p₀ N₀)
    (y : Ideal D) [y.IsPrime] {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {u : Fin f → D} {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w)
    {φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y}
    (hφ : IsProjection (logSpecialQuot e y) φ)
    (htf : IsTorsionFreeVia (logSpecialQuot e y) φ)
    (hφY : ∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j))
    (hφu : ∀ k, φ (MvPowerSeries.X (Sum.inl (Sum.inr k))) = Ideal.Quotient.mk _ (u k))
    (hφe : ∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j))
    {fJ : MonicSystem (MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
      (ResidueField (logSpecialQuot e y))) (Fin m)}
    (hfJ : IsCharacteristicSystem (logSpecialQuot e y) φ
      (fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i)) fJ) :
    logInv1 D e g ≤ (fJ.map (MvPowerSeries.killCompl (R := ResidueField (logSpecialQuot e y))
      (Function.Embedding.inl : (Fin a ⊕ Fin f) ↪ (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})).toRingHom).inv g := by
  classical
  have hnt : Nontrivial (logStratum D e) := logSpecialProjSp5_nontrivial hD
  have hroot : ∀ i, Polynomial.eval₂ φ (Ideal.Quotient.mk (logSpecialIdeal e y) (x i))
      (fJ.f i) = 0 := fun i => by
    let _ := φ.toAlgebra
    have hfin : Module.Finite (MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
      (ResidueField (logSpecialQuot e y))) (logSpecialQuot e y) := hφ.finite
    have h := aeval_eq_zero_of_torsionFree (fun v d hvd => htf v d hvd)
      (Ideal.Quotient.mk (logSpecialIdeal e y) (x i)) (fJ.f i) (by
        rw [hfJ.map_eq i]
        unfold projectionCharpoly
        exact dif_pos hfin)
    rwa [Polynomial.aeval_def] at h

  have hle := logSpecialProjSp5_ideal_le e y
  set πJS : logSpecialQuot e y →+* logStratum D e := Ideal.Quotient.factor hle with hπJS
  have hπmk : ∀ d, πJS (Ideal.Quotient.mk _ d) = logStratumMk D e d := fun d =>
    Ideal.Quotient.factor_mk hle d
  have hπsurj : Function.Surjective πJS := Ideal.Quotient.factor_surjective hle
  have : IsLocalHom πJS := IsLocalHom.of_surjective πJS hπsurj
  have : IsLocalHom φ := hφ.isLocalHom
  set ε : ResidueField (logSpecialQuot e y) ≃+* ResidueField (logStratum D e) :=
    RingEquiv.ofBijective (ResidueField.map πJS) ⟨(ResidueField.map πJS).injective, fun z => by
      obtain ⟨d, rfl⟩ := residue_surjective z
      obtain ⟨d', rfl⟩ := hπsurj d
      exact ⟨residue _ d', ResidueField.map_residue πJS d'⟩⟩ with hε
  have hεr : ∀ d, ε (residue _ d) = residue _ (πJS d) := fun d => ResidueField.map_residue πJS d
  set ι : ResidueField (logStratum D e) →+* logStratum D e :=
    (πJS.comp φ).comp (MvPowerSeries.C.comp (ε.symm : ResidueField (logStratum D e) →+*
      ResidueField (logSpecialQuot e y))) with hιdef
  have hι : ∀ c, residue (logStratum D e) (ι c) = c := fun c => by
    show residue _ (πJS (φ (MvPowerSeries.C (ε.symm c)))) = c
    rw [← hεr, hφ.residue_apply_C, RingEquiv.apply_symm_apply]

  obtain ⟨Φ, hΦC, hΦX, hΦ, hsurjS⟩ :=
    logStratumInv_exists_projection hD hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.2 ι hι
  obtain ⟨FS, hFS⟩ := LocalInvariant.exists_isCharacteristicSystem hΦ
    (fun i => logStratumMk D e (x i))

  set θ₁ : MvPowerSeries (Fin a ⊕ Fin f) (ResidueField (logSpecialQuot e y)) ≃+*
      MvPowerSeries (Fin a ⊕ Fin f) (ResidueField (logStratum D e)) :=
    { MvPowerSeries.map (ε : ResidueField (logSpecialQuot e y) →+* ResidueField (logStratum D e))
      with
      invFun := MvPowerSeries.map (ε.symm : ResidueField (logStratum D e) →+*
        ResidueField (logSpecialQuot e y))
      left_inv := fun q => by ext b; simp
      right_inv := fun q => by ext b; simp } with hθ₁
  set θ := θ₁.trans (MvPowerSeries.renameEquiv (ResidueField (logStratum D e))
    (finSumFinEquiv : Fin a ⊕ Fin f ≃ Fin (a + f))).toRingEquiv with hθ
  have hθapp : ∀ q, θ q = MvPowerSeries.rename (R := ResidueField (logStratum D e))
      (finSumFinEquiv : Fin a ⊕ Fin f ≃ Fin (a + f))
      (MvPowerSeries.map (ε : ResidueField (logSpecialQuot e y) →+* ResidueField (logStratum D e))
        q) := fun q => rfl
  set kill := (MvPowerSeries.killCompl (R := ResidueField (logSpecialQuot e y))
    (Function.Embedding.inl : (Fin a ⊕ Fin f) ↪ (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})) with hkill

  have hid : (Φ.comp θ.toRingHom).comp kill.toRingHom = πJS.comp φ := by
    have := logStratumInv_isAdicComplete hD
    symm
    refine logSpecialProjSp5_hom_ext (maximalIdeal (logStratum D e)) _ _ (fun c => ?_)
      (fun t => ?_) (fun t => ?_)
    · have hk : kill (MvPowerSeries.C c) = MvPowerSeries.C c := MvPowerSeries.killCompl_C c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [hk, hθapp, MvPowerSeries.map_C, MvPowerSeries.rename_C, ← RingHom.comp_apply Φ, hΦC]
      show _ = πJS (φ (MvPowerSeries.C (ε.symm (ε c))))
      rw [RingEquiv.symm_apply_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rcases t with (j | k) | j
      · have hk : kill (MvPowerSeries.X (Sum.inl (Sum.inl j))) = MvPowerSeries.X (Sum.inl j) :=
          MvPowerSeries.killCompl_X (Sum.inl j)
        rw [hk, hθapp, MvPowerSeries.map_X, MvPowerSeries.rename_X, hΦX, hφY, hπmk,
          finSumFinEquiv_apply_left, Fin.append_left]
      · have hk : kill (MvPowerSeries.X (Sum.inl (Sum.inr k))) = MvPowerSeries.X (Sum.inr k) :=
          MvPowerSeries.killCompl_X (Sum.inr k)
        rw [hk, hθapp, MvPowerSeries.map_X, MvPowerSeries.rename_X, hΦX, hφu, hπmk,
          finSumFinEquiv_apply_right, Fin.append_right]
      · have hk : kill (MvPowerSeries.X (Sum.inr j)) = 0 :=
          MvPowerSeries.killCompl_X_eq_zero (by rintro ⟨r, hr⟩; cases hr)
        rw [hk, map_zero, map_zero, hφe, hπmk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩))
    · refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
      have h1 : IsUnit (φ (MvPowerSeries.X t)) := (isUnit_map_iff πJS _).1 hu
      have h2 := (isUnit_map_iff φ _).1 h1
      rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at h2
      exact not_isUnit_zero h2

  set Psys := (fJ.map kill.toRingHom).map θ.toRingHom with hPsys
  have hPev : ∀ i, Polynomial.eval₂ Φ (logStratumMk D e (x i)) (Psys.f i) = 0 := fun i => by
    rw [hPsys, MonicSystem.map_f, MonicSystem.map_f, Polynomial.eval₂_map, Polynomial.eval₂_map,
      hid, ← hπmk, ← Polynomial.hom_eval₂, hroot i, map_zero]
  calc logInv1 D e g = ClassDD.inv (logStratum D e) g := by rw [logInv1, dif_pos hnt]
    _ ≤ FS.inv g := by
        refine le_iInf₂ fun c C => le_iInf fun h => ?_
        obtain ⟨F, e', hw, -⟩ := LocalInvariant.exists_weightedProjection_of_admissible hΦ hsurjS hFS h
        refine (iInf_le (fun F : WeightedProjection (logStratum D e) =>
          ENNReal.ofReal (g.psi F.w)) F).trans (le_of_eq ?_)
        rw [show C.w = F.w ∘ e' from funext fun s => (hw s).symm, LocalInvariant.psi_comp_equiv]
    _ ≤ Psys.inv g := le_iInf₂ fun c C => le_iInf fun h =>
        FS.inv_le g (logSpecialProjSp5_admissible_of_eval hΦ hFS hPev h)
    _ = (fJ.map kill.toRingHom).inv g :=
        MonicSystem.inv_map_ringEquiv _ θ (finSumFinEquiv : Fin a ⊕ Fin f ≃ Fin (a + f)) g

private theorem logSpecialProjSp5_le_of_reduction [IsNoetherianRing D] [NeZero N₀]
    (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {u : Fin f → D} {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w)
    {φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y}
    (hφ : IsReductionProjection (logSpecialQuot e y) φ)
    (htf : IsTorsionFreeVia (logSpecialQuot e y) φ)
    (hφY : ∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j))
    (hφu : ∀ k, φ (MvPowerSeries.X (Sum.inl (Sum.inr k))) = Ideal.Quotient.mk _ (u k))
    (hφe : ∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i => Ideal.Quotient.mk _ (x i))) :
    logInv1 D e g ≤ ClassDD.inv (logSpecialQuot e y) g := by
  classical
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hgp : g.Good p := hg p hD.le_residueChar
  obtain ⟨hDD, hdimJ, hcharJ⟩ := logSpecialProj_isClassDD hD y hJ
  have : CharP (ResidueField (logSpecialQuot e y)) p := by
    rw [hpdef, ← hcharJ]
    exact ringChar.charP _
  obtain ⟨fJ, hfJ⟩ := LocalInvariant.exists_isCharacteristicSystem hφ.isProjection
    (fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i))
  have hcard : Fintype.card (Fin a ⊕ Fin f) + Fintype.card {j // e j ∉ y} ≤ N₀ := by
    obtain ⟨n, hn1, hn, -⟩ := hD.equidimensional
    rw [hL.2.1] at hn
    have hnaf : a + f + s = n := by exact_mod_cast hn
    have hT := Fintype.card_subtype_le (fun j : Fin s => e j ∉ y)
    simp only [Fintype.card_sum, Fintype.card_fin] at hT ⊢
    omega
  calc logInv1 D e g ≤ _ := logSpecialProjSp5_le_restrict g hD y hL hφ.isProjection htf hφY hφu hφe hfJ
    _ ≤ fJ.inv g := logSpecialProjSp5_chain g hgp hcard fJ
    _ = ClassDD.inv (logSpecialQuot e y) g := (ClassDD.inv_eq_inv hDD g hgp hdimJ hφ hsurj hfJ).symm

theorem logSpecialProj_inv1_le [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e) :
    logInv1 D e g ≤ ClassDD.inv (logSpecialQuot e y) g := by
  obtain ⟨-, m, a, f, x, Y, u, w, hL⟩ := logGerm_exists_lift g (hg _ hD.le_residueChar) hD
  obtain ⟨φ, hφ, htf, hφY, hφu, hφe, hsurj⟩ := logSpecialProj_exists hD y hJ g hL
  exact logSpecialProjSp5_le_of_reduction g hg hD y hJ hL
    (logSpecialProj_reduction hD y hJ hμ g hL hφ hφY hφu hφe).1 htf hφY hφu hφe hsurj

section LiftOfEq

open Polynomial
open scoped TensorProduct

private theorem logSpecialProjSp6_le_of_eval {R V : Type*} [CommRing R] [CommRing V] (φ : V →+* R)
    (ν : RealValuation R) {P : V[X]} (hPm : P.Monic) {d : R}
    (hP : P.eval₂ φ d = 0) {r : ℝ}
    (hc : ∀ l, 1 ≤ l → l ≤ P.natDegree →
      (((l : ℝ) * r : ℝ) : WithTop ℝ) ≤ ν (φ (P.coeff (P.natDegree - l)))) :
    ((r : ℝ) : WithTop ℝ) ≤ ν d := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have htr : t < r := by exact_mod_cast hlt
  set n := P.natDegree with hn
  have hsplit : P.eval₂ φ d = d ^ n + ∑ i ∈ Finset.range n, φ (P.coeff i) * d ^ i := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
    congr 1
    rw [← hn, hPm.coeff_natDegree, map_one, one_mul]
  have hdn : ν (d ^ n) = (((n : ℝ) * t : ℝ) : WithTop ℝ) := by
    rw [ν.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hrest : ((((n : ℝ) * t + (r - t)) : ℝ) : WithTop ℝ) ≤
      ν (∑ i ∈ Finset.range n, φ (P.coeff i) * d ^ i) := by
    apply AddValuation.map_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have hl1 : 1 ≤ n - i := by omega
    have hln : n - i ≤ n := Nat.sub_le n i
    have hci := hc (n - i) hl1 hln
    rw [show n - (n - i) = i by omega] at hci
    rw [ν.map_mul, ν.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    refine le_trans ?_ (add_le_add hci le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := by rw [Nat.cast_sub hi.le]
    rw [hcast]
    have h1 : (1 : ℝ) ≤ (n : ℝ) - i := by
      have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 htr.le) (sub_nonneg.2 h1)]
  have hsum0 : d ^ n = -(∑ i ∈ Finset.range n, φ (P.coeff i) * d ^ i) := by
    rw [eq_neg_iff_add_eq_zero, ← hsplit, hP]
  have hge : ((((n : ℝ) * t + (r - t)) : ℝ) : WithTop ℝ) ≤ ν (d ^ n) := by
    rw [hsum0, ν.map_neg]
    exact hrest
  rw [hdn, WithTop.coe_le_coe] at hge
  linarith

private theorem logSpecialProjSp6_le_prod {R ι : Type*} [CommRing R] (ν : RealValuation R) (t : Finset ι)
    (a : ι → ℝ) (f : ι → R) (h : ∀ s ∈ t, ((a s : ℝ) : WithTop ℝ) ≤ ν (f s)) :
    (((∑ s ∈ t, a s) : ℝ) : WithTop ℝ) ≤ ν (∏ s ∈ t, f s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ν.map_one]
  | insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb, ν.map_mul, WithTop.coe_add]
    exact add_le_add (h b (Finset.mem_insert_self b t))
      (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

private theorem logSpecialProjSp6_le_of_mem_ideal {σ k R : Type*} [Fintype σ] [Field k] [CommRing R]
    (C : Centre σ k) (φ : MvPowerSeries σ k →+* R) (ν : RealValuation R) (h0 : ∀ z, 0 ≤ ν z)
    {r : ℝ} (hr : 0 ≤ r) (hY : ∀ s, ((C.w s * r : ℝ) : WithTop ℝ) ≤ ν (φ (C.Y s))) (a : ℝ)
    {g : MvPowerSeries σ k} (hg : g ∈ C.ideal a) : ((a * r : ℝ) : WithTop ℝ) ≤ ν (φ g) := by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    have hmon : (((exponentWeight C.w b) * r : ℝ) : WithTop ℝ) ≤ ν (φ (familyMonomial C.Y b)) := by
      rw [familyMonomial, map_prod, exponentWeight, Finset.sum_mul]
      refine logSpecialProjSp6_le_prod ν Finset.univ _ _ fun s _ => ?_
      rw [map_pow, ν.map_pow]
      have hs := hY s
      calc ((((b s : ℝ) * C.w s * r) : ℝ) : WithTop ℝ) = (b s) • (((C.w s * r : ℝ)) : WithTop ℝ) := by
            rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_assoc]
        _ ≤ (b s) • ν (φ (C.Y s)) := nsmul_le_nsmul_right hs _
    refine le_trans ?_ hmon
    rw [WithTop.coe_le_coe]
    exact mul_le_mul_of_nonneg_right hb hr
  | zero => rw [map_zero, ν.map_zero]; exact le_top
  | add x y _ _ hx hy =>
    rw [map_add]
    exact le_trans (le_min hx hy) (ν.map_add _ _)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, ν.map_mul]
    calc ((a * r : ℝ) : WithTop ℝ) = 0 + ((a * r : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ _ := add_le_add (h0 _) hx

private theorem logSpecialProjSp6_eval₂_eq_zero {D : Type*} [CommRing D] [IsLocalRing D] {σ : Type*}
    [Fintype σ] {φ : MvPowerSeries σ (IsLocalRing.ResidueField D) →+* D}
    (hφ : IsProjection D φ) (htf : IsTorsionFreeVia D φ) {x : D}
    {P : (MvPowerSeries σ (IsLocalRing.ResidueField D))[X]}
    (hP : P.map (algebraMap _ (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField D)))) =
      projectionCharpoly D φ x) : P.eval₂ φ x = 0 := by
  classical
  let V := MvPowerSeries σ (IsLocalRing.ResidueField D)
  let K := FractionRing V
  let _ := φ.toAlgebra
  have hfin : Module.Finite V D := hφ.finite
  have hχ : projectionCharpoly D φ x = genericCharpoly V D x := by
    unfold projectionCharpoly
    rw [dif_pos hfin]
  have h0 : (Algebra.TensorProduct.includeRight : D →ₐ[V] K ⊗[V] D) (Polynomial.aeval x P) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, Algebra.TensorProduct.includeRight_apply,
      ← Polynomial.aeval_map_algebraMap K, hP, hχ, aeval_genericCharpoly]
  have h1 : TensorProduct.mk V K D 1 (Polynomial.aeval x P) = 0 := h0
  have hloc : IsLocalizedModule (nonZeroDivisors V) (TensorProduct.mk V K D 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors V) K (TensorProduct.mk V K D 1)).mpr
      (TensorProduct.isBaseChange V D K)
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors V) _).mp h1
  have hs0 : (s : V) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have h2 : φ s * Polynomial.aeval x P = 0 := hs
  rcases htf _ _ h2 with h | h
  · exact absurd h hs0
  · exact h

private theorem logSpecialProjSp6_one_le_of_pow {R : Type*} [CommRing R] (ν : RealValuation R)
    {x : R} {m : ℕ} (hm : 1 ≤ m) {c : ℕ → R}
    (hc : ∀ l ∈ Finset.Icc 1 m, ((l : ℝ) : WithTop ℝ) ≤ ν (c l)) (K : ℕ)
    (hF : (((((K + 1 : ℕ) : ℝ) * m) : ℝ) : WithTop ℝ) ≤
      ν ((x ^ m + ∑ l ∈ Finset.Icc 1 m, c l * x ^ (m - l)) ^ (K + 1))) :
    (1 : WithTop ℝ) ≤ ν x := by
  set F := x ^ m + ∑ l ∈ Finset.Icc 1 m, c l * x ^ (m - l) with hFdef
  have hFm : ((m : ℝ) : WithTop ℝ) ≤ ν F := by
    rw [ν.map_pow] at hF
    rcases eq_or_ne (ν F) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
      rw [← hs, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_le_coe] at hF
      rw [← hs, WithTop.coe_le_coe]
      have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      exact le_of_mul_le_mul_left hF hK
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have ht1 : t < 1 := by exact_mod_cast hlt
  have hxm : ν (x ^ m) = (((m : ℝ) * t : ℝ) : WithTop ℝ) := by
    rw [ν.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hrest : ((((m : ℝ) * t + (1 - t)) : ℝ) : WithTop ℝ) ≤
      ν (∑ l ∈ Finset.Icc 1 m, c l * x ^ (m - l)) := by
    apply AddValuation.map_le_sum
    intro l hl
    have hl' := Finset.mem_Icc.1 hl
    rw [ν.map_mul, ν.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    refine le_trans ?_ (add_le_add (hc l hl) le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_le_coe, Nat.cast_sub hl'.2]
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl'.1
    nlinarith
  have hsplit : x ^ m = F - ∑ l ∈ Finset.Icc 1 m, c l * x ^ (m - l) := by
    rw [hFdef]; ring
  have hge : min (((m : ℝ) : WithTop ℝ)) ((((m : ℝ) * t + (1 - t)) : ℝ) : WithTop ℝ) ≤
      ν (x ^ m) := by
    rw [hsplit, sub_eq_add_neg F]
    refine le_trans (min_le_min hFm ?_) (ν.map_add _ _)
    rw [ν.map_neg]
    exact hrest
  rw [hxm] at hge
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases min_le_iff.1 hge with h | h
  · rw [WithTop.coe_le_coe] at h
    nlinarith
  · rw [WithTop.coe_le_coe] at h
    linarith

private theorem logSpecialProjSp6_le_of_mem_monomialIdeal {R : Type*} [CommRing R] {k : ℕ}
    (ν : RealValuation R) (h0 : ∀ z, 0 ≤ ν z) (z : Fin k → R) (n : Fin k → ℕ) {N : ℕ}
    (hN : 0 < N) (hz : ∀ j, ((((n j : ℝ) / N) : ℝ) : WithTop ℝ) ≤ ν (z j)) (K : ℕ) {y : R}
    (hy : y ∈ valuativeMonomialIdeal z n K) : ((((K : ℝ) / N) : ℝ) : WithTop ℝ) ≤ ν y := by
  classical
  induction hy using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    refine le_trans ?_ (logSpecialProjSp6_le_prod ν Finset.univ (fun j => (β j : ℝ) * ((n j : ℝ) / N))
      _ fun j _ => ?_)
    · rw [WithTop.coe_le_coe]
      have e : ∑ j, (β j : ℝ) * ((n j : ℝ) / N) = (((∑ j, n j * β j : ℕ)) : ℝ) / N := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hβ) hNr.le
    · rw [ν.map_pow]
      calc ((((β j : ℝ) * ((n j : ℝ) / N)) : ℝ) : WithTop ℝ)
          = (β j) • ((((n j : ℝ) / N) : ℝ) : WithTop ℝ) := by
            rw [← WithTop.coe_nsmul, nsmul_eq_mul]
        _ ≤ (β j) • ν (z j) := nsmul_le_nsmul_right (hz j) _
  | zero => rw [ν.map_zero]; exact le_top
  | add x y _ _ hx hy => exact le_trans (le_min hx hy) (ν.map_add _ _)
  | smul c x _ hx =>
    rw [smul_eq_mul, ν.map_mul]
    calc ((((K : ℝ) / N) : ℝ) : WithTop ℝ) = 0 + ((((K : ℝ) / N) : ℝ) : WithTop ℝ) :=
          (zero_add _).symm
      _ ≤ _ := add_le_add (h0 _) hx

private theorem logSpecialProjSp6_map_monomialIdeal {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {k : ℕ} (z : Fin k → R) (n : Fin k → ℕ) (K : ℕ) :
    (valuativeMonomialIdeal z n K).map f = valuativeMonomialIdeal (fun i => f (z i)) n K := by
  rw [valuativeMonomialIdeal, valuativeMonomialIdeal, Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨β, hβ, by simp [map_prod, map_pow]⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨_, ⟨β, hβ, rfl⟩, by simp [map_prod, map_pow]⟩

private theorem logSpecialProjSp6_killCompl_mem {ρ τ k : Type*} [Fintype ρ] [Fintype τ] [Field k]
    (W : ρ ⊕ τ → ℝ) (hW : ∀ s, 0 ≤ W s) (a : ℝ) {g : MvPowerSeries (ρ ⊕ τ) k}
    (hg : g ∈ (Centre.standard W hW).ideal a) :
    MvPowerSeries.killCompl (R := k) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) g ∈
      (Centre.standard (fun t => W (Sum.inl t)) (fun _ => hW _)).ideal a := by
  classical
  rw [Centre.mem_ideal_iff _ (φ := AlgEquiv.refl) (fun s => rfl)] at hg ⊢
  intro b hb
  have hb' : MvPowerSeries.coeff (Finsupp.embDomain Function.Embedding.inl b) g ≠ 0 := by
    rw [← MvPowerSeries.coeff_killCompl]
    exact hb
  have h := hg _ hb'
  show a ≤ exponentWeight (fun t => W (Sum.inl t)) b
  refine le_trans h (le_of_eq ?_)
  simp only [exponentWeight, Centre.standard, Fintype.sum_sum_type]
  have h2 : ∀ t : τ, (Finsupp.embDomain (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) b) (Sum.inr t) = 0 :=
    fun t => Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
  have h1 : ∀ t : ρ, (Finsupp.embDomain (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) b) (Sum.inl t) = b t :=
    fun t => Finsupp.embDomain_apply_self _ _ t
  simp

private theorem logSpecialProjSp6_natWeight (q : ℚ) (hq : 0 ≤ q) {N : ℕ} (hN0 : 0 < N) (hN : q.den ∣ N) :
    ∃ n : ℕ, (q : ℝ) = (n : ℝ) / N := by
  obtain ⟨c, rfl⟩ := hN
  refine ⟨c * q.num.toNat, ?_⟩
  have h1 : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  have hc : (c : ℚ) ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; simp at hN0
    exact_mod_cast this
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have h2 : ((c * q.num.toNat : ℕ) : ℚ) / ((q.den * c : ℕ) : ℚ) = q := by
    push_cast
    rw [show ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) by norm_cast, h1]
    rw [mul_comm (q.den : ℚ) c, mul_div_mul_left _ _ hc]
    exact Rat.num_div_den q
  have h3 := congrArg (fun r : ℚ => (r : ℝ)) h2
  simp only [Rat.cast_div, Rat.cast_natCast] at h3
  exact h3.symm

private theorem logSpecialProjSp6_equation (hD : IsLogGerm D e p₀ N₀) {m' a : ℕ} {x : Fin m' → D}
    {Y : Fin a → D} {w : Fin a → ℚ} (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hx : ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1) :
    ∃ (N : ℕ) (n : Fin a → ℕ), 0 < N ∧ (∀ j, ((w j : ℚ) : ℝ) = (n j : ℝ) / N) ∧
      ∀ i, ∃ (m : ℕ) (c : ℕ → D) (K : ℕ), 1 ≤ m ∧
        (∀ l, c l ∈ valuativeMonomialIdeal Y n (l * N)) ∧
        (x i ^ m + ∑ l ∈ Finset.Icc 1 m, c l * x i ^ (m - l)) ^ (K + 1) ∈
          Ideal.span (Set.range e) := by
  classical
  have := hD.isNoetherianRing
  have : IsReduced (logStratum D e) := logStratumInv_isReduced
  set N : ℕ := ∏ j, (w j).den with hNdef
  have hN0 : 0 < N := Finset.prod_pos fun j _ => (w j).den_pos
  have hn : ∀ j, ∃ n : ℕ, ((w j : ℚ) : ℝ) = (n : ℝ) / N := fun j =>
    logSpecialProjSp6_natWeight (w j) (hw j).1.le hN0
      (Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j))
  choose n hn using hn
  refine ⟨N, n, hN0, hn, fun i => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hweights : (fun j => ((w j : ℚ) : ℝ)) = (1 / (N : ℝ)) • fun j => ((n j : ℕ) : ℝ) := by
    funext j
    rw [hn j, Pi.smul_apply, smul_eq_mul]
    ring
  have hlev := hx i
  rw [hweights, valuativeLevel_smul_weights _ _ _ (by positivity),
    show (1 : ℝ) / (1 / (N : ℝ)) = ((N : ℕ) : ℝ) by field_simp] at hlev
  obtain ⟨m, c, hm, hc, heq⟩ := (valuativeLevel_iff_equation _ n N _).1 hlev
  have hlift : ∀ l, ∃ d ∈ valuativeMonomialIdeal Y n (l * N), logStratumMk D e d = c l := by
    intro l
    have hl := hc l
    rw [← logSpecialProjSp6_map_monomialIdeal] at hl
    exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hl
  choose d hd hdmk using hlift
  refine ⟨m, d, ?_⟩
  have hker : x i ^ m + ∑ l ∈ Finset.Icc 1 m, d l * x i ^ (m - l) ∈
      (Ideal.span (Set.range e)).radical := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_add, map_sum, map_mul, map_pow]
    simp only [logStratumMk] at hdmk heq
    rw [← heq]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hdmk l]
  obtain ⟨K, hK⟩ := hker
  exact ⟨K, hm, hd, by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hK⟩

private def logSpecialProjSp6W {a f : ℕ} (w : Fin a → ℚ) (y : Ideal D) (e : Fin s → D) (M : ℝ) :
    (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y} → ℝ :=
  Sum.elim (Sum.elim (fun j => (w j : ℝ)) 0) (fun _ => M)

theorem logSpecialProjSp6W_nonneg {a f : ℕ} {w : Fin a → ℚ} (hw : ∀ j, 0 ≤ w j) (y : Ideal D)
    (e : Fin s → D) {M : ℝ} (hM : 0 ≤ M) (t : (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) :
    0 ≤ logSpecialProjSp6W w y e M t := by
  rcases t with (j | k) | j
  · show (0 : ℝ) ≤ (w j : ℝ)
    exact_mod_cast hw j
  · exact le_rfl
  · exact hM

private theorem logSpecialProjSp6_mem_rootIdeal (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    {N : ℕ} (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w)
    {φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y}
    (hφ : IsProjection (logSpecialQuot e y) φ)
    (hφY : ∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j))
    (hφe : ∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j)) :
    ∃ (M : ℝ) (hM : 0 ≤ M), ∀ i, Ideal.Quotient.mk (logSpecialIdeal e y) (x i) ∈
      LocalInvariant.rootIdeal hφ (Centre.standard (logSpecialProjSp6W (f := f) w y e M)
        (logSpecialProjSp6W_nonneg (fun j => (hL.2.2.1 j).1.le) y e hM)) 1 := by
  classical
  obtain ⟨N', n, hN0, hn, heqs⟩ := logSpecialProjSp6_equation hD hL.2.2.1 hL.2.2.2.2
  choose mm cc KK hmm hcc hKK using heqs
  set M : ℝ := ∑ i, ((KK i + 1 : ℕ) : ℝ) * mm i with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => by positivity
  have hMi : ∀ i, ((KK i + 1 : ℕ) : ℝ) * mm i ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => ((KK i + 1 : ℕ) : ℝ) * (mm i : ℝ))
      (fun i _ => by positivity) (Finset.mem_univ i)
  refine ⟨M, hM, fun i => ?_⟩
  set C := Centre.standard (k := ResidueField (logSpecialQuot e y))
    (logSpecialProjSp6W (f := f) w y e M)
    (logSpecialProjSp6W_nonneg (fun j => (hL.2.2.1 j).1.le) y e hM) with hCdef
  rw [LocalInvariant.rootIdeal_mem_iff]
  intro gg hgg
  set ν : RealValuation (logSpecialQuot e y) := (LocalInvariant.rootIdealValuation C).comap gg
    with hνdef
  have h0 : ∀ z, 0 ≤ ν z := fun z => LocalInvariant.rootIdeal_nonneg hφ C gg hgg z
  have hval : ∀ t, ((logSpecialProjSp6W (f := f) w y e M t : ℝ) : WithTop ℝ) ≤
      ν (φ (MvPowerSeries.X t)) := by
    intro t
    show _ ≤ LocalInvariant.rootIdealValuation C (gg (φ (MvPowerSeries.X t)))
    rw [show gg (φ (MvPowerSeries.X t)) = algebraMap _ _ (MvPowerSeries.X t) from
      DFunLike.congr_fun hgg _, LocalInvariant.rootIdealValuation_algebraMap]
    exact Centre.standard_X_mem_ideal _ _ t
  have hY' : ∀ j, ((((n j : ℝ) / N') : ℝ) : WithTop ℝ) ≤
      ν (Ideal.Quotient.mk (logSpecialIdeal e y) (Y j)) := by
    intro j
    rw [← hφY j, ← hn j]
    exact hval (Sum.inl (Sum.inl j))
  have he' : ∀ t, ((M : ℝ) : WithTop ℝ) ≤ ν (Ideal.Quotient.mk (logSpecialIdeal e y) (e t)) := by
    intro t
    by_cases ht : e t ∈ y
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 (show e t ∈ logSpecialIdeal e y from
        Ideal.le_radical (Ideal.subset_span (Set.mem_image_of_mem e ht))), ν.map_zero]
      exact le_top
    · rw [← hφe ⟨t, ht⟩]
      exact hval (Sum.inr ⟨t, ht⟩)
  have hspan : ∀ z ∈ Ideal.span (Set.range e),
      ((M : ℝ) : WithTop ℝ) ≤ ν (Ideal.Quotient.mk (logSpecialIdeal e y) z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t, rfl⟩ := hz
      exact he' t
    | zero => rw [map_zero, ν.map_zero]; exact le_top
    | add z z' _ _ hz hz' =>
      rw [map_add]
      exact le_trans (le_min hz hz') (ν.map_add _ _)
    | smul c z _ hz =>
      rw [smul_eq_mul, map_mul, ν.map_mul]
      calc ((M : ℝ) : WithTop ℝ) = 0 + ((M : ℝ) : WithTop ℝ) := (zero_add _).symm
        _ ≤ _ := add_le_add (h0 _) hz
  have hc : ∀ l ∈ Finset.Icc 1 (mm i), ((l : ℝ) : WithTop ℝ) ≤
      ν (Ideal.Quotient.mk (logSpecialIdeal e y) (cc i l)) := by
    intro l _
    have hmem : Ideal.Quotient.mk (logSpecialIdeal e y) (cc i l) ∈ valuativeMonomialIdeal
        (fun j => Ideal.Quotient.mk (logSpecialIdeal e y) (Y j)) n (l * N') := by
      rw [← logSpecialProjSp6_map_monomialIdeal]
      exact Ideal.mem_map_of_mem _ (hcc i l)
    have h := logSpecialProjSp6_le_of_mem_monomialIdeal ν h0 _ n hN0 hY' _ hmem
    have hNr : (N' : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    rwa [Nat.cast_mul, mul_div_assoc, div_self hNr, mul_one] at h
  have hF : (((((KK i + 1 : ℕ) : ℝ) * mm i) : ℝ) : WithTop ℝ) ≤
      ν ((Ideal.Quotient.mk (logSpecialIdeal e y) (x i) ^ mm i + ∑ l ∈ Finset.Icc 1 (mm i),
        Ideal.Quotient.mk (logSpecialIdeal e y) (cc i l) *
          Ideal.Quotient.mk (logSpecialIdeal e y) (x i) ^ (mm i - l)) ^ (KK i + 1)) := by
    have h := hspan _ (hKK i)
    simp only [map_pow, map_add, map_sum, map_mul] at h
    exact le_trans (WithTop.coe_le_coe.2 (hMi i)) h
  have := logSpecialProjSp6_one_le_of_pow ν (hmm i) hc (KK i) hF
  rw [← WithTop.coe_one] at this
  exact this

private theorem logSpecialProjSp6_admissible_restrict (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] {N : ℕ} (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {u : Fin f → D} {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w)
    {φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y}
    (hφ : IsProjection (logSpecialQuot e y) φ)
    (hφY : ∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j))
    (hφe : ∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j))
    {F : MonicSystem (MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
      (ResidueField (logSpecialQuot e y))) (Fin m)}
    (hF : IsCharacteristicSystem (logSpecialQuot e y) φ
      (fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i)) F)
    (hw0 : ∀ t, 0 ≤ Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ) t) :
    (F.map (MvPowerSeries.killCompl (R := ResidueField (logSpecialQuot e y))
      (Function.Embedding.inl : (Fin a ⊕ Fin f) ↪ (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})).toRingHom).Admissible
      0 (Centre.standard (Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ)) hw0) := by
  obtain ⟨M, hM, hmem⟩ := logSpecialProjSp6_mem_rootIdeal hD y g hL hφ hφY hφe
  refine ⟨fun t => ?_, fun i l hl1 hl => ?_⟩
  · rcases t with j | k
    · show ((w j : ℚ) : ℝ) ≤ 1
      exact_mod_cast (hL.2.2.1 j).2
    · show (0 : ℝ) ≤ 1
      exact zero_le_one
  · have h := (LocalInvariant.rootIdeal_mem_iff_coeff hφ _ (F.monic i) (hF.map_eq i) 1).1
      (hmem i) l (by rw [F.natDegree_eq i]; exact hl)
    rw [F.natDegree_eq i, mul_one] at h
    have h2 := logSpecialProjSp6_killCompl_mem _ _ _ h
    rw [show (0 : Fin m → MvPowerSeries (Fin a ⊕ Fin f) (ResidueField (logSpecialQuot e y))) i = 0
      from rfl, taylor_zero]
    show Polynomial.coeff ((F.f i).map _) (F.deg - l) ∈ _
    rw [Polynomial.coeff_map]
    exact h2

private theorem logSpecialProjSp6_familyMonomial_mem {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {Z : σ → MvPowerSeries σ k} {w' : σ → ℝ} (hZ : ∀ s, Z s ∈ C.ideal (w' s)) (β : σ →₀ ℕ) :
    familyMonomial Z β ∈ C.ideal (exponentWeight w' β) := by
  classical
  have hpow : ∀ (s : σ) (n : ℕ), Z s ^ n ∈ C.ideal ((n : ℝ) * w' s) := by
    intro s n
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]; trivial
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul ih (hZ s))
  have hprod : ∀ t : Finset σ, ∏ s ∈ t, Z s ^ β s ∈ C.ideal (∑ s ∈ t, (β s : ℝ) * w' s) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]; trivial
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (hpow a (β a)) ih)
  exact hprod Finset.univ

private theorem logSpecialProjSp6_ideal_le {σ k : Type*} [Fintype σ] [Field k] (C C' : Centre σ k)
    (hY : ∀ s, C.Y s ∈ C'.ideal (C.w s)) (a : ℝ) : C.ideal a ≤ C'.ideal a := by
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  exact C'.ideal_antitone hβ (logSpecialProjSp6_familyMonomial_mem C' hY β)

private theorem logSpecialProjSp6_level_of_rootIdeal {E : Type*} [CommRing E] [IsLocalRing E] {σ : Type*}
    [Fintype σ] {φ : MvPowerSeries σ (ResidueField E) →+* E} (hφ : IsProjection E φ)
    (htf : IsTorsionFreeVia E φ) (C : Centre σ (ResidueField E)) {k : ℕ} (z : Fin k → E)
    (ω : Fin k → ℝ) (hz : ∀ s, C.w s = 0 ∨ ∃ j, C.w s = ω j ∧ φ (C.Y s) = z j) {d : E}
    (hd : d ∈ LocalInvariant.rootIdeal hφ C 1) : d ∈ valuativeLevel z ω 1 := by
  intro ν _ h0 r hr hzr
  obtain ⟨P, hPm, hP⟩ := LocalInvariant.rootIdeal_exists_charpoly hφ d
  have hcoeff := (LocalInvariant.rootIdeal_mem_iff_coeff hφ C hPm hP 1).1 hd
  have hP0 := logSpecialProjSp6_eval₂_eq_zero hφ htf hP
  have hY : ∀ s, ((C.w s * r : ℝ) : WithTop ℝ) ≤ ν (φ (C.Y s)) := by
    intro s
    rcases hz s with h | ⟨j, hw, hφj⟩
    · rw [h, zero_mul]
      exact h0 _
    · rw [hw, hφj]
      exact hzr j
  rw [one_mul]
  refine logSpecialProjSp6_le_of_eval φ ν hPm hP0 fun l _ hl => ?_
  have h := logSpecialProjSp6_le_of_mem_ideal C φ ν h0 hr hY _ (hcoeff l hl)
  rwa [mul_one] at h

private theorem logSpecialProjSp6_lift_ker (y : Ideal D) [y.IsPrime] {a f : ℕ}
    {φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y}
    (hφe : ∀ j, φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j))
    {q : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))}
    (hq : MvPowerSeries.killCompl (R := ResidueField (logSpecialQuot e y))
      (Function.Embedding.inl : (Fin a ⊕ Fin f) ↪ (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) q = 0) :
    ∃ d ∈ Ideal.span (Set.range e), Ideal.Quotient.mk (logSpecialIdeal e y) d = φ q := by
  have h1 := logBasicMu_sub_rename_killCompl_mem
    (Function.Embedding.inl : (Fin a ⊕ Fin f) ↪ (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) q
  rw [hq, map_zero, sub_zero] at h1
  have h2 : φ q ∈ (Ideal.span (Set.range e)).map (Ideal.Quotient.mk (logSpecialIdeal e y)) := by
    have h3 := Ideal.mem_map_of_mem φ h1
    rw [Ideal.map_span] at h3
    refine (Ideal.span_le.2 ?_) h3
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases t with t | t
    · exact absurd ⟨t, rfl⟩ ht
    · rw [hφe t]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, rfl⟩)
  exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h2

private theorem logSpecialProjSp6_chain_eq {κ ρ τ ι : Type*} [Field κ] [Fintype ρ] [Fintype τ]
    [Finite ι] {p N : ℕ} [Fact p.Prime] [CharP κ p] [NeZero N] (g : Gauge N) (hg : g.Good p)
    (hcard : Fintype.card ρ + Fintype.card τ ≤ N)
    (hcomp : ∀ q : MvPowerSeries (ρ ⊕ τ) κ, MvPowerSeries.killCompl (R := κ)
        (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (Fintype.card τ))
        (MvPowerSeries.renameEquiv κ (Equiv.sumCongr (Equiv.refl ρ) (Fintype.equivFin τ)) q) =
      MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) q)
    (F : MonicSystem (MvPowerSeries (ρ ⊕ τ) κ) ι) {c : ι → MvPowerSeries (ρ ⊕ τ) κ}
    {v : Centre (ρ ⊕ τ) κ} (hopt : F.IsOptimal g c v)
    (heq : (F.map (MvPowerSeries.killCompl (R := κ)
      (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)).toRingHom).inv g = F.inv g) :
    ∃ v' : Centre ρ κ, (F.map (MvPowerSeries.killCompl (R := κ)
        (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)).toRingHom).IsOptimal g
        (fun i => MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) (c i)) v' ∧
      ∀ a, v'.ideal a = (v.ideal a).map
        (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)).toRingHom := by
  set E := Equiv.sumCongr (Equiv.refl ρ) (Fintype.equivFin τ) with hE
  set α := (MvPowerSeries.renameEquiv κ E).toRingEquiv with hα
  have hcompR : (MvPowerSeries.killCompl (R := κ)
      (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (Fintype.card τ))).toRingHom.comp α.toRingHom =
      (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)).toRingHom :=
    RingHom.ext fun q => hcomp q
  obtain ⟨vα, hoptα, hIα⟩ := MonicSystem.IsOptimal.map_ringEquiv F α E g hopt
  have hinvα := F.inv_map_ringEquiv α E g
  have heq' : ((F.map α.toRingHom).map (MvPowerSeries.killCompl (R := κ)
      (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (Fintype.card τ))).toRingHom).inv g =
      (F.map α.toRingHom).inv g := by
    rw [MonicSystem.map_map, hcompR, heq, hinvα]
  obtain ⟨v', hopt', hI'⟩ :=
    (solveCore_chain g hg (Fintype.card τ) hcard (F.map α.toRingHom)).2 _ vα hoptα heq'
  refine ⟨v', ?_, fun a => ?_⟩
  · rw [MonicSystem.map_map, hcompR] at hopt'
    have hc : (fun i => MvPowerSeries.killCompl (R := κ)
        (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (Fintype.card τ)) (α (c i))) =
        fun i => MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) (c i) :=
      funext fun i => hcomp (c i)
    rw [hc] at hopt'
    exact hopt'
  · rw [hI' a, hIα a, Ideal.map_map, hcompR]

end LiftOfEq

theorem logSpecialProj_lift_of_eq [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1)
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e)
    (heq : ClassDD.inv (logSpecialQuot e y) g = logInv1 D e g) :
    ∃ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D) (w' : Fin a' → ℚ),
      IsLogGermLift (e := e) g x' Y' u' w' ∧
        ∀ i, Ideal.Quotient.mk (logSpecialIdeal e y) (x' i) ∈
          valuativeLevel (fun j => Ideal.Quotient.mk (logSpecialIdeal e y) (Y' j))
            (fun j => (w' j : ℝ)) 1 := by
  classical

  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hgp : g.Good p := hg p hD.le_residueChar
  obtain ⟨hctop, m, a, f, x, Y, u, w, hL⟩ := logGerm_exists_lift g hgp hD

  obtain ⟨φ, hφ, htf, hφY, hφu, hφe, hsurj⟩ := logSpecialProj_exists hD y hJ g hL
  have hred := (logSpecialProj_reduction hD y hJ hμ g hL hφ hφY hφu hφe).1
  obtain ⟨hDD, hdimJ, hcharJ⟩ := logSpecialProj_isClassDD hD y hJ
  have : CharP (ResidueField (logSpecialQuot e y)) p := ringChar.of_eq hcharJ
  obtain ⟨F, hF⟩ := LocalInvariant.exists_isCharacteristicSystem hφ
    (fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i))
  have hinvJ : ClassDD.inv (logSpecialQuot e y) g = F.inv g :=
    ClassDD.inv_eq_inv hDD g hgp hdimJ hred hsurj hF
  have hσN := LocalInvariant.card_lt_of_isProjection hDD hφ hdimJ
  have hcardσ : Fintype.card ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) =
      Fintype.card (Fin a ⊕ Fin f) + Fintype.card {j // e j ∉ y} := Fintype.card_sum
  have hFinv : F.inv g = logInv1 D e g := by rw [← hinvJ, heq]
  obtain ⟨c0, v, hopt⟩ := MonicSystem.exists_isOptimal F g hgp hσN.le (by rw [hFinv]; exact hctop)

  set π := MvPowerSeries.killCompl (R := ResidueField (logSpecialQuot e y))
    (Function.Embedding.inl : (Fin a ⊕ Fin f) ↪ (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) with hπdef
  have hπsurj : Function.Surjective π := fun q =>
    ⟨MvPowerSeries.rename (Function.Embedding.inl : (Fin a ⊕ Fin f) ↪ (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) q,
      MvPowerSeries.killCompl_rename_app q⟩
  have hwnn : ∀ j, (0 : ℝ) ≤ (w j : ℝ) := fun j => by exact_mod_cast (hL.2.2.1 j).1.le
  have hw0 : ∀ t, 0 ≤ Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ) t := by
    rintro (j | k)
    · exact hwnn j
    · exact le_rfl
  have hadm0 := logSpecialProjSp6_admissible_restrict hD y g hL hφ hφY hφe hF hw0
  have hρτ : Fintype.card (Fin a ⊕ Fin f) + Fintype.card {j // e j ∉ y} < N₀ := hcardσ ▸ hσN
  have hρ : Fintype.card (Fin a ⊕ Fin f) ≤ N₀ := by omega
  have hcardaf : Fintype.card (Fin a) + Fintype.card (Fin f) ≤ N₀ := by
    rw [← Fintype.card_sum]; exact hρ
  have hpsi0 : g.psi (Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ)) = g.psi (fun j => (w j : ℝ)) :=
    g.psi_sum_elim_zero hwnn hcardaf
  have hle1 := logSpecialProjSp5_le_restrict g hD y hL hφ htf hφY hφu hφe hF
  have hle2 : (F.map π.toRingHom).inv g ≤ logInv1 D e g := by
    refine ((F.map π.toRingHom).inv_le g hadm0).trans (le_of_eq ?_)
    show ENNReal.ofReal (g.psi (Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ))) = _
    rw [hpsi0, hL.2.2.2.1]
  have hres : (F.map π.toRingHom).inv g = F.inv g := by
    rw [hFinv]; exact le_antisymm hle2 hle1
  obtain ⟨v', hopt', hI'⟩ := logSpecialProjSp6_chain_eq g hgp hρτ.le logSpecialProjSp5_kill_rename F hopt hres
  have hopt0 : (F.map π.toRingHom).IsOptimal g 0 (Centre.standard _ hw0) := by
    refine ⟨hadm0, ?_⟩
    show ENNReal.ofReal (g.psi (Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ))) = _
    rw [hpsi0, hL.2.2.2.1, hres, hFinv]
  have hpe := MonicSystem.IsOptimal.pairEquiv (F.map π.toRingHom) g hgp hρ hopt' hopt0

  have hXmem : ∀ j : Fin a, ∃ U ∈ v.ideal (w j : ℝ),
      π U = MvPowerSeries.X (Sum.inl j) := by
    intro j
    have h1 : (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin a ⊕ Fin f)
        (ResidueField (logSpecialQuot e y))) ∈ (Centre.standard _ hw0).ideal (w j : ℝ) :=
      Centre.standard_X_mem_ideal _ hw0 (Sum.inl j)
    rw [← hpe.1 (w j : ℝ), hI' (w j : ℝ)] at h1
    exact (Ideal.mem_map_iff_of_surjective _ hπsurj).1 h1
  choose U hU hπU using hXmem
  have hbmem : ∀ i, ∃ b ∈ v.ideal 1, π b = π (c0 i) := by
    intro i
    have h1 := hpe.2 i
    simp only [Pi.zero_apply, sub_zero] at h1
    rw [hI' 1] at h1
    exact (Ideal.mem_map_iff_of_surjective _ hπsurj).1 h1
  choose b hb hπb using hbmem
  set h : Fin a → MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
      (ResidueField (logSpecialQuot e y)) :=
    fun j => U j - MvPowerSeries.X (Sum.inl (Sum.inl j)) with hhdef
  have hh : ∀ j, π (h j) = 0 := by
    intro j
    simp only [hhdef, map_sub, hπU j]
    rw [hπdef, show (Sum.inl (Sum.inl j) : (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) =
      (Function.Embedding.inl : (Fin a ⊕ Fin f) ↪ (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (Sum.inl j)
      from rfl, MvPowerSeries.killCompl_X, sub_self]
  have hc'' : ∀ i, π (c0 i - b i) = 0 := fun i => by rw [map_sub, hπb i, sub_self]

  let C'' : Centre ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y)) :=
    ⟨Sum.elim (Sum.elim (fun j => MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j)
        (fun k => MvPowerSeries.X (Sum.inl (Sum.inr k)))) (fun t => MvPowerSeries.X (Sum.inr t)),
      logSpecialProjSp6W (f := f) w y e 0, solveCore_isParameters h hh,
      logSpecialProjSp6W_nonneg (fun j => (hL.2.2.1 j).1.le) y e le_rfl⟩
  have hC''Y : ∀ t, C''.Y t ∈ v.ideal (C''.w t) := by
    rintro ((j | k) | t)
    · show MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j ∈ v.ideal (w j : ℝ)
      rw [hhdef]
      simp only [add_sub_cancel]
      exact hU j
    · rw [show C''.w (Sum.inl (Sum.inr k)) = 0 from rfl, v.ideal_of_nonpos le_rfl]; trivial
    · rw [show C''.w (Sum.inr t) = 0 from rfl, v.ideal_of_nonpos le_rfl]; trivial
  have hpsiv : g.psi v.w = g.psi (fun j => (w j : ℝ)) := by
    have h1 := hopt.2
    rw [hFinv, ← hL.2.2.2.1] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (g.psi_nonneg v.nonneg)
      (g.psi_nonneg hwnn)).1 h1
  have hpsiC : g.psi C''.w = g.psi (fun j => (w j : ℝ)) := by
    show g.psi (Sum.elim (Sum.elim (fun j => (w j : ℝ)) 0) (0 : {j // e j ∉ y} → ℝ)) = _
    rw [g.psi_sum_elim_zero hw0 (by omega), hpsi0]
  have hequiv : C''.Equiv v := solveCore_centre_equiv g hσN.le C'' v
    (logSpecialProjSp6_ideal_le C'' v hC''Y) (by rw [hpsiv, hpsiC])

  have hroot : ∀ i, Ideal.Quotient.mk (logSpecialIdeal e y) (x i) - φ (c0 i - b i) ∈
      LocalInvariant.rootIdeal hφ C'' 1 := by
    intro i
    rw [LocalInvariant.rootIdeal_congr hφ hequiv 1]
    have h1 := ((LocalInvariant.rootIdeal_admissible_iff hφ hF c0 v).1 hopt.1).2 i
    have h2 := LocalInvariant.rootIdeal_map_le hφ v 1 (Ideal.mem_map_of_mem φ (hb i))
    have h3 := Ideal.add_mem _ h1 h2
    have h4 : Ideal.Quotient.mk (logSpecialIdeal e y) (x i) - φ (c0 i - b i) =
        Ideal.Quotient.mk (logSpecialIdeal e y) (x i) - φ (c0 i) + φ (b i) := by
      rw [map_sub]; ring
    rw [h4]
    exact h3

  have hdx : ∀ i, ∃ d ∈ Ideal.span (Set.range e),
      Ideal.Quotient.mk (logSpecialIdeal e y) d = φ (c0 i - b i) :=
    fun i => logSpecialProjSp6_lift_ker y hφe (hc'' i)
  choose d hd hdmk using hdx
  have hdy : ∀ j, ∃ d ∈ Ideal.span (Set.range e),
      Ideal.Quotient.mk (logSpecialIdeal e y) d = φ (h j) :=
    fun j => logSpecialProjSp6_lift_ker y hφe (hh j)
  choose dY hdY hdYmk using hdy
  refine ⟨m, a, f, fun i => x i - d i, fun j => Y j + dY j, u, w, ?_, fun i => ?_⟩
  · refine logLift_of_sub_mem g hD hL (fun i => ?_) (fun j => ?_)
    · rw [sub_sub_cancel_left]
      exact (Ideal.neg_mem_iff _).2 (hd i)
    · rw [add_sub_cancel_left]
      exact hdY j
  · have hz : ∀ t, C''.w t = 0 ∨ ∃ j, C''.w t = (w j : ℝ) ∧
        φ (C''.Y t) = Ideal.Quotient.mk (logSpecialIdeal e y) (Y j + dY j) := by
      rintro ((j | k) | t)
      · refine Or.inr ⟨j, rfl, ?_⟩
        show φ (MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j) = _
        rw [map_add, map_add, hφY j, hdYmk j]
      · exact Or.inl rfl
      · exact Or.inl rfl
    have h1 := logSpecialProjSp6_level_of_rootIdeal hφ htf C''
      (fun j => Ideal.Quotient.mk (logSpecialIdeal e y) (Y j + dY j)) (fun j => (w j : ℝ)) hz
      (hroot i)
    rw [map_sub, hdmk i]
    exact h1

private theorem logSpecialProj_nc_rootIdeal_of_eq {σ : Type*} [Fintype σ] {D' : Type*}
    [CommRing D'] [IsLocalRing D'] {φ : MvPowerSeries σ (ResidueField D') →+* D'}
    (hφ : IsProjection D' φ) (C : Centre σ (ResidueField D')) {g : D'} {M : ℕ} {c : ℕ → D'}
    (hc : ∀ l, 1 ≤ l → l ≤ M → c l ∈ LocalInvariant.rootIdeal hφ C l)
    (heq : g ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) = 0) :
    g ∈ LocalInvariant.rootIdeal hφ C 1 := by
  intro G hG
  set v := LocalInvariant.rootIdealValuation C with hv
  have h0 : ∀ d, 0 ≤ v (G d) := LocalInvariant.rootIdeal_nonneg hφ C G hG
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have hlt' : t < 1 := by exact_mod_cast hlt
  have ht0 : 0 ≤ t := by
    have := h0 g
    rw [← ht] at this
    exact_mod_cast this
  have hsum : (((M : ℝ) * t : ℝ) : WithTop ℝ) <
      v (G (∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l))) := by
    rw [map_sum]
    refine v.map_lt_sum WithTop.coe_ne_top fun l hl => ?_
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
    rw [map_mul, map_pow, v.map_mul, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    have hcl : (((l : ℝ) : ℝ) : WithTop ℝ) ≤ v (G (c l)) := hc l hl1 hlM G hG
    refine lt_of_lt_of_le ?_ (add_le_add hcl le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have h2 : (l : ℝ) ≤ M := by exact_mod_cast hlM
    push_cast [Nat.cast_sub hlM]
    nlinarith
  have hgM : G g ^ M = -G (∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l)) := by
    rw [← map_pow, ← map_neg, eq_neg_of_add_eq_zero_left heq]
  have h3 : v (G g ^ M) = v (G (∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l))) := by
    rw [hgM, v.map_neg]
  rw [v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul] at h3
  rw [← h3] at hsum
  exact lt_irrefl _ hsum

private theorem logSpecialProj_nc_rootIdeal_pow {σ : Type*} [Fintype σ] {D' : Type*}
    [CommRing D'] [IsLocalRing D'] {φ : MvPowerSeries σ (ResidueField D') →+* D'}
    (hφ : IsProjection D' φ) (C : Centre σ (ResidueField D')) {d : D'} {r : ℝ}
    (hd : d ∈ LocalInvariant.rootIdeal hφ C r) (k : ℕ) :
    d ^ k ∈ LocalInvariant.rootIdeal hφ C (k * r) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      LocalInvariant.rootIdeal_of_nonpos hφ C le_rfl]
    exact Submodule.mem_top
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact LocalInvariant.rootIdeal_mul_le hφ C _ _ (Ideal.mul_mem_mul ih hd)

theorem logSpecialProj_mem_pStar [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1)
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e)
    (heq : ClassDD.inv (logSpecialQuot e y) g = logInv1 D e g)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w)
    (hlev : ∀ i, Ideal.Quotient.mk (logSpecialIdeal e y) (x i) ∈
      valuativeLevel (fun j => Ideal.Quotient.mk (logSpecialIdeal e y) (Y j))
        (fun j => (w j : ℝ)) 1) :
    ∀ j, Ideal.Quotient.mk (logSpecialIdeal e y) (Y j) ∈
      ClassDD.pStar (logSpecialQuot e y) g := by
  classical
  set π : D →+* logSpecialQuot e y := Ideal.Quotient.mk (logSpecialIdeal e y) with hπ
  obtain ⟨hDD, hdimlt, hchar⟩ := logSpecialProj_isClassDD hD y hJ
  set p := ringChar (ResidueField D) with hp
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have : CharP (ResidueField (logSpecialQuot e y)) p := by
    have h := ringChar.charP (ResidueField (logSpecialQuot e y))
    rwa [hchar] at h
  have : IsReduced (logSpecialQuot e y) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  obtain ⟨φ, hφ, -, hφY, hφu, hφe, hsurj⟩ := logSpecialProj_exists hD y hJ g hL
  obtain ⟨hred, -⟩ := logSpecialProj_reduction hD y hJ hμ g hL hφ hφY hφu hφe
  obtain ⟨F, hF⟩ := LocalInvariant.exists_isCharacteristicSystem hφ (fun i => π (x i))
  have hw := hL.2.2.1
  let W : (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y} → ℝ :=
    Sum.elim (Sum.elim (fun j => (w j : ℝ)) 0) 0
  have hW : ∀ z, 0 ≤ W z := by
    rintro ((j | k) | j)
    · show (0 : ℝ) ≤ (w j : ℝ)
      exact_mod_cast (hw j).1.le
    · exact le_rfl
    · exact le_rfl
  have hW1 : ∀ z, W z ≤ 1 := by
    rintro ((j | k) | j)
    · show (w j : ℝ) ≤ 1
      exact_mod_cast (hw j).2
    · exact zero_le_one
    · exact zero_le_one
  let C : Centre ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y)) :=
    Centre.standard W hW
  have hYroot : ∀ j, π (Y j) ∈ LocalInvariant.rootIdeal hφ C (w j) := by
    intro j
    rw [← hφY j]
    exact LocalInvariant.rootIdeal_map_le hφ C _
      (Ideal.mem_map_of_mem φ (C.Y_mem_ideal (Sum.inl (Sum.inl j))))
  have hmono : ∀ (β : Fin a → ℕ) (S : Finset (Fin a)),
      ∏ j ∈ S, π (Y j) ^ β j ∈ LocalInvariant.rootIdeal hφ C (∑ j ∈ S, (β j : ℝ) * w j) := by
    intro β S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, LocalInvariant.rootIdeal_of_nonpos hφ C le_rfl]
      exact Submodule.mem_top
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact LocalInvariant.rootIdeal_mul_le hφ C _ _ (Ideal.mul_mem_mul
        (logSpecialProj_nc_rootIdeal_pow hφ C (hYroot j) (β j)) ih)

  set N : ℕ := ∏ j, (w j).den with hNdef
  have hN : 0 < N := Finset.prod_pos fun j _ => (w j).den_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : ∀ j, ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (w j : ℝ) := fun j => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j)
    refine ⟨c * (w j).num.toNat, ?_⟩
    have h1 : (((w j).num.toNat : ℤ) : ℚ) = ((w j).num : ℚ) := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 (hw j).1.le)]
    have h2 : ((c * (w j).num.toNat : ℕ) : ℚ) = ((N : ℕ) : ℚ) * w j := by
      rw [show N = (w j).den * c from hc]
      push_cast
      rw [show (((w j).num.toNat : ℕ) : ℚ) = (((w j).num.toNat : ℤ) : ℚ) by norm_cast, h1,
        ← Rat.mul_den_eq_num (w j)]
      ring
    exact_mod_cast h2
  choose nn hnn using hnn
  have hII : ∀ l : ℕ, valuativeMonomialIdeal (fun j => π (Y j)) nn (l * N) ≤
      LocalInvariant.rootIdeal hφ C l := by
    intro l
    rw [valuativeMonomialIdeal, Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    refine LocalInvariant.rootIdeal_antitone hφ C ?_ (hmono β Finset.univ)
    have hβ' : ((l * N : ℕ) : ℝ) ≤ ∑ j, ((nn j * β j : ℕ) : ℝ) := by exact_mod_cast hβ
    have e1 : ∑ j, ((nn j * β j : ℕ) : ℝ) = N * ∑ j, (β j : ℝ) * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [hnn j]
      ring
    rw [e1] at hβ'
    push_cast at hβ'
    show (l : ℝ) ≤ ∑ j, (β j : ℝ) * w j
    nlinarith
  have hxroot : ∀ i, π (x i) ∈ LocalInvariant.rootIdeal hφ C 1 := by
    intro i
    have h2 : π (x i) ∈ valuativeLevel (fun j => π (Y j)) (fun j => (nn j : ℝ)) N := by
      have e1 : (fun j => (nn j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
        funext j
        rw [hnn j, Pi.smul_apply, smul_eq_mul]
      rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
      exact hlev i
    obtain ⟨M, c, -, hc, heqn⟩ := (valuativeLevel_iff_equation _ nn N _).1 h2
    exact logSpecialProj_nc_rootIdeal_of_eq hφ C (fun l _ _ => hII l (hc l)) heqn
  have hadm : F.Admissible 0 C := by
    refine (LocalInvariant.rootIdeal_admissible_iff hφ hF 0 C).2 ⟨hW1, fun i => ?_⟩
    simp only [Pi.zero_apply, map_zero, sub_zero]
    exact hxroot i

  have hcard : a + f + Fintype.card {j // e j ∉ y} ≤ N₀ := by
    obtain ⟨n₀, hn₀, hdn, -⟩ := hD.equidimensional
    rw [hL.2.1] at hdn
    have h1 : a + f + s = n₀ := by exact_mod_cast hdn
    have h2 : Fintype.card {j // e j ∉ y} ≤ s := by
      have := Fintype.card_subtype_le (fun j : Fin s => e j ∉ y)
      rwa [Fintype.card_fin] at this
    omega
  have hpsi : g.psi W = g.psi (fun j => (w j : ℝ)) := by
    have h1 : g.psi W = g.psi (Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ)) := by
      refine g.psi_sum_elim_zero (fun z => ?_) ?_
      · rcases z with j | k
        · show (0 : ℝ) ≤ (w j : ℝ)
          exact_mod_cast (hw j).1.le
        · exact le_rfl
      · simp only [Fintype.card_sum, Fintype.card_fin]
        omega
    rw [h1]
    refine g.psi_sum_elim_zero (fun j => by exact_mod_cast (hw j).1.le) ?_
    simp only [Fintype.card_fin]
    omega
  have hle : ENNReal.ofReal (g.psi C.w) ≤ ClassDD.inv (logSpecialQuot e y) g := by
    rw [heq, ← hL.2.2.2.1]
    exact le_of_eq (congrArg ENNReal.ofReal hpsi)
  have hd1 := ClassDD.dIdeal_eq_of_admissible hDD g (hg p hD.le_residueChar) hdimlt hred hsurj
    hF hadm hle (a := 1) one_pos le_rfl
  intro j
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 ≤ (k : ℝ) * w j := by
    have hwj : (0 : ℝ) < w j := by exact_mod_cast (hw j).1
    refine ⟨⌈1 / (w j : ℝ)⌉₊, ?_⟩
    have := Nat.le_ceil (1 / (w j : ℝ))
    rw [div_le_iff₀ hwj] at this
    linarith
  refine ⟨k, ?_⟩
  rw [hd1]
  refine Ideal.mem_sup_right ?_
  rw [← hφY j, ← map_pow]
  refine Ideal.mem_map_of_mem φ ?_
  have hmem := C.familyMonomial_mem_ideal (a := 1) (b := Finsupp.single (Sum.inl (Sum.inl j)) k)
    (by
      simp only [exponentWeight, Finsupp.single_apply]
      rw [Finset.sum_eq_single (Sum.inl (Sum.inl j))]
      · simp only [C, Centre.standard, W, Sum.elim_inl]
        exact hk
      · intro b _ hb
        rw [if_neg (Ne.symm hb), Nat.cast_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h)
  have hfm : familyMonomial C.Y (Finsupp.single (Sum.inl (Sum.inl j)) k) =
      MvPowerSeries.X (Sum.inl (Sum.inl j)) ^ k := by
    simp only [familyMonomial, Finsupp.single_apply]
    rw [Finset.prod_eq_single (Sum.inl (Sum.inl j))]
    · simp [C, Centre.standard]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), pow_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rwa [hfm] at hmem

private theorem logSpecialProjSp5_inv_congr {I J : Ideal D} (h : I = J) [IsLocalRing (D ⧸ I)]
    [IsLocalRing (D ⧸ J)] {N : ℕ} (g : Gauge N) :
    ClassDD.inv (D ⧸ I) g = ClassDD.inv (D ⧸ J) g := by
  subst h
  rfl

private theorem logSpecialProjSp5_inv1J {N : ℕ} (g : Gauge N) (y : Ideal D) [y.IsPrime] :
    logInv1 D (fun j => if e j ∈ y then e j else 0) g = ClassDD.inv (logSpecialQuot e y) g := by
  have hspan : Ideal.span (Set.range fun j => if e j ∈ y then e j else 0) =
      Ideal.span (e '' {j | e j ∈ y}) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      split_ifs with h
      · exact Ideal.subset_span ⟨j, h, rfl⟩
      · exact zero_mem _
    · rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      refine Ideal.subset_span ⟨j, ?_⟩
      dsimp only
      rw [if_pos (show e j ∈ y from hj)]
  have hrad : (Ideal.span (Set.range fun j => if e j ∈ y then e j else 0)).radical =
      logSpecialIdeal e y := by
    rw [hspan]
    rfl
  have hnt : Nontrivial (logStratum D (fun j => if e j ∈ y then e j else 0)) := by
    unfold logStratum
    rw [hrad]
    infer_instance
  rw [logInv1, dif_pos hnt]
  exact logSpecialProjSp5_inv_congr hrad g

private theorem logSpecialProjSp5_le_of_dim_one [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y) (hy : ringKrullDim (D ⧸ y) = 1)
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e)
    (hc : logInv1 (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) g = logInv1 D e g) :
    ClassDD.inv (logSpecialQuot e y) g ≤ logInv1 D e g := by
  classical
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hgp : g.Good p := hg p hD.le_residueChar
  obtain ⟨hDD, hdimJ, hcharJ⟩ := logSpecialProj_isClassDD hD y hJ
  have : CharP (ResidueField (logSpecialQuot e y)) p := by
    rw [hpdef, ← hcharJ]
    exact ringChar.charP _
  have := hDD.isNoetherianRing
  obtain ⟨-, m, a, f, x, Y, u, w, hL⟩ := logGerm_exists_lift g hgp hD
  obtain ⟨φ, hφ, -, hφY, hφu, hφe, -⟩ := logSpecialProj_exists hD y hJ g hL
  have hmu := (logSpecialProj_reduction hD y hJ hμ g hL hφ hφY hφu hφe).2
  have hy' : ringKrullDim (logSpecialQuot e y ⧸ logSpecialPrime e y) = 1 := by
    rw [← hy]
    exact ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotOfLE (logSpecialIdeal_le e y))
  have hinf : Infinite (ResidueField (Localization.AtPrime (logSpecialPrime e y))) := by
    have := hDD.infinite_residueField
    exact Infinite.of_injective _ ((residue _).comp ((algebraMap (logSpecialQuot e y)
      (Localization.AtPrime (logSpecialPrime e y))).comp (φ.comp MvPowerSeries.C))).injective
  obtain ⟨-, hio, -, -⟩ := ClassDD.sc1 hDD g hgp hdimJ (logSpecialPrime e y) hy' hinf
    (LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime (logSpecialPrime e y)))
  have hle : ClassDD.inv (logSpecialQuot e y) g ≤ ClassDD.inv (logSpecialCompletion e y) g := by
    unfold ClassDD.io at hio
    rw [Prod.Lex.toLex_le_toLex] at hio
    rcases hio with h | ⟨-, h⟩
    · rw [hmu] at h
      exact absurd h (lt_irrefl _)
    · exact h
  exact hle.trans (le_of_eq ((logSpecialProj_inv1_eq hD y hJ g).symm.trans hc))

private theorem logSpecialProjSp5_common_denom {k : ℕ} (q : Fin k → ℚ) (hq : ∀ j, 0 ≤ q j)
    {N : ℕ} (hN : 0 < N) (hd : ∀ j, (q j).den ∣ N) : ∃ n : Fin k → ℕ, ∀ j, q j = (n j : ℚ) / N := by
  refine ⟨fun j => (q j).num.toNat * (N / (q j).den), fun j => ?_⟩
  have hden : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).den_pos.ne'
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnum : (((q j).num.toNat : ℕ) : ℚ) = (q j).num := by
    have h0 : 0 ≤ (q j).num := Rat.num_nonneg.2 (hq j)
    exact_mod_cast Int.toNat_of_nonneg h0
  have hdiv : ((N / (q j).den : ℕ) : ℚ) = (N : ℚ) / (q j).den := Nat.cast_div (hd j) hden
  rw [Nat.cast_mul, hnum, hdiv, eq_div_iff hN']
  have h1 : (q j).num = q j * (q j).den := (Rat.mul_den_eq_num (q j)).symm
  rw [h1]
  field_simp

private theorem logSpecialProjSp5_one_le_of_equation {K : Type*} [Field K] (ν : RealValuation K)
    {z : K} {M : ℕ} {c : ℕ → K}
    (hc : ∀ l, 1 ≤ l → l ≤ M → ((l : ℝ) : WithTop ℝ) ≤ ν (c l))
    (heq : z ^ M + ∑ l ∈ Finset.Icc 1 M, c l * z ^ (M - l) = 0) : (1 : WithTop ℝ) ≤ ν z := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  have hγ1 : γ < 1 := by
    rw [← hγ] at hlt
    exact_mod_cast hlt
  set B : ℝ := M * γ + (1 - γ) with hB
  have hterm : ∀ l ∈ Finset.Icc 1 M, ((B : ℝ) : WithTop ℝ) ≤ ν (c l * z ^ (M - l)) := by
    intro l hl
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
    rw [ν.map_mul, ν.map_pow, ← hγ]
    have hcl := hc l hl1 hlM
    rcases eq_or_ne (ν (c l)) ⊤ with h | h
    · rw [h, top_add]
      exact le_top
    · obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.1 h
      rw [← hβ] at hcl ⊢
      have hβ' : (l : ℝ) ≤ β := WithTop.coe_le_coe.1 hcl
      rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul,
        Nat.cast_sub hlM]
      have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      nlinarith
  have hsum : ((B : ℝ) : WithTop ℝ) ≤ ν (∑ l ∈ Finset.Icc 1 M, c l * z ^ (M - l)) :=
    Finset.sum_induction _ (fun t => ((B : ℝ) : WithTop ℝ) ≤ ν t)
      (fun a b ha hb => ν.map_le_add ha hb) (by rw [ν.map_zero]; exact le_top) hterm
  have hzM : z ^ M = -∑ l ∈ Finset.Icc 1 M, c l * z ^ (M - l) := by
    linear_combination heq
  have hval := congrArg ν hzM
  rw [ν.map_neg, ν.map_pow, ← hγ, ← WithTop.coe_nsmul] at hval
  rw [← hval, WithTop.coe_le_coe, nsmul_eq_mul, hB] at hsum
  linarith

private theorem logSpecialProjSp5_admissible_of_equation {E : Type*} [CommRing E] [IsLocalRing E]
    {σ ι : Type*} [Fintype σ] {Φ : MvPowerSeries σ (ResidueField E) →+* E} (hΦ : IsProjection E Φ)
    {x : ι → E} {F : MonicSystem (MvPowerSeries σ (ResidueField E)) ι}
    (hF : IsCharacteristicSystem E Φ x F) (C : Centre σ (ResidueField E)) (hC1 : ∀ s, C.w s ≤ 1)
    (hx : ∀ i, ∃ (M : ℕ) (c : ℕ → E), 1 ≤ M ∧
      (∀ l, 1 ≤ l → l ≤ M → c l ∈ LocalInvariant.rootIdeal hΦ C l) ∧
      x i ^ M + ∑ l ∈ Finset.Icc 1 M, c l * x i ^ (M - l) = 0) :
    F.Admissible 0 C := by
  rw [LocalInvariant.rootIdeal_admissible_iff hΦ hF]
  refine ⟨hC1, fun i => ?_⟩
  obtain ⟨M, c, -, hc, heq⟩ := hx i
  rw [Pi.zero_apply, map_zero, sub_zero]
  intro gp hgp
  refine logSpecialProjSp5_one_le_of_equation _ (c := fun l => gp (c l))
    (fun l hl1 hlM => hc l hl1 hlM gp hgp) ?_
  have h2 := congrArg gp heq
  simpa [map_add, map_sum, map_mul, map_pow] using h2

private theorem logSpecialProjSp5_prod_mem_rootIdeal {E : Type*} [CommRing E] [IsLocalRing E]
    {σ : Type*} [Fintype σ] {Φ : MvPowerSeries σ (ResidueField E) →+* E} (hΦ : IsProjection E Φ)
    (C : Centre σ (ResidueField E)) {a : ℕ} (z : Fin a → E) (r : Fin a → ℝ)
    (hz : ∀ j, z j ∈ LocalInvariant.rootIdeal hΦ C (r j)) (β : Fin a → ℕ) :
    ∏ j, z j ^ β j ∈ LocalInvariant.rootIdeal hΦ C (∑ j, (β j : ℝ) * r j) := by
  classical
  have hpow : ∀ j (k : ℕ), z j ^ k ∈ LocalInvariant.rootIdeal hΦ C ((k : ℝ) * r j) := by
    intro j k
    induction k with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, LocalInvariant.rootIdeal_of_nonpos hΦ C le_rfl]
      exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact LocalInvariant.rootIdeal_mul_le hΦ C _ _ (Ideal.mul_mem_mul ih (hz j))
  have key : ∀ S : Finset (Fin a), ∏ j ∈ S, z j ^ β j ∈
      LocalInvariant.rootIdeal hΦ C (∑ j ∈ S, (β j : ℝ) * r j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, LocalInvariant.rootIdeal_of_nonpos hΦ C le_rfl]
      exact Submodule.mem_top
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact LocalInvariant.rootIdeal_mul_le hΦ C _ _ (Ideal.mul_mem_mul (hpow j (β j)) ih)
  exact key Finset.univ

private theorem logSpecialProjSp5_map_monomial {a : ℕ} (y : Ideal D) (Y : Fin a → D)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (hnE : ∀ j, 0 < nE j → e j ∈ y) (k : ℕ) :
    (valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) k).map
        (Ideal.Quotient.mk (logSpecialIdeal e y)) ≤
      valuativeMonomialIdeal (fun j => Ideal.Quotient.mk (logSpecialIdeal e y) (Y j)) nY k := by
  classical
  rw [valuativeMonomialIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, ⟨β, hβ, rfl⟩, rfl⟩
  rw [map_prod, Fin.prod_univ_add]
  simp only [map_pow, Fin.append_left, Fin.append_right]
  by_cases h : ∃ j, 0 < β (Fin.natAdd a j) ∧ 0 < nE j
  · obtain ⟨j, hβj, hnj⟩ := h
    have h0 : Ideal.Quotient.mk (logSpecialIdeal e y) (e j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.subset_span ⟨j, hnE j hnj, rfl⟩))
    have hz : ∏ j, (Ideal.Quotient.mk (logSpecialIdeal e y) (e j)) ^ β (Fin.natAdd a j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, zero_pow hβj.ne'])
    rw [hz, mul_zero]
    exact zero_mem _
  · push Not at h
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨fun j => β (Fin.castAdd s j), ?_, rfl⟩)
    rw [Fin.sum_univ_add] at hβ
    simp only [Fin.append_left, Fin.append_right] at hβ
    have h2 : ∑ j, nE j * β (Fin.natAdd a j) = 0 := Finset.sum_eq_zero fun j _ => by
      rcases Nat.eq_zero_or_pos (β (Fin.natAdd a j)) with h3 | h3
      · rw [h3, mul_zero]
      · rw [Nat.le_zero.1 (h j h3), zero_mul]
    show k ≤ ∑ i, nY i * β (Fin.castAdd s i)
    omega

private theorem logSpecialProjSp5_eq_of_pStar [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y) (hyP : y = logPStar D e g g) (hε : logEpStar D e g g ≠ 0) :
    ClassDD.inv (logSpecialQuot e y) g = logInv1 D e g := by
  classical
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hgp : g.Good p := hg p hD.le_residueChar
  obtain ⟨hDD, hdimJ, hcharJ⟩ := logSpecialProj_isClassDD hD y hJ
  have : CharP (ResidueField (logSpecialQuot e y)) p := by
    rw [hpdef, ← hcharJ]
    exact ringChar.charP _

  set ε := logEpStar D e g g with hεdef
  have hex : ∃ ε' : Fin s → ℚ, (fun j => (ε' j : ℝ)) ∈ logOmegaStar D e g ∧
      ENNReal.ofReal (g.psi fun j => (ε' j : ℝ)) = logInv2 D e g g := by
    by_contra h
    apply hε
    show logEpStar D e g g = 0
    unfold logEpStar
    rw [dif_neg h]
  have hεmem : (fun j => (ε j : ℝ)) ∈ logOmegaStar D e g := by
    have hεeq : ε = hex.choose := by
      show logEpStar D e g g = _
      unfold logEpStar
      rw [dif_pos hex]
    rw [hεeq]
    exact hex.choose_spec.1
  obtain ⟨m, a, f, x, Y, u, w, hL, hΩ⟩ := hεmem

  have hsupp : ∀ j, 0 < ε j → e j ∈ y := by
    intro j hj
    rw [hyP, logPStar]
    exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, rfl⟩))

  have hε0 : ∀ j, 0 ≤ ε j := fun j => by
    have h := hΩ.1 j
    simp only at h
    exact_mod_cast h
  have hw := hL.2.2.1
  set N := (∏ j, (w j).den) * ∏ j, (ε j).den with hNdef
  have hN : 0 < N := Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
    (Finset.prod_pos fun j _ => (ε j).den_pos)
  obtain ⟨nY, hnY⟩ := logSpecialProjSp5_common_denom w (fun j => (hw j).1.le) hN
    (fun j => Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  obtain ⟨nE, hnE⟩ := logSpecialProjSp5_common_denom ε hε0 hN
    (fun j => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hnEpos : ∀ j, 0 < nE j → e j ∈ y := fun j hj => hsupp j (by
    rw [hnE j]
    have : (0 : ℚ) < nE j := by exact_mod_cast hj
    positivity)
  have hweights : (fun k => ((Fin.append nY nE k : ℕ) : ℝ)) =
      (N : ℝ) • Fin.append (fun j => (w j : ℝ)) (fun j => (ε j : ℝ)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hnY j]
      push_cast
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hnE j]
      push_cast
      field_simp
  have := hD.isReduced
  have hxeq : ∀ i, ∃ (M : ℕ) (c : ℕ → D), 1 ≤ M ∧
      (∀ l, c l ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * N)) ∧
      x i ^ M + ∑ l ∈ Finset.Icc 1 M, c l * x i ^ (M - l) = 0 := by
    intro i
    rw [← valuativeLevel_iff_equation, hweights, valuativeLevel_smul_weights _ _ _ hNr,
      div_self hNr.ne']
    exact hΩ.2 i

  obtain ⟨φ, hφ, htf, hφY, hφu, hφe, hsurj⟩ := logSpecialProj_exists hD y hJ g hL
  obtain ⟨fJ, hfJ⟩ := LocalInvariant.exists_isCharacteristicSystem hφ
    (fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i))
  set W : (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y} → ℝ :=
    Sum.elim (Sum.elim (fun j => (w j : ℝ)) 0) 0 with hW
  have hW0 : ∀ t, 0 ≤ W t := by
    rintro ((j | k) | j)
    · show (0 : ℝ) ≤ ((w j : ℚ) : ℝ)
      exact_mod_cast (hw j).1.le
    · exact le_rfl
    · exact le_rfl
  set C : Centre ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y)) :=
    Centre.standard W hW0 with hC
  have hC1 : ∀ t, C.w t ≤ 1 := by
    rintro ((j | k) | j)
    · show ((w j : ℚ) : ℝ) ≤ 1
      exact_mod_cast (hw j).2
    · exact zero_le_one
    · exact zero_le_one
  have hYroot : ∀ j, Ideal.Quotient.mk (logSpecialIdeal e y) (Y j) ∈
      LocalInvariant.rootIdeal hφ C (w j) := fun j => by
    rw [← hφY j]
    exact LocalInvariant.rootIdeal_map_le hφ C _
      (Ideal.mem_map_of_mem φ (Centre.standard_X_mem_ideal W hW0 (Sum.inl (Sum.inl j))))
  have hadm : fJ.Admissible 0 C := by
    refine logSpecialProjSp5_admissible_of_equation hφ hfJ C hC1 fun i => ?_
    obtain ⟨M, c, hM, hc, heq⟩ := hxeq i
    refine ⟨M, fun l => Ideal.Quotient.mk (logSpecialIdeal e y) (c l), hM,
      fun l _ _ => ?_, ?_⟩
    · have h1 := logSpecialProjSp5_map_monomial y Y nY nE hnEpos (l * N)
        (Ideal.mem_map_of_mem (Ideal.Quotient.mk (logSpecialIdeal e y)) (hc l))
      refine (Ideal.span_le.2 ?_ : valuativeMonomialIdeal _ nY (l * N) ≤ _) h1
      rintro _ ⟨β, hβ, rfl⟩
      have hm := logSpecialProjSp5_prod_mem_rootIdeal hφ C _ (fun j => (w j : ℝ)) hYroot β
      refine LocalInvariant.rootIdeal_antitone hφ C ?_ hm
      have hwj : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by
        rw [hnY j]
        push_cast
        ring
      simp only [hwj]
      rw [show ∑ j, (β j : ℝ) * ((nY j : ℝ) / N) = (∑ j, ((nY j * β j : ℕ) : ℝ)) / N by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring]
      rw [le_div_iff₀ hNr]
      have hβ' : ((l * N : ℕ) : ℝ) ≤ ∑ j, ((nY j * β j : ℕ) : ℝ) := by exact_mod_cast hβ
      push_cast at hβ' ⊢
      linarith
    · have h2 := congrArg (Ideal.Quotient.mk (logSpecialIdeal e y)) heq
      simpa [map_add, map_sum, map_mul, map_pow] using h2
  have hred := LocalInvariant.isReductionProjection_of_admissible hDD hφ hsurj hfJ hadm
  have hcard : Fintype.card (Fin a ⊕ Fin f) + Fintype.card {j // e j ∉ y} ≤ N₀ := by
    obtain ⟨n, hn1, hn, -⟩ := hD.equidimensional
    rw [hL.2.1] at hn
    have hnaf : a + f + s = n := by exact_mod_cast hn
    have hT := Fintype.card_subtype_le (fun j : Fin s => e j ∉ y)
    simp only [Fintype.card_sum, Fintype.card_fin] at hT ⊢
    omega
  have hpsi : g.psi C.w = g.psi (fun j => (w j : ℝ)) := by
    show g.psi (Sum.elim (Sum.elim (fun j => (w j : ℝ)) 0) 0) = _
    rw [g.psi_sum_elim_zero (fun t => by
        rcases t with j | k
        · show (0 : ℝ) ≤ ((w j : ℚ) : ℝ)
          exact_mod_cast (hw j).1.le
        · exact le_rfl) hcard,
      g.psi_sum_elim_zero (fun j => by exact_mod_cast (hw j).1.le)
        (by simp only [Fintype.card_fin]; simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)]
  apply le_antisymm
  · calc ClassDD.inv (logSpecialQuot e y) g = fJ.inv g :=
          ClassDD.inv_eq_inv hDD g hgp hdimJ hred hsurj hfJ
      _ ≤ ENNReal.ofReal (g.psi C.w) := fJ.inv_le g hadm
      _ = logInv1 D e g := by rw [hpsi, hL.2.2.2.1]
  · exact logSpecialProjSp5_le_of_reduction g hg hD y hJ hL hred htf hφY hφu hφe hsurj

private theorem logSpecialProjIps_admissible [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime] (hJ : ∃ j, e j ∈ y)
    (hyP : y = logPStar D e g g) (hε : logEpStar D e g g ≠ 0) :
    ∃ (m a f : ℕ) (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D) (w : Fin a → ℚ)
      (φ : MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y))
        →+* logSpecialQuot e y)
      (fJ : MonicSystem (MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
        (ResidueField (logSpecialQuot e y))) (Fin m))
      (hW : ∀ t, 0 ≤ (Sum.elim (Sum.elim (fun j => (w j : ℝ)) 0) 0 :
        (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y} → ℝ) t),
      IsLogGermLift (e := e) g x Y u w ∧
      (fun j => (logEpStar D e g g j : ℝ)) ∈ logOmega (e := e) x Y w ∧
      IsProjection (logSpecialQuot e y) φ ∧
      (∀ j, φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) = Ideal.Quotient.mk _ (Y j)) ∧
      Function.Surjective
        (MvPolynomial.eval₂Hom φ fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i)) ∧
      IsCharacteristicSystem (logSpecialQuot e y) φ
        (fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i)) fJ ∧
      fJ.Admissible 0 (Centre.standard _ hW) := by
  classical
  set ε := logEpStar D e g g with hεdef
  have hex : ∃ ε' : Fin s → ℚ, (fun j => (ε' j : ℝ)) ∈ logOmegaStar D e g ∧
      ENNReal.ofReal (g.psi fun j => (ε' j : ℝ)) = logInv2 D e g g := by
    by_contra h
    apply hε
    show logEpStar D e g g = 0
    unfold logEpStar
    rw [dif_neg h]
  have hεmem : (fun j => (ε j : ℝ)) ∈ logOmegaStar D e g := by
    have hεeq : ε = hex.choose := by
      show logEpStar D e g g = _
      unfold logEpStar
      rw [dif_pos hex]
    rw [hεeq]
    exact hex.choose_spec.1
  obtain ⟨m, a, f, x, Y, u, w, hL, hΩ⟩ := hεmem
  have hsupp : ∀ j, 0 < ε j → e j ∈ y := by
    intro j hj
    rw [hyP, logPStar]
    exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, rfl⟩))
  have hε0 : ∀ j, 0 ≤ ε j := fun j => by
    have h := hΩ.1 j
    simp only at h
    exact_mod_cast h
  have hw := hL.2.2.1
  set M := (∏ j, (w j).den) * ∏ j, (ε j).den with hMdef
  have hM : 0 < M := Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
    (Finset.prod_pos fun j _ => (ε j).den_pos)
  obtain ⟨nY, hnY⟩ := logSpecialProjSp5_common_denom w (fun j => (hw j).1.le) hM
    (fun j => Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  obtain ⟨nE, hnE⟩ := logSpecialProjSp5_common_denom ε hε0 hM
    (fun j => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hnEy : ∀ j, 0 < nE j → e j ∈ y := fun j hj => hsupp j (by
    rw [hnE j]
    have : (0 : ℚ) < nE j := by exact_mod_cast hj
    positivity)
  have hscale : (fun k => ((Fin.append nY nE k : ℕ) : ℝ)) =
      (M : ℝ) • Fin.append (fun j => (w j : ℝ)) (fun j => (ε j : ℝ)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hnY j]
      push_cast
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hnE j]
      push_cast
      field_simp
  have := hD.isReduced
  have hxeq : ∀ i, ∃ (K : ℕ) (c : ℕ → D), 1 ≤ K ∧
      (∀ l, c l ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * M)) ∧
      x i ^ K + ∑ l ∈ Finset.Icc 1 K, c l * x i ^ (K - l) = 0 := by
    intro i
    rw [← valuativeLevel_iff_equation, hscale, valuativeLevel_smul_weights _ _ _ hMr,
      div_self hMr.ne']
    exact hΩ.2 i
  obtain ⟨φ, hφ, -, hφY, -, -, hsurj⟩ := logSpecialProj_exists hD y hJ g hL
  obtain ⟨fJ, hfJ⟩ := LocalInvariant.exists_isCharacteristicSystem hφ
    (fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i))
  have hW0 : ∀ t, 0 ≤ (Sum.elim (Sum.elim (fun j => (w j : ℝ)) 0) 0 :
      (Fin a ⊕ Fin f) ⊕ {j // e j ∉ y} → ℝ) t := by
    rintro ((j | k) | j)
    · show (0 : ℝ) ≤ ((w j : ℚ) : ℝ)
      exact_mod_cast (hw j).1.le
    · exact le_rfl
    · exact le_rfl
  set C : Centre ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y)) :=
    Centre.standard _ hW0 with hC
  have hC1 : ∀ t, C.w t ≤ 1 := by
    rintro ((j | k) | j)
    · show ((w j : ℚ) : ℝ) ≤ 1
      exact_mod_cast (hw j).2
    · exact zero_le_one
    · exact zero_le_one
  have hYroot : ∀ j, Ideal.Quotient.mk (logSpecialIdeal e y) (Y j) ∈
      LocalInvariant.rootIdeal hφ C (w j) := fun j => by
    rw [← hφY j]
    exact LocalInvariant.rootIdeal_map_le hφ C _
      (Ideal.mem_map_of_mem φ (Centre.standard_X_mem_ideal _ hW0 (Sum.inl (Sum.inl j))))
  have hwn : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / M := fun j => by
    rw [hnY j]
    push_cast
    ring
  have hadm : fJ.Admissible 0 C := by
    refine logSpecialProjSp5_admissible_of_equation hφ hfJ C hC1 fun i => ?_
    obtain ⟨K, c, hK, hc, heq⟩ := hxeq i
    refine ⟨K, fun l => Ideal.Quotient.mk (logSpecialIdeal e y) (c l), hK, fun l _ _ => ?_, ?_⟩
    · have h1 := logSpecialProjSp5_map_monomial y Y nY nE hnEy (l * M)
        (Ideal.mem_map_of_mem (Ideal.Quotient.mk (logSpecialIdeal e y)) (hc l))
      refine (Ideal.span_le.2 ?_ : valuativeMonomialIdeal _ nY (l * M) ≤ _) h1
      rintro _ ⟨β, hβ, rfl⟩
      have hprod := logSpecialProjSp5_prod_mem_rootIdeal hφ C _ (fun j => (w j : ℝ)) hYroot β
      refine LocalInvariant.rootIdeal_antitone hφ C ?_ hprod
      simp only [hwn]
      rw [show ∑ j, (β j : ℝ) * ((nY j : ℝ) / M) = (∑ j, ((nY j * β j : ℕ) : ℝ)) / M by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring]
      rw [le_div_iff₀ hMr]
      have hβ' : ((l * M : ℕ) : ℝ) ≤ ∑ j, ((nY j * β j : ℕ) : ℝ) := by exact_mod_cast hβ
      push_cast at hβ' ⊢
      linarith
    · have h2 := congrArg (Ideal.Quotient.mk (logSpecialIdeal e y)) heq
      simpa [map_add, map_sum, map_mul, map_pow] using h2
  exact ⟨m, a, f, x, Y, u, w, φ, fJ, hW0, hL, hΩ, hφ, hφY, hsurj, hfJ, hadm⟩

theorem logSpecialProj_inv_le_pStar [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y) (hyP : y = logPStar D e g g) (hε : logEpStar D e g g ≠ 0)
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e) :
    ClassDD.inv (logSpecialQuot e y) g ≤ ClassDD.inv (logSpecialCompletion e y) g := by
  classical
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hgp : g.Good p := hg p hD.le_residueChar
  obtain ⟨hDD, hdimJ, hcharJ⟩ := logSpecialProj_isClassDD hD y hJ
  have : CharP (ResidueField (logSpecialQuot e y)) p := by
    rw [hpdef, ← hcharJ]
    exact ringChar.charP _
  obtain ⟨m, a, f, x, Y, u, w, φ, fJ, hW, hL, hΩ, hφ, hφY, hsurj, hfJ, hadm⟩ :=
    logSpecialProjIps_admissible g hD y hJ hyP hε
  set C : Centre ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y}) (ResidueField (logSpecialQuot e y)) :=
    Centre.standard _ hW with hC
  have hw := hL.2.2.1
  have hred := LocalInvariant.isReductionProjection_of_admissible hDD hφ hsurj hfJ hadm
  have hcard : Fintype.card (Fin a ⊕ Fin f) + Fintype.card {j // e j ∉ y} ≤ N₀ := by
    obtain ⟨n, hn1, hn, -⟩ := hD.equidimensional
    rw [hL.2.1] at hn
    have hnaf : a + f + s = n := by exact_mod_cast hn
    have hT := Fintype.card_subtype_le (fun j : Fin s => e j ∉ y)
    simp only [Fintype.card_sum, Fintype.card_fin] at hT ⊢
    omega
  have hpsi : g.psi C.w = g.psi (fun j => (w j : ℝ)) := by
    show g.psi (Sum.elim (Sum.elim (fun j => (w j : ℝ)) 0) 0) = _
    rw [g.psi_sum_elim_zero (fun t => by
        rcases t with j | k
        · show (0 : ℝ) ≤ ((w j : ℚ) : ℝ)
          exact_mod_cast (hw j).1.le
        · exact le_rfl) hcard,
      g.psi_sum_elim_zero (fun j => by exact_mod_cast (hw j).1.le)
        (by simp only [Fintype.card_fin]; simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)]
  have hopt : fJ.IsOptimal g 0 C := by
    refine ⟨hadm, ?_⟩
    rw [← ClassDD.inv_eq_inv hDD g hgp hdimJ hred hsurj hfJ,
      logSpecialProjSp5_eq_of_pStar g hg hD y hJ hyP hε, hpsi, hL.2.2.2.1]
  have hP := ClassDD.pStar_eq hDD g hgp hdimJ hred hsurj hfJ hopt
  have hPy := (logDIdeal_eq g hgp hD hL hΩ).2
  have hsupp : ∀ j, 0 < logEpStar D e g g j → e j ∈ y := by
    intro j hj
    rw [hyP, logPStar]
    exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, rfl⟩))
  have hmemy : ∀ z, z ∈ Set.range x ∪ Set.range Y → z ∈ y := by
    intro z hz
    rw [hyP, hPy]
    exact Ideal.subset_span (Set.mem_union_left _ hz)
  have hWpos : ∀ t, t ∈ C.plusIndices → ∃ j, t = Sum.inl (Sum.inl j) := by
    rintro ((j | k) | j) ht
    · exact ⟨j, rfl⟩
    · exact absurd ht (lt_irrefl (0 : ℝ))
    · exact absurd ht (lt_irrefl (0 : ℝ))
  have hplus : ∀ j, Sum.inl (Sum.inl j) ∈ C.plusIndices := fun j => by
    show (0 : ℝ) < ((w j : ℚ) : ℝ)
    exact_mod_cast (hw j).1
  have hyeq : logSpecialPrime e y = ClassDD.pStar (logSpecialQuot e y) g := by
    rw [hP]
    apply le_antisymm
    · have hle : Ideal.span (Set.range x ∪ Set.range Y ∪
          {z | ∃ j, 0 < logEpStar D e g g j ∧ z = e j}) ≤
          (Ideal.span (Set.range fun i => Ideal.Quotient.mk (logSpecialIdeal e y) (x i) -
            φ ((0 : Fin m → MvPowerSeries ((Fin a ⊕ Fin f) ⊕ {j // e j ∉ y})
              (ResidueField (logSpecialQuot e y))) i)) ⊔ C.plusIdeal.map φ).comap
            (Ideal.Quotient.mk (logSpecialIdeal e y)) := by
        rw [Ideal.span_le]
        rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          refine Ideal.mem_sup_left (Ideal.subset_span ⟨i, ?_⟩)
          simp only [Pi.zero_apply, map_zero, sub_zero]
        · rw [SetLike.mem_coe, Ideal.mem_comap, ← hφY j]
          exact Ideal.mem_sup_right (Ideal.mem_map_of_mem φ
            (Ideal.subset_span ⟨Sum.inl (Sum.inl j), hplus j, rfl⟩))
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          have h0 : Ideal.Quotient.mk (logSpecialIdeal e y) (e j) = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.le_radical (Ideal.subset_span ⟨j, hsupp j hj, rfl⟩)
          rw [h0]
          exact zero_mem _
      rw [logSpecialPrime, Ideal.map_le_iff_le_comap]
      intro z hz
      rw [hyP, hPy] at hz
      exact hle hz
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp only [Pi.zero_apply, map_zero, sub_zero]
        exact Ideal.mem_map_of_mem _ (hmemy _ (Set.mem_union_left _ ⟨i, rfl⟩))
      · rw [Ideal.map_le_iff_le_comap, Centre.plusIdeal, Ideal.span_le]
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨j, rfl⟩ := hWpos t ht
        rw [SetLike.mem_coe, Ideal.mem_comap]
        show φ (MvPowerSeries.X (Sum.inl (Sum.inl j))) ∈ logSpecialPrime e y
        rw [hφY j]
        exact Ideal.mem_map_of_mem _ (hmemy _ (Set.mem_union_right _ ⟨j, rfl⟩))
  have : IsNoetherianRing (Localization.AtPrime (logSpecialPrime e y)) :=
    IsLocalization.isNoetherianRing (logSpecialPrime e y).primeCompl _ inferInstance
  have hι := LocalInvariant.isLocalCompletion_adicCompletion
    (Localization.AtPrime (logSpecialPrime e y))
  obtain ⟨-, hio, -, -⟩ := ClassDD.sc1_pStar hDD g hgp hdimJ (logSpecialPrime e y) hyeq hι
  have h2 : ClassDD.io (logSpecialCompletion e y) g = ClassDD.io (logSpecialQuot e y) g := hio
  simp only [ClassDD.io, toLex_inj, Prod.mk.injEq] at h2
  exact h2.2.ge

theorem logSpecial_inv1J_eq [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧ logEpStar D e g g ≠ 0))
    (hμ : logMu (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e)
    (hc : logInv1 (logCompletion (Localization.AtPrime y))
        (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
          (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) g = logInv1 D e g) :
    logInv1 D (fun j => if e j ∈ y then e j else 0) g = logInv1 D e g := by
  rw [logSpecialProjSp5_inv1J g y]
  rcases hy with hy | ⟨hyP, hε⟩
  · exact le_antisymm (logSpecialProjSp5_le_of_dim_one g hg hD y hJ hy hμ hc)
      (logSpecialProj_inv1_le g hg hD y hJ hμ)
  · exact logSpecialProjSp5_eq_of_pStar g hg hD y hJ hyP hε

end SpecialProjection

end LargeCharacteristic.Mixed

end
