import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Mixed.LogGerm.Graded
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Mixed.CompleteCatenary
import LargeCharacteristic.Invariant.SepParamFinite
import LargeCharacteristic.Excellent.UnmixedAux
import LargeCharacteristic.Foundations.DimensionFormula

import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.Mixed.LogGerm.ConeRank
import LargeCharacteristic.Mixed.LogGerm.ConeRankS0

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Cone

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

def IsLogPreLift (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D) : Prop :=
  Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D ∧
    ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞) ∧
    ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
        Set.range (fun k => logStratumMk D e (u k))) *
        (maximalIdeal D).map (logStratumMk D e) ^ M

private theorem logConeNc_level_mono {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    {ω ω' : Fin n → ℝ} (h : ∀ i, ω i ≤ ω' i) (a : ℝ) {g : R} (hg : g ∈ valuativeLevel z ω a) :
    g ∈ valuativeLevel z ω' a := by
  intro v hv h0 r hr hz
  refine hg v hv h0 r hr fun i => le_trans ?_ (hz i)
  exact WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (h i) hr)

private theorem logConeNc_prod_pow_mem {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (β : Fin n → ℕ) (S : Finset (Fin n)) :
    ∏ i ∈ S, z i ^ β i ∈ Ideal.span (Set.range z) ^ (∑ i ∈ S, β i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) _) ih

private theorem logConeNc_monomialIdeal_le {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (l : ℕ) : valuativeMonomialIdeal z (fun _ => 1) l ≤ Ideal.span (Set.range z) ^ l := by
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  simp only [one_mul] at hβ
  exact Ideal.pow_le_pow_right hβ (logConeNc_prod_pow_mem z β Finset.univ)

private theorem logConeNc_pow_mem_of_equation {R : Type*} [CommRing R] {J K : Ideal R}
    (hJK : J ≤ K) {g : R} (hg : g ∈ K) {k : ℕ} {c : ℕ → R} (hc : ∀ l, 1 ≤ l → c l ∈ J ^ l)
    (heq : g ^ k + ∑ l ∈ Finset.Icc 1 k, c l * g ^ (k - l) = 0) :
    g ^ k ∈ J * K ^ (k - 1) := by
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
  obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.1 hl
  have h1 : c l ∈ J * K ^ (l - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
    have := hc (t + 1) hl1
    rw [pow_succ'] at this
    simpa using Ideal.mul_mono_right (Ideal.pow_right_mono hJK _) this
  have h2 := Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow hg (k - l))
  rwa [mul_assoc, ← pow_add, show l - 1 + (k - l) = k - 1 by omega] at h2

private theorem logConeNc_sup_pow_le {R : Type*} [CommRing R] {J K A B : Ideal R} (hA : A ≤ K)
    (hB : B ≤ K) {p q : ℕ} (hAp : A ^ (p + 1) ≤ J * K ^ p) (hBq : B ^ (q + 1) ≤ J * K ^ q) :
    (A ⊔ B) ^ (p + q + 1) ≤ J * K ^ (p + q) := by
  rw [← Submodule.add_eq_sup, add_pow]
  refine Finset.sum_induction _ (· ≤ J * K ^ (p + q)) (fun a b ha hb => ?_) (by simp)
    (fun m hm => ?_)
  · rw [Submodule.add_eq_sup]
    exact sup_le ha hb
  · refine le_trans (Ideal.mul_mono_right le_top) ?_
    rw [Ideal.mul_top]
    have hm' := Finset.mem_range.1 hm
    by_cases hpm : p + 1 ≤ m
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hpm
      have h := Ideal.mul_mono (Ideal.mul_mono hAp (Ideal.pow_right_mono hA t))
        (Ideal.pow_right_mono hB (p + q + 1 - (p + 1 + t)))
      rw [pow_add]
      refine le_trans h (le_of_eq ?_)
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    · have h := Ideal.mul_mono (Ideal.pow_right_mono hA m)
        (Ideal.mul_mono hBq (Ideal.pow_right_mono hB (p - m)))
      rw [show p + q + 1 - m = (q + 1) + (p - m) by omega, pow_add]
      refine le_trans h (le_of_eq ?_)
      rw [show p + q = q + (p - m) + m by omega, pow_add, pow_add]
      ring

private theorem logConeNc_span_pow_le {R : Type*} [CommRing R] {J K : Ideal R} {ι : Type*}
    (f : ι → R) (k : ι → ℕ) (s : Finset ι) (hf : ∀ i ∈ s, f i ∈ K)
    (hk : ∀ i ∈ s, f i ^ (k i + 1) ∈ J * K ^ (k i)) :
    ∃ p, Ideal.span (f '' (s : Set ι)) ^ (p + 1) ≤ J * K ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨p, hp⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hk j (Finset.mem_insert_of_mem hj))
    refine ⟨k i + p, ?_⟩
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    refine logConeNc_sup_pow_le ?_ ?_ ?_ hp
    · exact (Ideal.span_singleton_le_iff_mem _).2 (hf i (Finset.mem_insert_self i s))
    · rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact hf j (Finset.mem_insert_of_mem hj)
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hk i (Finset.mem_insert_self i s)

theorem IsLogGermLift.isLogPreLift (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) : IsLogPreLift (e := e) x Y u := by
  classical
  obtain ⟨hspan, hdim, hw, -, hx⟩ := hL
  refine ⟨hspan, hdim, ?_⟩
  have : IsNoetherianRing D := hD.isNoetherianRing
  have : IsReduced (logStratum D e) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  set K := (maximalIdeal D).map (logStratumMk D e) with hK
  set J := Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
    Set.range (fun k => logStratumMk D e (u k))) with hJ
  set J' := Ideal.span (Set.range (fun j => logStratumMk D e (Y j))) with hJ'
  have hJ'J : J' ≤ J := Ideal.span_mono Set.subset_union_left
  have hKeq : K = Ideal.span (Set.range (fun i => logStratumMk D e (x i))) ⊔ J := by
    rw [hK, ← hspan, Ideal.map_span, Set.image_union, Set.image_union, Set.image_union,
      Ideal.span_union, Ideal.span_union, Ideal.span_union, hJ, Ideal.span_union]
    have he : Ideal.span (logStratumMk D e '' Set.range e) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩))
    rw [he, sup_bot_eq, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, sup_assoc]
    rfl
  have hJK : J ≤ K := by rw [hKeq]; exact le_sup_right
  have hxK : ∀ i, logStratumMk D e (x i) ∈ K := fun i => by
    rw [hKeq]; exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hxk : ∀ i, ∃ k : ℕ, logStratumMk D e (x i) ^ (k + 1) ∈ J * K ^ k := by
    intro i
    have h1 : logStratumMk D e (x i) ∈ valuativeLevel (fun j => logStratumMk D e (Y j))
        (fun j => (((fun _ : Fin a => (1 : ℕ)) j : ℕ) : ℝ)) ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one]
      refine logConeNc_level_mono _ (fun j => ?_) 1 (hx i)
      simp only [Nat.cast_one]
      exact_mod_cast (hw j).2
    obtain ⟨k, c, hk, hc, heq⟩ := (valuativeLevel_iff_equation _ _ 1 _).1 h1
    have hc' : ∀ l, 1 ≤ l → c l ∈ J ^ l := fun l _ => by
      have := logConeNc_monomialIdeal_le (fun j => logStratumMk D e (Y j)) l
        (by simpa using hc l)
      exact Ideal.pow_right_mono hJ'J l this
    have := logConeNc_pow_mem_of_equation hJK (hxK i) hc' heq
    refine ⟨k - 1, ?_⟩
    rwa [Nat.sub_add_cancel hk]
  choose k hk using hxk
  obtain ⟨p, hp⟩ := logConeNc_span_pow_le (J := J) (K := K)
    (fun i => logStratumMk D e (x i)) k Finset.univ (fun i _ => hxK i) (fun i _ => hk i)
  rw [Finset.coe_univ, Set.image_univ] at hp
  have hle := logConeNc_sup_pow_le (q := 0) (le_sup_left.trans hKeq.ge) hJK hp (by simp)
  rw [← hKeq, add_zero] at hle
  refine ⟨p, le_antisymm hle ?_⟩
  rw [pow_succ']
  exact Ideal.mul_mono_left hJK

structure IsLogConeData (p₀ N₀ : ℕ) (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) : Prop where
  germ : IsLogGerm D e p₀ N₀
  preLift : IsLogPreLift (e := e) x Y u
  N_pos : 0 < N
  nY_pos : ∀ j, 0 < nY j
  mem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N
  allowed : (∃ j, 0 < nE j) ∨ ((ringChar (ResidueField D) : ℕ) : D) = 0

structure IsLogConeSetting (p₀ N₀ : ℕ) (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D)
    (w : Fin a → ℚ) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) : Prop
    extends IsLogConeData (e := e) p₀ N₀ x Y u N nY nE where
  lift : IsLogGermLift (e := e) g x Y u w
  w_eq : ∀ j, w j = (nY j : ℚ) / N

private theorem logConeNc_encard_sel {s : ℕ} (e : Fin s → D) (sel : Fin s → Prop)
    [DecidablePred sel] :
    {z | ∃ j, sel j ∧ z = e j}.encard ≤ ((Finset.univ.filter sel).card : ℕ∞) := by
  have : {z | ∃ j, sel j ∧ z = e j} = e '' ((Finset.univ.filter sel : Finset (Fin s)) : Set (Fin s)) := by
    ext z
    simp [eq_comm]
  rw [this, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_image_le _ _

private theorem logConeNc_encard_range {n : ℕ} {β : Type*} (y : Fin n → β) :
    (Set.range y).encard ≤ (n : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  simp

theorem logConeNc_centre [IsNoetherianRing D] {m a f s : ℕ} (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D)
    (e : Fin s → D) (sel : Fin s → Prop) [DecidablePred sel]
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞))
    (hx : ∀ i, x i ∈ (Ideal.span (Set.range Y ∪ {z | ∃ j, sel j ∧ z = e j})).radical) :
    Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, sel j ∧ z = e j}) =
        (Ideal.span (Set.range Y ∪ {z | ∃ j, sel j ∧ z = e j})).radical ∧
      (Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, sel j ∧ z = e j})).IsPrime ∧
      IsRegularLocalRing (D ⧸ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, sel j ∧ z = e j})) ∧
      ringKrullDim (D ⧸ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, sel j ∧ z = e j})) =
        ((f + (Finset.univ.filter fun j => ¬ sel j).card : ℕ) : WithBot ℕ∞) := by
  classical
  set Es := {z | ∃ j, sel j ∧ z = e j} with hEs
  set Er := {z | ∃ j, ¬ sel j ∧ z = e j} with hEr
  set I := Ideal.span (Set.range Y ∪ Es) with hI
  set P := Ideal.span (Set.range x ∪ Set.range Y ∪ Es) with hP
  have hmem : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, z ∈ maximalIdeal D :=
    fun z hz => hspan ▸ Ideal.subset_span hz
  have hIP : I ≤ P := Ideal.span_mono (by
    rintro z (hz | hz)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz)
  have hPrad : P ≤ I.radical := by
    rw [hP, Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | hz) | hz)
    · exact hx i
    · exact Ideal.le_radical (Ideal.subset_span (Or.inl hz))
    · exact Ideal.le_radical (Ideal.subset_span (Or.inr hz))
  have hPm : P ≤ maximalIdeal D := by
    rw [hP, Ideal.span_le]
    rintro z ((hz | hz) | ⟨j, -, rfl⟩)
    · exact hmem z (Or.inl (Or.inl (Or.inl hz)))
    · exact hmem z (Or.inl (Or.inl (Or.inr hz)))
    · exact hmem _ (Or.inr ⟨j, rfl⟩)
  have hPtop : P ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hPm
  have : Nontrivial (D ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hPtop
  have : IsLocalRing (D ⧸ P) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hdimIP : ringKrullDim (D ⧸ I) = ringKrullDim (D ⧸ P) := by
    have hz : PrimeSpectrum.zeroLocus (R := D) (I : Set D) = PrimeSpectrum.zeroLocus (P : Set D) := by
      apply le_antisymm
      · rw [← PrimeSpectrum.zeroLocus_radical I]
        exact PrimeSpectrum.zeroLocus_anti_mono hPrad
      · exact PrimeSpectrum.zeroLocus_anti_mono hIP
    rw [ringKrullDim_quotient, ringKrullDim_quotient, hz]
  have hIj : I ≤ Ring.jacobson D := by
    rw [← Ideal.jacobson_bot]
    refine le_trans ?_ (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    rw [hI, Ideal.span_le]
    rintro z (hz | ⟨j, -, rfl⟩)
    · exact hmem z (Or.inl (Or.inl (Or.inr hz)))
    · exact hmem _ (Or.inr ⟨j, rfl⟩)
  have hK := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I hIj
  have hIrank : (I.spanFinrank : ℕ∞) ≤ ((a + (Finset.univ.filter sel).card : ℕ) : ℕ∞) := by
    refine (Submodule.spanFinrank_span_le_encard _).trans ((Set.encard_union_le _ _).trans ?_)
    push_cast
    exact add_le_add (logConeNc_encard_range Y) (logConeNc_encard_sel e sel)
  have hcard : (Finset.univ.filter sel).card + (Finset.univ.filter fun j => ¬ sel j).card = s := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hlow : ((f + (Finset.univ.filter fun j => ¬ sel j).card : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (D ⧸ P) := by
    rw [hdim, hdimIP] at hK
    have hIrank' : I.spanFinrank ≤ a + (Finset.univ.filter sel).card := by exact_mod_cast hIrank
    obtain ⟨d, hd⟩ : ∃ d : ℕ∞, ringKrullDim (D ⧸ P) = d :=
      WithBot.ne_bot_iff_exists.1 (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0)
        (ringKrullDim_nonneg_of_nontrivial (R := D ⧸ P)))) |>.imp fun d h => h.symm
    rw [hd] at hK ⊢
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      have hK' : a + f + s ≤ k + I.spanFinrank := by exact_mod_cast hK
      exact_mod_cast (show f + (Finset.univ.filter fun j => ¬ sel j).card ≤ k by omega)
  have hmax : maximalIdeal (D ⧸ P) = Ideal.span (Ideal.Quotient.mk P '' (Set.range u ∪ Er)) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective,
      ← hspan, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨z, (((hz | hz) | hz) | ⟨j, rfl⟩), rfl⟩
      · rw [SetLike.mem_coe, (Ideal.Quotient.eq_zero_iff_mem (I := P)).2
          (Ideal.subset_span (Or.inl (Or.inl hz)))]
        exact zero_mem _
      · rw [SetLike.mem_coe, (Ideal.Quotient.eq_zero_iff_mem (I := P)).2
          (Ideal.subset_span (Or.inl (Or.inr hz)))]
        exact zero_mem _
      · exact Ideal.subset_span ⟨z, Or.inl hz, rfl⟩
      · by_cases hj : sel j
        · rw [SetLike.mem_coe, (Ideal.Quotient.eq_zero_iff_mem (I := P)).2
            (Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩))]
          exact zero_mem _
        · exact Ideal.subset_span ⟨e j, Or.inr ⟨j, hj, rfl⟩, rfl⟩
    · apply Ideal.span_mono
      rintro _ ⟨z, (hz | ⟨j, -, rfl⟩), rfl⟩
      · exact ⟨z, Or.inl (Or.inr hz), rfl⟩
      · exact ⟨e j, Or.inr ⟨j, rfl⟩, rfl⟩
  have hup : ((maximalIdeal (D ⧸ P)).spanFinrank : WithBot ℕ∞) ≤
      ((f + (Finset.univ.filter fun j => ¬ sel j).card : ℕ) : WithBot ℕ∞) := by
    have h1 : ((maximalIdeal (D ⧸ P)).spanFinrank : ℕ∞) ≤
        ((f + (Finset.univ.filter fun j => ¬ sel j).card : ℕ) : ℕ∞) := by
      rw [hmax]
      refine (Submodule.spanFinrank_span_le_encard _).trans ((Set.encard_image_le _ _).trans
        ((Set.encard_union_le _ _).trans ?_))
      push_cast
      exact add_le_add (logConeNc_encard_range u) (logConeNc_encard_sel e fun j => ¬ sel j)
    have h2 : (maximalIdeal (D ⧸ P)).spanFinrank ≤ f + (Finset.univ.filter fun j => ¬ sel j).card := by
      exact_mod_cast h1
    exact_mod_cast h2
  have hreg : IsRegularLocalRing (D ⧸ P) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hup.trans hlow)
  have hdimP : ringKrullDim (D ⧸ P) = ((f + (Finset.univ.filter fun j => ¬ sel j).card : ℕ) : WithBot ℕ∞) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal (D ⧸ P)).trans hup) hlow
  have : IsDomain (D ⧸ P) := LargeCharacteristic.IsRegularLocalRing.isDomain (D ⧸ P)
  have hprime : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).1 inferInstance
  exact ⟨le_antisymm hPrad ((Ideal.IsPrime.radical_le_iff hprime).2 hIP), hprime, hreg, hdimP⟩

theorem logConeNc_mem_radical {R : Type*} [CommRing R] [IsReduced R] [IsNoetherianRing R] {n : ℕ}
    (z : Fin n → R) (nz : Fin n → ℕ) {k : ℕ} (hk : 1 ≤ k) {g : R}
    (hg : g ∈ valuativeLevel z (fun i => (nz i : ℝ)) k) (I : Ideal R)
    (hI : ∀ i, 0 < nz i → z i ∈ I) : g ∈ I.radical := by
  classical
  obtain ⟨M, c, hM, hc, heq⟩ := (valuativeLevel_iff_equation z nz k g).1 hg
  have hmono : ∀ l, 1 ≤ l → valuativeMonomialIdeal z nz (l * k) ≤ I := by
    intro l hl
    rw [valuativeMonomialIdeal, Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    have hpos : 0 < ∑ i, nz i * β i := lt_of_lt_of_le (by nlinarith) hβ
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hni : 0 < nz i := Nat.pos_of_ne_zero (mul_ne_zero_iff.1 hi).1
    have hbi : β i ≠ 0 := (mul_ne_zero_iff.1 hi).2
    obtain ⟨c, hc⟩ := (dvd_pow_self (z i) hbi).trans (Finset.dvd_prod_of_mem (fun j => z j ^ β j)
      (Finset.mem_univ i))
    rw [SetLike.mem_coe, hc]
    exact Ideal.mul_mem_right _ _ (hI i hni)
  refine ⟨M, ?_⟩
  rw [eq_neg_of_add_eq_zero_left heq]
  refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
  exact Ideal.mul_mem_right _ _ (hmono l (Finset.mem_Icc.1 hl).1 (hc l))

private theorem logConeNc_omega_mem_radical (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {ε : Fin s → ℝ} (hε : ε ∈ logOmega (e := e) x Y w)
    (i : Fin m) :
    x i ∈ (Ideal.span (Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j})).radical := by
  have := hD.isNoetherianRing
  have := hD.isReduced
  have h1 : x i ∈ valuativeLevel (Fin.append Y e)
      (fun k => ((Fin.append (fun _ : Fin a => (1 : ℕ)) (fun j => ⌈ε j⌉₊) k : ℕ) : ℝ))
      ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    refine logConeNc_level_mono _ (fun k => ?_) 1 (hε.2 i)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Nat.cast_one]
      exact_mod_cast (hL.2.2.1 j).2
    · simp only [Fin.append_right]
      exact Nat.le_ceil _
  refine logConeNc_mem_radical _ _ le_rfl h1 _ fun k hk => ?_
  refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) k hk
  · rw [Fin.append_left]
    exact Ideal.subset_span (Or.inl ⟨j, rfl⟩)
  · rw [Fin.append_right] at hj ⊢
    exact Ideal.subset_span (Or.inr ⟨j, Nat.ceil_pos.1 hj, rfl⟩)

theorem logOmega_centre_isPrime (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    {ε : Fin s → ℝ} (hε : ε ∈ logOmega (e := e) x Y w) :
    Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j}) =
        (Ideal.span (Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j})).radical ∧
      (Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j})).IsPrime ∧
      IsRegularLocalRing (D ⧸ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j})) ∧
      ringKrullDim (D ⧸ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j})) =
        ((f + (Finset.univ.filter fun j => ε j = 0).card : ℕ) : WithBot ℕ∞) ∧
      ∀ P₀ ∈ minimalPrimes D,
        ((Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j})).map
          (Ideal.Quotient.mk P₀)).height =
          ((a + (Finset.univ.filter fun j => 0 < ε j).card : ℕ) : ℕ∞) := by
  classical
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  obtain ⟨hrad, hP, hreg, hdim⟩ := logConeNc_centre x Y u e (fun j => 0 < ε j) hL.1 hL.2.1
    (logConeNc_omega_mem_radical g hD hL hε)
  have hfilt : (Finset.univ.filter fun j => ¬ 0 < ε j) = Finset.univ.filter fun j => ε j = 0 :=
    Finset.filter_congr fun j _ => ⟨fun h => le_antisymm (not_lt.1 h) (hε.1 j),
      fun h => by rw [h]; exact lt_irrefl 0⟩
  rw [hfilt] at hdim
  refine ⟨hrad, hP, hreg, hdim, ?_⟩
  intro P₀ hP₀
  set P := Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j}) with hPdef
  set I := Ideal.span (Set.range Y ∪ {z | ∃ j, 0 < ε j ∧ z = e j}) with hIdef
  set c := (Finset.univ.filter fun j => 0 < ε j).card with hc
  set r := (Finset.univ.filter fun j => ε j = 0).card with hr
  have hcr : c + r = s := by
    rw [hc, hr, ← hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have hP₀p : P₀.IsPrime := hP₀.1.1
  set R := D ⧸ P₀
  have : IsDomain R := Ideal.Quotient.isDomain P₀
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr hP₀p.ne_top
  have : IsLocalRing R := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hPm : P ≤ maximalIdeal D := IsLocalRing.le_maximalIdeal hP.ne_top
  set Q := P.map (Ideal.Quotient.mk P₀) with hQ
  set Q' := I.map (Ideal.Quotient.mk P₀) with hQ'
  have hQm : Q ≤ maximalIdeal R := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P₀) Ideal.Quotient.mk_surjective]
    exact Ideal.map_mono hPm
  have hQtop : Q ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hQm
  have hIP : I ≤ P := by rw [hrad]; exact Ideal.le_radical
  have hradQ : Q.radical = Q'.radical := by
    apply le_antisymm
    · have : Q ≤ Q'.radical := by
        rw [hQ, hrad]
        exact Ideal.map_radical_le _
      simpa using Ideal.radical_mono this
    · exact Ideal.radical_mono (Ideal.map_mono hIP)
  have hminQ : Q.minimalPrimes = Q'.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hradQ, Ideal.radical_minimalPrimes]
  have hQ'top : Q' ≠ ⊤ := ne_top_of_le_ne_top hQtop (Ideal.map_mono hIP)
  apply le_antisymm
  ·
    have hh : Q.height = Q'.height := by
      rw [Ideal.height_eq_inf_minimalPrimes, hminQ, ← Ideal.height_eq_inf_minimalPrimes]
    rw [hh]
    refine (Ideal.height_le_spanFinrank Q' hQ'top).trans ?_
    have : (Q'.spanFinrank : ℕ∞) ≤ ((a + c : ℕ) : ℕ∞) := by
      rw [hQ', hIdef, Ideal.map_span]
      refine (Submodule.spanFinrank_span_le_encard _).trans ((Set.encard_image_le _ _).trans
        ((Set.encard_union_le _ _).trans ?_))
      push_cast
      exact add_le_add (logConeNc_encard_range Y) (logConeNc_encard_sel e fun j => 0 < ε j)
    exact this
  ·
    have hcat : IsCatenaryRing R := by
      have : Algebra.FiniteType D R :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ D P₀)
          (Ideal.Quotient.mkₐ_surjective D P₀)
      exact completeCatenary_isUniversallyCatenaryRing D R
    obtain ⟨n, -, hn, hnP⟩ := hD.equidimensional
    have hnR : ringKrullDim R = ((a + f + s : ℕ) : WithBot ℕ∞) := by
      rw [hnP P₀ hP₀, ← hn, hL.2.1]
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun J hJ => ?_
    have : J.IsPrime := hJ.1.1
    have hJM : J ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal this.ne_top
    have key := LargeCharacteristic.Excellent.unmixedAux_height_le_of_isCatenary hcat J (maximalIdeal R) hJM
    have hMh : ((maximalIdeal R).height : WithBot ℕ∞) = ((a + f + s : ℕ) : WithBot ℕ∞) := by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hnR]
    have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr this.ne_top
    have : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have hmapJ : (maximalIdeal R).map (Ideal.Quotient.mk J) = maximalIdeal (R ⧸ J) :=
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    have hPJ : ∀ z ∈ P, Ideal.Quotient.mk J (Ideal.Quotient.mk P₀ z) = 0 := fun z hz =>
      Ideal.Quotient.eq_zero_iff_mem.2 (hJ.1.2 (Ideal.mem_map_of_mem _ hz))
    let φ : (D ⧸ P) →+* R ⧸ J :=
      Ideal.Quotient.lift P ((Ideal.Quotient.mk J).comp (Ideal.Quotient.mk P₀)) hPJ
    have hφ : Function.Surjective φ := by
      intro z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk P z, rfl⟩
    have hdimJ : ringKrullDim (R ⧸ J) ≤ ((f + r : ℕ) : WithBot ℕ∞) := by
      rw [← hdim]
      exact ringKrullDim_le_of_surjective φ hφ
    have hMJ : (((maximalIdeal R).map (Ideal.Quotient.mk J)).height : WithBot ℕ∞) ≤
        ((f + r : ℕ) : WithBot ℕ∞) := by
      rw [hmapJ, IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact hdimJ
    have hMJ' : ((maximalIdeal R).map (Ideal.Quotient.mk J)).height ≤ ((f + r : ℕ) : ℕ∞) := by
      exact_mod_cast hMJ
    have hMh' : (maximalIdeal R).height = ((a + f + s : ℕ) : ℕ∞) := by exact_mod_cast hMh
    rw [hMh'] at key
    induction hJh : J.height using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      rw [hJh] at key
      have key' := key.trans (add_le_add le_rfl hMJ')
      have key'' : a + f + s ≤ k + (f + r) := by exact_mod_cast key'
      exact_mod_cast (show a + c ≤ k by omega)

private theorem logConeNc_coeff_mem (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (b : Laurent D 1) (hb : b ∈ logVertexAlgebra x Y e N nY nE) :
    ∀ l : Fin 1 → ℤ, l 0 < 0 → b.coeff l ∈
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := by
  classical
  set I := Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})
  induction hb using Algebra.adjoin_induction with
  | mem z hz =>
    intro l hl
    rcases hz with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_neg]
      · exact zero_mem _
      · intro h
        have := congrFun h 0
        simp at this
        omega
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        refine Ideal.subset_span (Or.inr ⟨j, ?_, rfl⟩)
        simp at hl
        omega
      · exact zero_mem _
  | algebraMap c =>
    intro l hl
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg]
    · exact zero_mem _
    · intro h
      rw [← h] at hl
      simp at hl
  | add y z _ _ hy hz =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hy l hl) (hz l hl)
  | mul y z _ _ hy hz =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Ideal.sum_mem _ fun l₁ _ => ?_
    rw [Finsupp.sum]
    refine Ideal.sum_mem _ fun l₂ _ => ?_
    split_ifs with h
    · by_cases h1 : l₁ 0 < 0
      · exact Ideal.mul_mem_right _ _ (hy l₁ h1)
      · have h2 : l₂ 0 < 0 := by
          have := congrFun h 0
          simp at this
          omega
        exact Ideal.mul_mem_left _ _ (hz l₂ h2)
    · exact zero_mem _

private theorem logConeNc_algebraMap_mem (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) {k : ℕ} (hk : 0 < k) (c : D)
    (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) c) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) c ∈
      Ideal.span {logVertexT x Y e N nY nE} := by
  have h : algebraMap D (logVertexAlgebra x Y e N nY nE) c = logVertexT x Y e N nY nE ^ k * b := by
    apply Subtype.ext
    rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, Subalgebra.coe_pow, hb]
    show algebraMap D (Laurent D 1) c = Laurent.tau 0 ^ k * Laurent.monomial _ c
    rw [Laurent.tau, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, one_mul, AddMonoidAlgebra.coe_algebraMap,
      Function.comp_apply]
    congr 1
    funext i
    fin_cases i
    simp
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) k hk)

theorem logConeNc_ker_eq (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (hN : 0 < N) (hY : ∀ j, 0 < nY j) :
    logConeKer x Y e N nY nE =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := by
  classical
  apply le_antisymm
  · intro d hd
    rw [logConeKer, RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hd
    obtain ⟨b, hb⟩ := hd
    have h1 := congrArg (fun z : logVertexAlgebra x Y e N nY nE => (z : Laurent D 1).coeff 0) hb
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at h1
    have h2 : (((b : Laurent D 1) * Laurent.tau 0).coeff 0) = (b : Laurent D 1).coeff (fun _ => -1) := by
      rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      congr 1
      funext i
      fin_cases i
      simp
    have h3 : (algebraMap D (Laurent D 1) d).coeff 0 = d := by
      rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Algebra.algebraMap_self, RingHom.id_apply]
    change ((b : Laurent D 1) * Laurent.tau 0).coeff 0 = _ at h1
    rw [h2, h3] at h1
    rw [← h1]
    exact logConeNc_coeff_mem x Y e N nY nE b b.2 _ (by simp)
  · rw [Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · rw [SetLike.mem_coe, logConeKer, RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem]
      exact logConeNc_algebraMap_mem x Y e N nY nE hN _ (logVertexX x Y e N nY nE i) rfl
    · rw [SetLike.mem_coe, logConeKer, RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem]
      exact logConeNc_algebraMap_mem x Y e N nY nE (hY j) _ (logVertexY x Y e N nY nE j) rfl
    · rw [SetLike.mem_coe, logConeKer, RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem]
      exact logConeNc_algebraMap_mem x Y e N nY nE hj _ (logVertexE x Y e N nY nE j) rfl

theorem logConeKer_eq (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    logConeKer x Y e N nY nE =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := by
  exact logConeNc_ker_eq x Y e N nY nE hS.N_pos hS.nY_pos

private theorem logConeNc_append_weights (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      fun i => ((Fin.append nY nE i : ℕ) : ℝ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem logConeNc_data_mem_radical (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) (i : Fin m) :
    x i ∈ (Ideal.span (Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})).radical := by
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  have h := hS.mem i
  rw [logConeNc_append_weights] at h
  refine logConeNc_mem_radical (Fin.append Y e) (Fin.append nY nE) hS.N_pos h _ fun k hk => ?_
  refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) k hk
  · rw [Fin.append_left]
    exact Ideal.subset_span (Or.inl ⟨j, rfl⟩)
  · rw [Fin.append_right] at hj ⊢
    exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)

theorem logConeNc_data_centre (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    (Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})).IsPrime ∧
      IsRegularLocalRing (D ⧸ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})) ∧
      ringKrullDim (D ⧸ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})) =
        ((f + (Finset.univ.filter fun j => nE j = 0).card : ℕ) : WithBot ℕ∞) := by
  have := hS.germ.isNoetherianRing
  obtain ⟨-, hP, hreg, hdim⟩ := logConeNc_centre x Y u e (fun j => 0 < nE j) hS.preLift.1
    hS.preLift.2.1 (logConeNc_data_mem_radical hS)
  have hfilt : (Finset.univ.filter fun j => ¬ 0 < nE j) = Finset.univ.filter fun j => nE j = 0 :=
    Finset.filter_congr fun j _ => by omega
  rw [hfilt] at hdim
  exact ⟨hP, hreg, hdim⟩

theorem logConeNc_base_equiv (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    (logConeKer x Y e N nY nE).IsPrime ∧ ∃ (κ : Type u) (_ : Field κ),
      Nonempty (logConeBase x Y e N nY nE ≃+*
        MvPowerSeries (Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ) := by
  classical
  have := hS.germ.isNoetherianRing
  have := hS.germ.isAdicComplete
  have hker := logConeNc_ker_eq x Y e N nY nE hS.N_pos hS.nY_pos
  set P := Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) with hPdef
  obtain ⟨hP, hreg, hdim⟩ := logConeNc_data_centre hS
  refine ⟨hker ▸ hP, ?_⟩
  have hPtop : P ≠ ⊤ := hP.ne_top
  have : Nontrivial (D ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hPtop
  have : IsRegularLocalRing (D ⧸ P) := hreg

  set p := ringChar (ResidueField D) with hpdef
  have hpp : p.Prime := hS.germ.prime_residueChar
  have hpP : (p : D) ∈ P := by
    rcases hS.allowed with ⟨j, hj⟩ | h0
    · rcases hS.germ.vertical with h0 | ⟨-, hv⟩
      · rw [h0]; exact zero_mem _
      · have hej : e j ∈ P := Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
        exact (Ideal.span_singleton_le_iff_mem P).2 hej (hv j)
    · rw [h0]; exact zero_mem _
  have hpA : ((p : ℕ) : D ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  have hpK : ((p : ℕ) : ResidueField (D ⧸ P)) = 0 := by
    rw [← map_natCast (IsLocalRing.residue (D ⧸ P)), hpA, map_zero]
  have hchar : ringChar (D ⧸ P) = ringChar (ResidueField (D ⧸ P)) := by
    rw [ringChar.eq_iff.2 ((CharP.charP_iff_prime_eq_zero hpp).2 hpA),
      ringChar.eq_iff.2 ((CharP.charP_iff_prime_eq_zero hpp).2 hpK)]
  obtain ⟨κ, _, n, ⟨φ⟩⟩ := completeCatenary_completion_equiv_field (D ⧸ P) hchar
  have hcomp : IsAdicComplete (maximalIdeal (D ⧸ P)) (D ⧸ P) :=
    LargeCharacteristic.sepFinite_quotient_isAdicComplete P hPtop
  let ψ : (D ⧸ P) ≃+* AdicCompletion (maximalIdeal (D ⧸ P)) (D ⧸ P) :=
    RingEquiv.ofBijective (algebraMap (D ⧸ P) (AdicCompletion (maximalIdeal (D ⧸ P)) (D ⧸ P)))
      (AdicCompletion.of_bijective_iff.2 hcomp)
  have hn : n = f + (Finset.univ.filter fun j => nE j = 0).card := by
    have h1 := ringKrullDim_eq_of_ringEquiv (ψ.trans φ)
    rw [hdim, LargeCharacteristic.ringKrullDim_mvPowerSeries, Fintype.card_fin] at h1
    exact_mod_cast h1.symm
  subst hn
  refine ⟨κ, inferInstance, ⟨?_⟩⟩
  exact (Ideal.quotEquivOfEq hker).trans (ψ.trans φ)

theorem logConeBase_equiv (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    (logConeKer x Y e N nY nE).IsPrime ∧ ∃ (κ : Type u) (_ : Field κ),
      Nonempty (logConeBase x Y e N nY nE ≃+*
        MvPowerSeries (Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ) := by
  exact logConeNc_base_equiv hS

private theorem logConeNc_sum_single {ι : Type*} (S : Finset ι) (l : Fin 1 → ℤ) (c : ι → D) :
    ∑ i ∈ S, (AddMonoidAlgebra.single l (c i) : Laurent D 1) =
      AddMonoidAlgebra.single l (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, AddMonoidAlgebra.single_add]

private theorem logConeNc_algebraMap_mem_range (d : D) :
    algebraMap D (logGr x Y e N nY nE) d ∈ (logConeMap x Y e N nY nE).range :=
  ⟨MvPolynomial.C (Ideal.Quotient.mk _ d), by
    rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]⟩

private theorem logConeNc_Y_mem_range (j : Fin a) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexY x Y e N nY nE j) ∈
      (logConeMap x Y e N nY nE).range :=
  ⟨MvPolynomial.X (Sum.inl j), by rw [logConeMap, MvPolynomial.eval₂Hom_X']; rfl⟩

private theorem logConeNc_E_mem_range (j : Fin s) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexE x Y e N nY nE j) ∈
      (logConeMap x Y e N nY nE).range := by
  by_cases hj : 0 < nE j
  · exact ⟨MvPolynomial.X (Sum.inr ⟨j, hj⟩), by rw [logConeMap, MvPolynomial.eval₂Hom_X']; rfl⟩
  · have h0 : nE j = 0 := by omega
    have : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap]
      show Laurent.monomial (fun _ => -((nE j : ℕ) : ℤ)) (e j) = algebraMap D (Laurent D 1) (e j)
      rw [h0, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
    rw [this, Ideal.Quotient.mk_algebraMap]
    exact logConeNc_algebraMap_mem_range (e j)

private theorem logConeNc_gen_coe (i : Fin (a + s)) :
    ((Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i :
      logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.monomial (fun _ => -((Fin.append nY nE i : ℕ) : ℤ)) (Fin.append Y e i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; rfl
  · simp only [Fin.append_right]; rfl

private theorem logConeNc_gen_mem_range (i : Fin (a + s)) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i) ∈
      (logConeMap x Y e N nY nE).range := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact logConeNc_Y_mem_range j
  · rw [Fin.append_right]; exact logConeNc_E_mem_range j

private theorem logConeNc_prod_gen_mem_range (β : Fin (a + s) → ℕ) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i) ∈
      (logConeMap x Y e N nY nE).range := by
  simp only [map_prod, map_pow]
  exact prod_mem fun i _ => pow_mem (logConeNc_gen_mem_range i) _

private theorem logConeNc_monomial_mem (k : ℕ) (c : D)
    (hc : c ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) k) :
    ∃ b : logVertexAlgebra x Y e N nY nE,
      (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) c ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈
        (logConeMap x Y e N nY nE).range := by
  classical
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    obtain ⟨d, hd⟩ : ∃ d, d = ∑ i, Fin.append nY nE i * β i - k := ⟨_, rfl⟩
    refine ⟨logVertexT x Y e N nY nE ^ d *
      ∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i, ?_, ?_⟩
    · have hprod : ((∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i :
          logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
          ∏ i, (AddMonoidAlgebra.single (fun _ : Fin 1 => -((Fin.append nY nE i : ℕ) : ℤ))
            (Fin.append Y e i)) ^ β i := by
        rw [SubmonoidClass.coe_finsetProd]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [SubmonoidClass.coe_pow, logConeNc_gen_coe]
        rfl
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hprod]
      show (AddMonoidAlgebra.single (Pi.single 0 1) 1 : Laurent D 1) ^ d * _ = _
      simp only [AddMonoidAlgebra.single_pow]
      rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, one_pow, one_mul,
        Laurent.monomial]
      congr 1
      funext t
      fin_cases t
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [if_pos (Subsingleton.elim _ _)]
      simp only [nsmul_eq_mul, mul_one, mul_neg, Finset.sum_neg_distrib]
      rw [hd, Nat.cast_sub hβ, Nat.cast_sum]
      simp only [Nat.cast_mul]
      have hcomm : ∑ i, ((Fin.append nY nE i : ℕ) : ℤ) * (β i : ℤ) =
          ∑ i, (β i : ℤ) * ((Fin.append nY nE i : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      ring
    · have hT : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
          (logVertexT x Y e N nY nE) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [map_mul, map_pow, hT]
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · rw [hd0, pow_zero, one_mul]
        exact logConeNc_prod_gen_mem_range β
      · rw [zero_pow hd0.ne', zero_mul]
        exact zero_mem _
  | zero =>
    refine ⟨0, ?_, by rw [map_zero]; exact zero_mem _⟩
    rw [ZeroMemClass.coe_zero, Laurent.monomial, AddMonoidAlgebra.single_zero]
  | add y z _ _ hy hz =>
    obtain ⟨b₁, h₁, r₁⟩ := hy
    obtain ⟨b₂, h₂, r₂⟩ := hz
    refine ⟨b₁ + b₂, ?_, by rw [map_add]; exact add_mem r₁ r₂⟩
    rw [Subalgebra.coe_add, h₁, h₂, Laurent.monomial, Laurent.monomial, Laurent.monomial,
      AddMonoidAlgebra.single_add]
  | smul d y _ hy =>
    obtain ⟨b, h, r⟩ := hy
    refine ⟨algebraMap D _ d * b, ?_, ?_⟩
    · rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, smul_eq_mul, Laurent.monomial,
        Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add]
    · rw [map_mul, Ideal.Quotient.mk_algebraMap]
      exact mul_mem (logConeNc_algebraMap_mem_range d) r

private theorem logConeNc_exp (M l N : ℕ) (hl : l ≤ M) :
    (fun _ : Fin 1 => -((l * N : ℕ) : ℤ)) + (M - l) • (fun _ : Fin 1 => -(N : ℤ)) =
      M • (fun _ : Fin 1 => -(N : ℤ)) := by
  funext t
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast [Nat.cast_sub hl]
  ring

private theorem logConeNc_isIntegral [IsNoetherianRing D] [IsReduced D]
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (i : Fin m) :
    letI := (logConeMap x Y e N nY nE).toAlgebra
    IsIntegral (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logConeX x Y e N nY nE i) := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  have h := hmem i
  rw [logConeNc_append_weights] at h
  obtain ⟨M, c, hM, hc, heq⟩ := (valuativeLevel_iff_equation _ _ N _).1 h
  have hb := fun l => logConeNc_monomial_mem (x := x) (Y := Y) (e := e) (N := N) (nY := nY)
    (nE := nE) (l * N) (c l) (hc l)
  choose b hb hbr using hb
  choose q hq using hbr
  refine ⟨Polynomial.X ^ M + ∑ l ∈ Finset.Icc 1 M, Polynomial.C (q l) * Polynomial.X ^ (M - l),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe M)).2 fun l hl => ?_
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact (WithBot.coe_lt_coe.2 (show M - l < M by omega) : ((M - l : ℕ) : WithBot ℕ) < (M : WithBot ℕ))
  · have hzero : logVertexX x Y e N nY nE i ^ M +
        ∑ l ∈ Finset.Icc 1 M, b l * logVertexX x Y e N nY nE i ^ (M - l) = 0 := by
      apply Subtype.ext
      rw [Subalgebra.coe_add, Subalgebra.coe_pow, ZeroMemClass.coe_zero]
      rw [show ((∑ l ∈ Finset.Icc 1 M, b l * logVertexX x Y e N nY nE i ^ (M - l) :
          logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
          ∑ l ∈ Finset.Icc 1 M, AddMonoidAlgebra.single (M • (fun _ : Fin 1 => -(N : ℤ)))
            (c l * x i ^ (M - l)) from ?_]
      · show (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i)) ^ M + _ = 0
        rw [AddMonoidAlgebra.single_pow, logConeNc_sum_single, ← AddMonoidAlgebra.single_add,
          heq, AddMonoidAlgebra.single_zero]
      · rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hb l]
        show AddMonoidAlgebra.single _ (c l) *
          (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i)) ^ (M - l) = _
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
          logConeNc_exp M l N (Finset.mem_Icc.1 hl).2]
    have hφ : ∀ z, algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) z = logConeMap x Y e N nY nE z := fun _ => rfl
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hφ, hq]
    rw [logConeX, ← map_pow]
    simp only [← map_pow, ← map_mul]
    rw [← map_sum, ← map_add, hzero, map_zero]

private theorem logConeNc_adjoin_eq_top :
    letI := (logConeMap x Y e N nY nE).toAlgebra
    Algebra.adjoin (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (Set.range (logConeX x Y e N nY nE)) = ⊤ := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hrange : ∀ w ∈ (logConeMap x Y e N nY nE).range, w ∈ Algebra.adjoin
      (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (Set.range (logConeX x Y e N nY nE)) := by
    rintro _ ⟨q, rfl⟩
    exact Subalgebra.algebraMap_mem _ q
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · show Ideal.Quotient.mk _ (logVertexT x Y e N nY nE) ∈ _
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      exact zero_mem _
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
    · exact hrange _ (logConeNc_Y_mem_range j)
    · exact hrange _ (logConeNc_E_mem_range j)
  | algebraMap c =>
    refine hrange _ ?_
    rw [show (⟨algebraMap D (Laurent D 1) c, _⟩ : logVertexAlgebra x Y e N nY nE) =
      algebraMap D _ c from rfl, Ideal.Quotient.mk_algebraMap]
    exact logConeNc_algebraMap_mem_range c
  | add y z hy hz ihy ihz =>
    rw [show (⟨y + z, add_mem hy hz⟩ : logVertexAlgebra x Y e N nY nE) = ⟨y, hy⟩ + ⟨z, hz⟩ from rfl,
      map_add]
    exact add_mem ihy ihz
  | mul y z hy hz ihy ihz =>
    rw [show (⟨y * z, mul_mem hy hz⟩ : logVertexAlgebra x Y e N nY nE) = ⟨y, hy⟩ * ⟨z, hz⟩ from rfl,
      map_mul]
    exact mul_mem ihy ihz

theorem logConeNc_map_finite_of_mem [IsNoetherianRing D] [IsReduced D]
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N) :
    (logConeMap x Y e N nY nE).Finite := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  unfold RingHom.Finite
  rw [Module.finite_def, ← Algebra.top_toSubmodule, ← logConeNc_adjoin_eq_top]
  exact fg_adjoin_of_finite (Set.finite_range _) (by
    rintro _ ⟨i, rfl⟩
    exact logConeNc_isIntegral hmem i)

theorem logConeNc_map_finite (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    (logConeMap x Y e N nY nE).Finite := by
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  exact logConeNc_map_finite_of_mem hS.mem

private theorem logConeNc_single_coeff_mem (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (b : Laurent D 1)
    (hb : b ∈ logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) :
    (AddMonoidAlgebra.single l (b.coeff l) : Laurent D 1) ∈ logVertexAlgebra x Y e N nY nE := by
  classical
  induction hb using Algebra.adjoin_induction generalizing l with
  | mem z hz =>
    have : ∃ (l' : Fin 1 → ℤ) (c : D), z = AddMonoidAlgebra.single l' c := by
      rcases hz with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩ <;> exact ⟨_, _, rfl⟩
    obtain ⟨l', c, rfl⟩ := this
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact Algebra.subset_adjoin hz
    · rw [AddMonoidAlgebra.single_zero]
      exact zero_mem _
  | algebraMap c =>
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact Subalgebra.algebraMap_mem _ c
    · rw [AddMonoidAlgebra.single_zero]
      exact zero_mem _
  | add y z _ _ hy hz =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.single_add]
    exact add_mem (hy l) (hz l)
  | mul y z _ _ hy hz =>
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, ← logConeNc_sum_single]
    refine sum_mem fun l₁ _ => ?_
    rw [Finsupp.sum, ← logConeNc_sum_single]
    refine sum_mem fun l₂ _ => ?_
    split_ifs with h
    · rw [← h, ← AddMonoidAlgebra.single_mul_single]
      exact mul_mem (hy l₁) (hz l₂)
    · rw [AddMonoidAlgebra.single_zero]
      exact zero_mem _

private def logConeNc_comp {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (b : logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) :
    logVertexAlgebra x Y e N nY nE :=
  ⟨AddMonoidAlgebra.single l ((b : Laurent D 1).coeff l),
    logConeNc_single_coeff_mem x Y e N nY nE b b.2 l⟩

private theorem logConeNc_comp_coe {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (b : logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) :
    ((logConeNc_comp b l : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single l ((b : Laurent D 1).coeff l) := rfl

private theorem logConeNc_comp_add {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (b c : logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) :
    logConeNc_comp (b + c) l = logConeNc_comp b l + logConeNc_comp c l := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, logConeNc_comp_coe, logConeNc_comp_coe, logConeNc_comp_coe,
    Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.single_add]

private theorem logConeNc_comp_mul {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (b c : logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) :
    logConeNc_comp (b * c) l = ∑ l₁ ∈ (b : Laurent D 1).coeff.support,
      ∑ l₂ ∈ (c : Laurent D 1).coeff.support,
        if l₁ + l₂ = l then logConeNc_comp b l₁ * logConeNc_comp c l₂ else 0 := by
  classical
  apply Subtype.ext
  rw [logConeNc_comp_coe, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul, Finsupp.sum,
    ← logConeNc_sum_single, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Finsupp.sum, ← logConeNc_sum_single, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  split_ifs with h
  · rw [Subalgebra.coe_mul, logConeNc_comp_coe, logConeNc_comp_coe,
      AddMonoidAlgebra.single_mul_single, h]
  · rw [AddMonoidAlgebra.single_zero, ZeroMemClass.coe_zero]

private theorem logConeNc_sum_comp {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (b : logVertexAlgebra x Y e N nY nE) :
    b = ∑ l ∈ (b : Laurent D 1).coeff.support, logConeNc_comp b l := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [logConeNc_comp_coe]
  exact (AddMonoidAlgebra.sum_coeff_single (b : Laurent D 1)).symm

private theorem logConeNc_comp_eq_zero {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (b : logVertexAlgebra x Y e N nY nE) {l : Fin 1 → ℤ}
    (hl : l ∉ (b : Laurent D 1).coeff.support) : logConeNc_comp b l = 0 := by
  apply Subtype.ext
  rw [logConeNc_comp_coe, Finsupp.notMem_support_iff.1 hl, AddMonoidAlgebra.single_zero,
    ZeroMemClass.coe_zero]

private theorem logConeNc_sum_erase_mem {R ι : Type*} [CommRing R] [DecidableEq ι] {I : Ideal R}
    {S : Finset ι} {f : ι → R} {i₀ : ι} (hi : i₀ ∈ S) (hsum : ∑ i ∈ S, f i ∈ I)
    (hrest : ∀ i ∈ S, i ≠ i₀ → f i ∈ I) : f i₀ ∈ I := by
  rw [← Finset.add_sum_erase S f hi] at hsum
  have h2 : ∑ i ∈ S.erase i₀, f i ∈ I :=
    Ideal.sum_mem _ fun i hi' => hrest i (Finset.mem_of_mem_erase hi') (Finset.ne_of_mem_erase hi')
  have := sub_mem hsum h2
  rwa [add_sub_cancel_right] at this

private theorem logConeNc_fin1_ext {l₁ l₂ : Fin 1 → ℤ} (h : l₁ 0 = l₂ 0) : l₁ = l₂ := by
  funext t
  fin_cases t
  exact h

theorem logConeNc_comp_mem_of_minimal {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} {Q : Ideal (logVertexAlgebra x Y e N nY nE)}
    (hQ : Q ∈ (Ideal.span {logVertexT x Y e N nY nE}).minimalPrimes)
    {b : logVertexAlgebra x Y e N nY nE} (hb : b ∈ Q) (l : Fin 1 → ℤ) :
    logConeNc_comp b l ∈ Q := by
  classical
  have hQp : Q.IsPrime := hQ.1.1
  let H : Ideal (logVertexAlgebra x Y e N nY nE) :=
    { carrier := {b | ∀ l, logConeNc_comp b l ∈ Q}
      add_mem' := fun {b c} hb hc l => by
        rw [logConeNc_comp_add]
        exact add_mem (hb l) (hc l)
      zero_mem' := fun l => by
        rw [logConeNc_comp_eq_zero 0 (by simp)]
        exact zero_mem _
      smul_mem' := fun c b hb l => by
        rw [smul_eq_mul, logConeNc_comp_mul]
        refine sum_mem fun l₁ _ => sum_mem fun l₂ _ => ?_
        split_ifs
        · exact Q.mul_mem_left _ (hb l₂)
        · exact zero_mem _ }
  have hmemH : ∀ b, b ∈ H ↔ ∀ l, logConeNc_comp b l ∈ Q := fun _ => Iff.rfl
  have hHQ : H ≤ Q := fun b hb => by
    rw [logConeNc_sum_comp b]
    exact sum_mem fun l _ => (hmemH b).1 hb l
  have hTH : Ideal.span {logVertexT x Y e N nY nE} ≤ H := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hmemH]
    intro l
    by_cases hl : l ∈ ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) :
        Laurent D 1).coeff.support
    · have hl' : l = Pi.single 0 1 := by
        by_contra hne
        apply (Finsupp.mem_support_iff.1 hl)
        show (AddMonoidAlgebra.single (Pi.single 0 1) (1 : D)).coeff l = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)]
      have : logConeNc_comp (logVertexT x Y e N nY nE) l = logVertexT x Y e N nY nE := by
        apply Subtype.ext
        rw [logConeNc_comp_coe, hl']
        show AddMonoidAlgebra.single _ ((AddMonoidAlgebra.single (Pi.single 0 1) (1 : D)).coeff _) =
          AddMonoidAlgebra.single (Pi.single 0 1) (1 : D)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      rw [this]
      exact hQ.1.2 (Ideal.mem_span_singleton_self _)
    · rw [logConeNc_comp_eq_zero _ hl]
      exact zero_mem _
  have hHp : H.IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : logVertexAlgebra x Y e N nY nE) ∈ H := htop ▸ Submodule.mem_top
      have h2 : logConeNc_comp (1 : logVertexAlgebra x Y e N nY nE) 0 = 1 := by
        apply Subtype.ext
        rw [logConeNc_comp_coe, OneMemClass.coe_one, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      exact hQp.ne_top ((Ideal.eq_top_iff_one _).2 (h2 ▸ (hmemH 1).1 h1 0))
    · by_contra hcon
      push Not at hcon
      obtain ⟨ha, hb⟩ := hcon
      rw [hmemH] at ha hb
      push Not at ha hb
      set Sa := ((a : Laurent D 1).coeff.support).filter fun l => logConeNc_comp a l ∉ Q
      set Sb := ((b : Laurent D 1).coeff.support).filter fun l => logConeNc_comp b l ∉ Q
      have hSa : Sa.Nonempty := by
        obtain ⟨l, hl⟩ := ha
        refine ⟨l, Finset.mem_filter.2 ⟨?_, hl⟩⟩
        by_contra hns
        rw [logConeNc_comp_eq_zero _ hns] at hl
        exact hl (zero_mem _)
      have hSb : Sb.Nonempty := by
        obtain ⟨l, hl⟩ := hb
        refine ⟨l, Finset.mem_filter.2 ⟨?_, hl⟩⟩
        by_contra hns
        rw [logConeNc_comp_eq_zero _ hns] at hl
        exact hl (zero_mem _)
      obtain ⟨la, hla, hlamax⟩ := Finset.exists_max_image Sa (fun l => l 0) hSa
      obtain ⟨lb, hlb, hlbmax⟩ := Finset.exists_max_image Sb (fun l => l 0) hSb
      obtain ⟨hla1, hla2⟩ := Finset.mem_filter.1 hla
      obtain ⟨hlb1, hlb2⟩ := Finset.mem_filter.1 hlb
      have hAbove : ∀ l ∈ (a : Laurent D 1).coeff.support, la 0 < l 0 → logConeNc_comp a l ∈ Q := by
        intro l hl hlt
        by_contra hn
        have := hlamax l (Finset.mem_filter.2 ⟨hl, hn⟩)
        omega
      have hBbove : ∀ l ∈ (b : Laurent D 1).coeff.support, lb 0 < l 0 → logConeNc_comp b l ∈ Q := by
        intro l hl hlt
        by_contra hn
        have := hlbmax l (Finset.mem_filter.2 ⟨hl, hn⟩)
        omega
      have hab' := (hmemH _).1 hab (la + lb)
      rw [logConeNc_comp_mul] at hab'
      have hinner := logConeNc_sum_erase_mem hla1 hab' (fun l₁ hl₁ hne => by
        refine sum_mem fun l₂ hl₂ => ?_
        split_ifs with h
        · have h0 := congrFun h 0
          simp only [Pi.add_apply] at h0
          rcases lt_trichotomy (l₁ 0) (la 0) with hlt | heq | hgt
          · exact Q.mul_mem_left _ (hBbove l₂ hl₂ (by omega))
          · exact absurd (logConeNc_fin1_ext heq) hne
          · exact Q.mul_mem_right _ (hAbove l₁ hl₁ hgt)
        · exact zero_mem _)
      have hterm := logConeNc_sum_erase_mem hlb1 hinner (fun l₂ hl₂ hne => by
        split_ifs with h
        · exfalso
          apply hne
          have h0 := congrFun h 0
          simp only [Pi.add_apply] at h0
          exact logConeNc_fin1_ext (by omega)
        · exact zero_mem _)
      rw [if_pos rfl] at hterm
      rcases hQp.mem_or_mem hterm with h | h
      · exact hla2 h
      · exact hlb2 h
  have hQH : Q ≤ H := hQ.2 ⟨hHp, hTH⟩ hHQ
  exact (hmemH b).1 (hQH hb) l

private theorem logConeNc_coeff_zero_mul (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (b c : logVertexAlgebra x Y e N nY nE) :
    ((b * c : logVertexAlgebra x Y e N nY nE) : Laurent D 1).coeff 0 -
        (b : Laurent D 1).coeff 0 * (c : Laurent D 1).coeff 0 ∈
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := by
  classical
  have hterm : ∀ h : Fin 1 → ℤ, h ≠ 0 → (b : Laurent D 1).coeff h * (c : Laurent D 1).coeff (-h + 0) ∈
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := by
    intro h hh
    have hh0 : h 0 ≠ 0 := fun h0 => hh (logConeNc_fin1_ext (by simpa using h0))
    rcases lt_or_gt_of_ne hh0 with hlt | hgt
    · exact Ideal.mul_mem_right _ _ (logConeNc_coeff_mem x Y e N nY nE b b.2 h hlt)
    · exact Ideal.mul_mem_left _ _ (logConeNc_coeff_mem x Y e N nY nE c c.2 _ (by simp; omega))
  rw [Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  by_cases h0 : (0 : Fin 1 → ℤ) ∈ (b : Laurent D 1).coeff.support
  · rw [← Finset.add_sum_erase _ _ h0, neg_zero, zero_add, add_sub_cancel_left]
    exact Ideal.sum_mem _ fun h hh => hterm h (Finset.ne_of_mem_erase hh)
  · rw [Finsupp.notMem_support_iff.1 h0, zero_mul, sub_zero]
    exact Ideal.sum_mem _ fun h hh => hterm h (fun he => h0 (he ▸ hh))

private def logConeNc_vertex (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hI : Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) ≤ maximalIdeal D) :
    Ideal (logVertexAlgebra x Y e N nY nE) where
  carrier := {b | (b : Laurent D 1).coeff 0 ∈ maximalIdeal D}
  add_mem' := fun {b c} hb hc => by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply] at hb hc ⊢
    exact add_mem hb hc
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply]
    exact zero_mem _
  smul_mem' := fun c b hb => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hb ⊢
    have h := hI (logConeNc_coeff_zero_mul x Y e N nY nE c b)
    have := add_mem h (Ideal.mul_mem_left _ ((c : Laurent D 1).coeff 0) hb)
    rwa [sub_add_cancel] at this

private theorem logConeNc_mem_vertex (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hI : Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) ≤ maximalIdeal D)
    (b : logVertexAlgebra x Y e N nY nE) :
    b ∈ logConeNc_vertex x Y e N nY nE hI ↔ (b : Laurent D 1).coeff 0 ∈ maximalIdeal D := Iff.rfl

private theorem logConeNc_vertex_isPrime (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hI : Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) ≤ maximalIdeal D) :
    (logConeNc_vertex x Y e N nY nE hI).IsPrime := by
  refine ⟨fun htop => ?_, fun {b c} hbc => ?_⟩
  · have h1 : (1 : logVertexAlgebra x Y e N nY nE) ∈ logConeNc_vertex x Y e N nY nE hI :=
      htop ▸ Submodule.mem_top
    rw [logConeNc_mem_vertex, OneMemClass.coe_one, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
    exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · rw [logConeNc_mem_vertex] at hbc ⊢
    rw [logConeNc_mem_vertex]
    have h := hI (logConeNc_coeff_zero_mul x Y e N nY nE b c)
    have := sub_mem hbc h
    rw [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal D).isPrime.mem_or_mem this

private theorem logConeNc_T_mem_vertex (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hI : Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) ≤ maximalIdeal D) :
    logVertexT x Y e N nY nE ∈ logConeNc_vertex x Y e N nY nE hI := by
  rw [logConeNc_mem_vertex]
  show (AddMonoidAlgebra.single (Pi.single 0 1) (1 : D)).coeff 0 ∈ maximalIdeal D
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  · exact zero_mem _
  · intro h
    have := congrFun h 0
    simp at this

private theorem logConeNc_comp_zero {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} (b : logVertexAlgebra x Y e N nY nE) :
    logConeNc_comp b 0 = algebraMap D _ ((b : Laurent D 1).coeff 0) := by
  apply Subtype.ext
  rw [logConeNc_comp_coe, Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem logConeNc_minimal_le_vertex (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hI : Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) ≤ maximalIdeal D)
    {Q : Ideal (logVertexAlgebra x Y e N nY nE)}
    (hQ : Q ∈ (Ideal.span {logVertexT x Y e N nY nE}).minimalPrimes) :
    Q ≤ logConeNc_vertex x Y e N nY nE hI := by
  intro b hb
  rw [logConeNc_mem_vertex]
  by_contra hn
  have hc := logConeNc_comp_mem_of_minimal hQ hb 0
  rw [logConeNc_comp_zero] at hc
  have hu : IsUnit ((b : Laurent D 1).coeff 0) := (IsLocalRing.notMem_maximalIdeal).1 hn
  exact hQ.1.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hc (hu.map _))

private def logConeNc_ext (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (p : Ideal D) : Ideal (logVertexAlgebra x Y e N nY nE) where
  carrier := {b | ∀ l, (b : Laurent D 1).coeff l ∈ p}
  add_mem' := fun {b c} hb hc l => by
    rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hb l) (hc l)
  zero_mem' := fun l => by
    rw [ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact zero_mem _
  smul_mem' := fun c b hb l => by
    classical
    rw [smul_eq_mul, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Ideal.sum_mem _ fun l₁ _ => ?_
    rw [Finsupp.sum]
    refine Ideal.sum_mem _ fun l₂ _ => ?_
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hb l₂)
    · exact zero_mem _

private theorem logConeNc_mem_ext (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (p : Ideal D) (b : logVertexAlgebra x Y e N nY nE) :
    b ∈ logConeNc_ext x Y e N nY nE p ↔ ∀ l, (b : Laurent D 1).coeff l ∈ p := Iff.rfl

private theorem logConeNc_ext_mono (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) {p p' : Ideal D} (h : p ≤ p') :
    logConeNc_ext x Y e N nY nE p ≤ logConeNc_ext x Y e N nY nE p' :=
  fun _ hb l => h (hb l)

private theorem logConeNc_algebraMap_mem_ext (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (p : Ideal D) (d : D) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) d ∈ logConeNc_ext x Y e N nY nE p ↔ d ∈ p := by
  classical
  rw [logConeNc_mem_ext]
  constructor
  · intro h
    have := h 0
    rwa [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at this
  · intro hd l
    rw [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs
    · exact hd
    · exact zero_mem _

private theorem logConeNc_ext_isPrime (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (p : Ideal D) [hp : p.IsPrime] :
    (logConeNc_ext x Y e N nY nE p).IsPrime := by
  classical
  refine ⟨fun htop => ?_, fun {b c} hbc => ?_⟩
  · have h1 : algebraMap D (logVertexAlgebra x Y e N nY nE) 1 ∈ logConeNc_ext x Y e N nY nE p := by
      rw [htop]; exact Submodule.mem_top
    rw [logConeNc_algebraMap_mem_ext] at h1
    exact hp.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · by_contra hcon
    push Not at hcon
    obtain ⟨hb, hc⟩ := hcon
    rw [logConeNc_mem_ext] at hb hc
    push Not at hb hc
    set Sb := ((b : Laurent D 1).coeff.support).filter fun l => (b : Laurent D 1).coeff l ∉ p
    set Sc := ((c : Laurent D 1).coeff.support).filter fun l => (c : Laurent D 1).coeff l ∉ p
    have hSb : Sb.Nonempty := by
      obtain ⟨l, hl⟩ := hb
      refine ⟨l, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hl (h0 ▸ zero_mem _), hl⟩⟩
    have hSc : Sc.Nonempty := by
      obtain ⟨l, hl⟩ := hc
      refine ⟨l, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hl (h0 ▸ zero_mem _), hl⟩⟩
    obtain ⟨lb, hlb, hlbmax⟩ := Finset.exists_max_image Sb (fun l => l 0) hSb
    obtain ⟨lc, hlc, hlcmax⟩ := Finset.exists_max_image Sc (fun l => l 0) hSc
    obtain ⟨hlb1, hlb2⟩ := Finset.mem_filter.1 hlb
    obtain ⟨hlc1, hlc2⟩ := Finset.mem_filter.1 hlc
    have hBab : ∀ l ∈ (b : Laurent D 1).coeff.support, lb 0 < l 0 → (b : Laurent D 1).coeff l ∈ p := by
      intro l hl hlt
      by_contra hn
      have := hlbmax l (Finset.mem_filter.2 ⟨hl, hn⟩)
      omega
    have hCab : ∀ l ∈ (c : Laurent D 1).coeff.support, lc 0 < l 0 → (c : Laurent D 1).coeff l ∈ p := by
      intro l hl hlt
      by_contra hn
      have := hlcmax l (Finset.mem_filter.2 ⟨hl, hn⟩)
      omega
    have hbc' := (logConeNc_mem_ext x Y e N nY nE p _).1 hbc (lb + lc)
    rw [Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hbc'
    have hinner := logConeNc_sum_erase_mem hlb1 hbc' (fun l₁ hl₁ hne => by
      rw [Finsupp.sum]
      refine Ideal.sum_mem _ fun l₂ hl₂ => ?_
      split_ifs with h
      · have h0 := congrFun h 0
        simp only [Pi.add_apply] at h0
        rcases lt_trichotomy (l₁ 0) (lb 0) with hlt | heq | hgt
        · exact Ideal.mul_mem_left _ _ (hCab l₂ hl₂ (by omega))
        · exact absurd (logConeNc_fin1_ext heq) hne
        · exact Ideal.mul_mem_right _ _ (hBab l₁ hl₁ hgt)
      · exact zero_mem _)
    rw [Finsupp.sum] at hinner
    have hterm := logConeNc_sum_erase_mem hlc1 hinner (fun l₂ hl₂ hne => by
      split_ifs with h
      · exfalso
        apply hne
        have h0 := congrFun h 0
        simp only [Pi.add_apply] at h0
        exact logConeNc_fin1_ext (by omega)
      · exact zero_mem _)
    rw [if_pos rfl] at hterm
    rcases hp.mem_or_mem hterm with h | h
    · exact hlb2 h
    · exact hlc2 h

private theorem logConeNc_T_nonZeroDivisor (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    logVertexT x Y e N nY nE ∈ nonZeroDivisors (logVertexAlgebra x Y e N nY nE) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  ext l
  have h := congrArg (fun w : logVertexAlgebra x Y e N nY nE => (w : Laurent D 1).coeff (l + Pi.single 0 1)) hz
  simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h
  change ((z : Laurent D 1) * AddMonoidAlgebra.single (Pi.single 0 1) (1 : D)).coeff _ = 0 at h
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, add_neg_cancel_right] at h
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

private theorem logConeNc_T_pow_coe (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (k : ℕ) :
    ((logVertexT x Y e N nY nE ^ k : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (k • Pi.single 0 1) 1 := by
  rw [Subalgebra.coe_pow]
  show (AddMonoidAlgebra.single (Pi.single 0 1) (1 : D)) ^ k = _
  rw [AddMonoidAlgebra.single_pow, one_pow]

theorem logConeNc_minimalPrime_eq (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) {P : Ideal (logVertexAlgebra x Y e N nY nE)}
    (hP : P ∈ minimalPrimes (logVertexAlgebra x Y e N nY nE)) :
    P = logConeNc_ext x Y e N nY nE (P.comap (algebraMap D _)) ∧
      P.comap (algebraMap D (logVertexAlgebra x Y e N nY nE)) ∈ minimalPrimes D := by
  classical
  have hPp : P.IsPrime := hP.1.1
  have hT : logVertexT x Y e N nY nE ∉ P := fun h =>
    Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) h
      (logConeNc_T_nonZeroDivisor x Y e N nY nE)
  set p := P.comap (algebraMap D (logVertexAlgebra x Y e N nY nE)) with hpdef
  have hpp : p.IsPrime := Ideal.comap_isPrime _ _
  have hext : logConeNc_ext x Y e N nY nE p ≤ P := by
    intro b hb
    rw [logConeNc_sum_comp b]
    refine sum_mem fun l _ => ?_
    set K := (-(l 0)).toNat
    set M := (l 0 + K).toNat
    have heq : logConeNc_comp b l * logVertexT x Y e N nY nE ^ K =
        algebraMap D _ ((b : Laurent D 1).coeff l) * logVertexT x Y e N nY nE ^ M := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, logConeNc_T_pow_coe, logConeNc_T_pow_coe,
        logConeNc_comp_coe, Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap,
        Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add]
      congr 1
      funext t
      fin_cases t
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
      simp only [Fin.zero_eta, Fin.isValue, if_true, nsmul_eq_mul, mul_one, K, M]
      omega
    have hmem : logConeNc_comp b l * logVertexT x Y e N nY nE ^ K ∈ P := by
      rw [heq]
      exact P.mul_mem_right _ (hb l)
    rcases hPp.mem_or_mem hmem with h | h
    · exact h
    · exact absurd (hPp.mem_of_pow_mem _ h) hT
  have hextp : (logConeNc_ext x Y e N nY nE p).IsPrime := logConeNc_ext_isPrime x Y e N nY nE p
  have hPeq : P = logConeNc_ext x Y e N nY nE p :=
    le_antisymm (hP.2 ⟨hextp, bot_le⟩ hext) hext
  refine ⟨hPeq, ⟨hpp, bot_le⟩, fun p' hp' hp'p => ?_⟩
  have hp'p' : p'.IsPrime := hp'.1
  have h1 : logConeNc_ext x Y e N nY nE p' ≤ P := hPeq ▸ logConeNc_ext_mono x Y e N nY nE hp'p
  have h2 : P ≤ logConeNc_ext x Y e N nY nE p' :=
    hP.2 ⟨logConeNc_ext_isPrime x Y e N nY nE p', bot_le⟩ h1
  intro d hd
  have : algebraMap D (logVertexAlgebra x Y e N nY nE) d ∈ P := hd
  exact (logConeNc_algebraMap_mem_ext x Y e N nY nE p' d).1 (h2 this)

theorem logConeNc_dim_quotient_ge (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (Q : Ideal (logGr x Y e N nY nE)) (hQ : Q ∈ minimalPrimes (logGr x Y e N nY nE)) :
    ((a + f + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (logGr x Y e N nY nE ⧸ Q) := by
  classical
  have := hS.germ.isNoetherianRing
  have := hS.germ.isAdicComplete
  have hadj : Algebra.FiniteType D (logVertexAlgebra x Y e N nY nE) :=
    Algebra.FiniteType.adjoin_of_finite (((Set.finite_singleton _).union (Set.finite_range _)).union
      (Set.finite_range _) |>.union (Set.finite_range _))
  have : IsNoetherianRing (logVertexAlgebra x Y e N nY nE) :=
    Algebra.FiniteType.isNoetherianRing D _
  have hI : Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) ≤
      maximalIdeal D := by
    rw [Ideal.span_le]
    intro z hz
    rw [SetLike.mem_coe, ← hS.preLift.1]
    refine Ideal.subset_span ?_
    rcases hz with (hz | hz) | ⟨j, -, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hz))
    · exact Or.inl (Or.inl (Or.inr hz))
    · exact Or.inr ⟨j, rfl⟩
  have hQ' : Q.comap (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) ∈
      (Ideal.span {logVertexT x Y e N nY nE}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨Q, hQ, rfl⟩
  set Q' := Q.comap (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) with hQ'def
  have hQ'p : Q'.IsPrime := hQ'.1.1
  have hTQ' : Ideal.span {logVertexT x Y e N nY nE} ≤ Q' := hQ'.1.2
  obtain ⟨P, hPmin, hPQ'⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal _)) (J := Q') bot_le
  have hPmin' : P ∈ minimalPrimes (logVertexAlgebra x Y e N nY nE) := hPmin
  have hPp : P.IsPrime := hPmin.1.1
  obtain ⟨hPeq, hpmin⟩ := logConeNc_minimalPrime_eq x Y e N nY nE hPmin'
  set p := P.comap (algebraMap D (logVertexAlgebra x Y e N nY nE)) with hpdef
  have hpp : p.IsPrime := hpmin.1.1
  obtain ⟨n₀, -, hn₀, hn₀P⟩ := hS.germ.equidimensional
  have hdimp : ringKrullDim (D ⧸ p) = ((a + f + s : ℕ) : WithBot ℕ∞) := by
    rw [hn₀P p hpmin, ← hn₀, hS.preLift.2.1]
  have : Nontrivial (D ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hpp.ne_top
  have : IsLocalRing (D ⧸ p) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hmaxh : (maximalIdeal (D ⧸ p)).height = ((a + f + s : ℕ) : ℕ∞) := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := D ⧸ p)
    rw [hdimp] at h
    exact_mod_cast h
  have : IsDomain (logVertexAlgebra x Y e N nY nE ⧸ P) := Ideal.Quotient.isDomain P
  have hcat : IsCatenaryRing (logVertexAlgebra x Y e N nY nE ⧸ P) := by
    have : Algebra.FiniteType D (logVertexAlgebra x Y e N nY nE ⧸ P) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ D P) (Ideal.Quotient.mkₐ_surjective D P)
    exact completeCatenary_isUniversallyCatenaryRing D _
  have hop : (logConeNc_vertex x Y e N nY nE hI).IsPrime :=
    logConeNc_vertex_isPrime x Y e N nY nE hI
  have hQ'o : Q' ≤ logConeNc_vertex x Y e N nY nE hI :=
    logConeNc_minimal_le_vertex x Y e N nY nE hI hQ'
  have hPo : P ≤ logConeNc_vertex x Y e N nY nE hI := hPQ'.trans hQ'o
  have hQ₀p : (Q'.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPQ')
  have ho₀p : ((logConeNc_vertex x Y e N nY nE hI).map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPo)
  have hQ₀o₀ : Q'.map (Ideal.Quotient.mk P) ≤
      (logConeNc_vertex x Y e N nY nE hI).map (Ideal.Quotient.mk P) := Ideal.map_mono hQ'o

  have hQ₀min : Q'.map (Ideal.Quotient.mk P) ∈
      (Ideal.span {Ideal.Quotient.mk P (logVertexT x Y e N nY nE)}).minimalPrimes := by
    have hspan : Ideal.span {Ideal.Quotient.mk P (logVertexT x Y e N nY nE)} =
        (Ideal.span {logVertexT x Y e N nY nE}).map (Ideal.Quotient.mk P) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hspan, Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact ⟨Q', ⟨⟨hQ'p, sup_le hTQ' hPQ'⟩,
      fun J hJ hJQ => hQ'.2 ⟨hJ.1, le_sup_left.trans hJ.2⟩ hJQ⟩, rfl⟩
  have : (Ideal.span {Ideal.Quotient.mk P (logVertexT x Y e N nY nE)}).IsPrincipal := ⟨⟨_, rfl⟩⟩
  have hQ₀h : (Q'.map (Ideal.Quotient.mk P)).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hQ₀min

  have hPext : ∀ J : Ideal (D ⧸ p),
      P ≤ logConeNc_ext x Y e N nY nE (J.comap (Ideal.Quotient.mk p)) := fun J => by
    rw [hPeq]
    exact logConeNc_ext_mono x Y e N nY nE (fun d hd => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hd]; exact zero_mem _)
  have hFp : ∀ J : PrimeSpectrum (D ⧸ p),
      ((logConeNc_ext x Y e N nY nE (J.asIdeal.comap (Ideal.Quotient.mk p))).map
        (Ideal.Quotient.mk P)).IsPrime := fun J => by
    have : (J.asIdeal.comap (Ideal.Quotient.mk p)).IsPrime := Ideal.comap_isPrime _ _
    have := logConeNc_ext_isPrime x Y e N nY nE (J.asIdeal.comap (Ideal.Quotient.mk p))
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hPext _)
  let F : PrimeSpectrum (D ⧸ p) → PrimeSpectrum (logVertexAlgebra x Y e N nY nE ⧸ P) :=
    fun J => ⟨_, hFp J⟩
  have hFmono : StrictMono F := by
    intro J₁ J₂ hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hlt ⊢
    refine lt_of_le_not_ge (Ideal.map_mono (logConeNc_ext_mono x Y e N nY nE
      (Ideal.comap_mono hlt.le))) fun hge => ?_
    obtain ⟨z, hz2, hz1⟩ := SetLike.exists_of_lt hlt
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h2 : Ideal.Quotient.mk P (algebraMap D (logVertexAlgebra x Y e N nY nE) d) ∈
        (F J₂).asIdeal :=
      (Ideal.mem_quotient_iff_mem (hPext _)).2
        ((logConeNc_algebraMap_mem_ext x Y e N nY nE _ d).2 hz2)
    have h1 := (Ideal.mem_quotient_iff_mem (hPext _)).1 (hge h2)
    exact hz1 ((logConeNc_algebraMap_mem_ext x Y e N nY nE _ d).1 h1)
  have hcm : (maximalIdeal (D ⧸ p)).comap (Ideal.Quotient.mk p) = maximalIdeal D := by
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    exact IsLocalRing.maximalIdeal_comap _
  have hFo : F ⟨maximalIdeal (D ⧸ p), inferInstance⟩ <
      ⟨(logConeNc_vertex x Y e N nY nE hI).map (Ideal.Quotient.mk P), ho₀p⟩ := by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    show (logConeNc_ext x Y e N nY nE ((maximalIdeal (D ⧸ p)).comap (Ideal.Quotient.mk p))).map
      (Ideal.Quotient.mk P) < _
    have hle : logConeNc_ext x Y e N nY nE ((maximalIdeal (D ⧸ p)).comap (Ideal.Quotient.mk p)) ≤
        logConeNc_vertex x Y e N nY nE hI := fun b hb => by
      rw [logConeNc_mem_vertex, ← hcm]
      exact hb 0
    refine lt_of_le_not_ge (Ideal.map_mono hle) fun hge => ?_
    have hT : Ideal.Quotient.mk P (logVertexT x Y e N nY nE) ∈
        (logConeNc_vertex x Y e N nY nE hI).map (Ideal.Quotient.mk P) :=
      Ideal.mem_map_of_mem _ (logConeNc_T_mem_vertex x Y e N nY nE hI)
    have h1 := (Ideal.mem_quotient_iff_mem (hPext _)).1 (hge hT)
    have h2 := h1 (Pi.single 0 1)
    rw [hcm] at h2
    change (AddMonoidAlgebra.single (Pi.single 0 1) (1 : D)).coeff (Pi.single 0 1) ∈ _ at h2
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
    exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 h2)
  have hho : ((a + f + s : ℕ) : ℕ∞) + 1 ≤
      ((logConeNc_vertex x Y e N nY nE hI).map (Ideal.Quotient.mk P)).height := by
    have h1 := Order.height_le_height_apply_of_strictMono F hFmono
      ⟨maximalIdeal (D ⧸ p), inferInstance⟩
    have h2 := Order.height_add_one_le hFo
    rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h1 h2
    rw [← hmaxh]
    exact (add_le_add h1 le_rfl).trans h2

  have key := LargeCharacteristic.Excellent.unmixedAux_height_le_of_isCatenary hcat
    (Q'.map (Ideal.Quotient.mk P)) ((logConeNc_vertex x Y e N nY nE hI).map (Ideal.Quotient.mk P))
    hQ₀o₀
  set H := (((logConeNc_vertex x Y e N nY nE hI).map (Ideal.Quotient.mk P)).map
    (Ideal.Quotient.mk (Q'.map (Ideal.Quotient.mk P)))).height with hHdef
  have hH : ((a + f + s : ℕ) : ℕ∞) ≤ H := by
    have h3 := hho.trans (key.trans (add_le_add hQ₀h le_rfl))
    clear_value H
    induction H using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      have h4 : a + f + s + 1 ≤ 1 + k := by exact_mod_cast h3
      exact_mod_cast (show a + f + s ≤ k by omega)
  have hHp : (((logConeNc_vertex x Y e N nY nE hI).map (Ideal.Quotient.mk P)).map
      (Ideal.Quotient.mk (Q'.map (Ideal.Quotient.mk P)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQ₀o₀)
  have hdim1 : (H : WithBot ℕ∞) ≤
      ringKrullDim ((logVertexAlgebra x Y e N nY nE ⧸ P) ⧸ Q'.map (Ideal.Quotient.mk P)) :=
    Ideal.height_le_ringKrullDim_of_isPrime
  have e1 := ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ')
  have e2 := ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hTQ')
  have hQmap : Q'.map (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) = Q :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q
  rw [hQmap] at e2
  rw [e2, ← e1]
  exact le_trans (by exact_mod_cast hH) hdim1

theorem logConeNc_minimalPrimes_comap (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    ∀ Q ∈ minimalPrimes (logGr x Y e N nY nE), Q.comap (logConeMap x Y e N nY nE) = ⊥ := by
  classical
  intro Q hQ
  by_contra hq
  have := hS.germ.isNoetherianRing
  letI := (logConeMap x Y e N nY nE).toAlgebra
  have hfin : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) := logConeNc_map_finite hS
  have : Algebra.IsIntegral (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) := Algebra.IsIntegral.of_finite _ _
  have hkerp : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := (logConeBase_equiv hS).1
  have : IsDomain (logConeBase x Y e N nY nE) := Ideal.Quotient.isDomain _
  have hdimeq := LargeCharacteristic.dimensionFormula_ringKrullDim_quotient_under
    (R := MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) Q
  have hge := logConeNc_dim_quotient_ge hS Q hQ
  rw [hdimeq] at hge

  have hker := logConeNc_ker_eq x Y e N nY nE hS.N_pos hS.nY_pos
  have hdimA : ringKrullDim (logConeBase x Y e N nY nE) =
      ((f + (Finset.univ.filter fun j => nE j = 0).card : ℕ) : WithBot ℕ∞) := by
    exact (ringKrullDim_eq_of_ringEquiv
      (Ideal.quotEquivOfEq hker : logConeBase x Y e N nY nE ≃+* _)).trans
      (logConeNc_data_centre hS).2.2
  have hcard : Nat.card (LogConeVar a nE) = a + (Finset.univ.filter fun j => 0 < nE j).card := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_subtype]
  have hcs : (Finset.univ.filter fun j => 0 < nE j).card +
      (Finset.univ.filter fun j => nE j = 0).card = s := by
    have hfilt : (Finset.univ.filter fun j => nE j = 0) = Finset.univ.filter fun j => ¬ 0 < nE j :=
      Finset.filter_congr fun j _ => by omega
    rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hdimR : ringKrullDim (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) =
      ((a + f + s : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, hdimA, ENat.card_eq_coe_natCard, hcard]
    norm_cast
    omega
  have hlt := LargeCharacteristic.ringKrullDim_quotient_lt (Q.comap (logConeMap x Y e N nY nE)) hq
    (by rw [hdimR]; exact WithBot.coe_lt_coe.2 (ENat.natCast_lt_top _))
  rw [hdimR] at hlt
  exact lt_irrefl _ (lt_of_le_of_lt hge hlt)

theorem logConeNc_map_injective (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    Function.Injective (logConeMap x Y e N nY nE) := by
  classical
  have hI : Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) ≤
      maximalIdeal D := by
    rw [Ideal.span_le]
    intro z hz
    rw [SetLike.mem_coe, ← hS.preLift.1]
    refine Ideal.subset_span ?_
    rcases hz with (hz | hz) | ⟨j, -, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hz))
    · exact Or.inl (Or.inl (Or.inr hz))
    · exact Or.inr ⟨j, rfl⟩
  have hne : Ideal.span {logVertexT x Y e N nY nE} ≠ ⊤ := fun htop =>
    (logConeNc_vertex_isPrime x Y e N nY nE hI).ne_top
      (top_le_iff.1 (htop ▸ (Ideal.span_le.2 (Set.singleton_subset_iff.2
        (logConeNc_T_mem_vertex x Y e N nY nE hI)))))
  have : Nontrivial (logGr x Y e N nY nE) := Ideal.Quotient.nontrivial_iff.mpr hne
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (logGr x Y e N nY nE)
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (logGr x Y e N nY nE)))
    (J := M) bot_le
  have hQ0 := logConeNc_minimalPrimes_comap hS Q hQ
  rw [RingHom.injective_iff_map_eq_zero]
  intro z hz
  have hzQ : z ∈ Q.comap (logConeMap x Y e N nY nE) := by
    rw [Ideal.mem_comap, hz]
    exact zero_mem _
  rw [hQ0] at hzQ
  exact (Submodule.mem_bot _).1 hzQ

theorem logConeMap_injective (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    Function.Injective (logConeMap x Y e N nY nE) := by
  exact logConeNc_map_injective hS

theorem logConeMap_finite (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    (logConeMap x Y e N nY nE).Finite := by
  exact logConeNc_map_finite hS

theorem logCone_minimalPrimes_comap (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    ∀ Q ∈ minimalPrimes (logGr x Y e N nY nE), Q.comap (logConeMap x Y e N nY nE) = ⊥ := by
  exact logConeNc_minimalPrimes_comap hS

theorem logCone_rank_of_index (hD : IsLogGerm D e p₀ N₀) (hpre : IsLogPreLift (e := e) x Y u)
    (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (j₀ : Fin s) [IsDomain (logConeBase x Y e N nY nE)] :
    (letI := (logConeMap x Y e N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE)) = logMu D e := by
  classical
  have := hD.isNoetherianRing
  have := hD.isReduced
  have hker := logConeNc_ker_eq x Y e N nY nE hN hnY
  have hrad : ∀ i, x i ∈ (Ideal.span (Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})).radical := by
    intro i
    have h := hmem i
    rw [coneRank_append_weights] at h
    refine logConeNc_mem_radical (Fin.append Y e) (Fin.append nY nE) hN h _ fun k hk => ?_
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) k hk
    · rw [Fin.append_left]
      exact Ideal.subset_span (Or.inl ⟨j, rfl⟩)
    · rw [Fin.append_right] at hj ⊢
      exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
  have hrad' : ∀ i, x i ∈ (Ideal.span (Set.range Y ∪
      {z | ∃ j, (0 < nE j ∨ j = j₀) ∧ z = e j})).radical := by
    intro i
    refine Ideal.radical_mono (Ideal.span_mono ?_) (hrad i)
    rintro z (hz | ⟨j, hj, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, Or.inl hj, rfl⟩
  obtain ⟨-, hP, -, hdimP⟩ := logConeNc_centre x Y u e (fun j => 0 < nE j ∨ j = j₀) hpre.1
    hpre.2.1 hrad'
  obtain ⟨-, -, -, hdim0⟩ := logConeNc_centre x Y u e (fun j => 0 < nE j) hpre.1 hpre.2.1 hrad
  have hnot : nE j₀ = 0 → e j₀ ∉ logConeKer x Y e N nY nE := by
    intro h0 hmem0
    rw [hker] at hmem0
    have hPeq : Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, (0 < nE j ∨ j = j₀) ∧ z = e j}) =
        Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro z (hz | ⟨j, hj, rfl⟩)
        · exact Ideal.subset_span (Or.inl hz)
        · rcases hj with hj | rfl
          · exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
          · exact hmem0
      · refine Ideal.span_mono ?_
        rintro z (hz | ⟨j, hj, rfl⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨j, Or.inl hj, rfl⟩
    rw [hPeq, hdim0] at hdimP
    have hcard : (Finset.univ.filter fun j => ¬ 0 < nE j) =
        insert j₀ (Finset.univ.filter fun j => ¬ (0 < nE j ∨ j = j₀)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = j₀
      · subst hj
        simp [h0]
      · simp [hj]
    have hnm : j₀ ∉ (Finset.univ.filter fun j => ¬ (0 < nE j ∨ j = j₀)) := by simp
    rw [hcard, Finset.card_insert_of_notMem hnm] at hdimP
    have := (WithBot.coe_inj.1 hdimP)
    norm_cast at hdimP
    omega
  exact coneRank_rank_of_index hD hpre.1 hpre.2.1 hpre.2.2 hN hnY hmem j₀ hker hP hnot
    (logConeNc_map_finite_of_mem hmem)

theorem logCone_rank (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] :
    (letI := (logConeMap x Y e N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE)) = logMu D e := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    exact coneRank_rank_s0 hS.germ hS.preLift.1 hS.preLift.2.1 hS.preLift.2.2 hS.N_pos hS.nY_pos
      hS.mem (logConeNc_ker_eq x Y e N nY nE hS.N_pos hS.nY_pos)
  · exact logCone_rank_of_index hS.germ hS.preLift hS.N_pos hS.nY_pos hS.mem ⟨0, hs⟩

section ConeLevels

variable {t : ℕ}

private theorem logConeNc2_level_of_nonpos (z : Fin t → D) (ω : Fin t → ℝ) {c : ℝ} (hc : c ≤ 0)
    (h : D) : h ∈ valuativeLevel z ω c := by
  intro v _ h0 r hr _
  exact le_trans (WithTop.coe_le_coe.2 (mul_nonpos_of_nonpos_of_nonneg hc hr)) (by simpa using h0 h)

private theorem logConeNc2_level_mul {z : Fin t → D} {ω : Fin t → ℝ} {c c' : ℝ} {h h' : D}
    (hh : h ∈ valuativeLevel z ω c) (hh' : h' ∈ valuativeLevel z ω c') :
    h * h' ∈ valuativeLevel z ω (c + c') := by
  intro v hv h0 r hr hz
  rw [v.map_mul, add_mul, WithTop.coe_add]
  exact add_le_add (hh v hv h0 r hr hz) (hh' v hv h0 r hr hz)

private theorem logConeNc2_level_anti {z : Fin t → D} {ω : Fin t → ℝ} {c c' : ℝ} (hcc : c ≤ c') :
    valuativeLevel z ω c' ≤ valuativeLevel z ω c := by
  intro h hh v hv h0 r hr hz
  exact le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right hcc hr)) (hh v hv h0 r hr hz)

private theorem logConeNc2_level_gen (z : Fin t → D) (ω : Fin t → ℝ) (i : Fin t) :
    z i ∈ valuativeLevel z ω (ω i) :=
  fun _ _ _ _ _ hz => hz i

private theorem logConeNc2_level_pow {z : Fin t → D} {ω : Fin t → ℝ} {c : ℝ} {h : D}
    (hh : h ∈ valuativeLevel z ω c) (M : ℕ) : h ^ M ∈ valuativeLevel z ω (M * c) := by
  induction M with
  | zero => exact logConeNc2_level_of_nonpos z ω (by simp) _
  | succ M ih =>
    have := logConeNc2_level_mul ih hh
    rw [pow_succ]
    convert this using 2
    push_cast
    ring

private theorem logConeNc2_level_of_pow {z : Fin t → D} {ω : Fin t → ℝ} {c : ℝ} {h : D} {M : ℕ}
    (hM : 0 < M) (hh : h ^ M ∈ valuativeLevel z ω c) : h ∈ valuativeLevel z ω (c / M) := by
  intro v hv h0 r hr hz
  have h1 := hh v hv h0 r hr hz
  rw [v.map_pow] at h1
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hq] at hlt h1
  rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at h1
  have hlt' : q < c / M * r := by exact_mod_cast hlt
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : c / M * r * M = c * r := by field_simp
  nlinarith

private theorem logConeNc2_coeff_mem
    (hx : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    {b : Laurent D 1} (hb : b ∈ logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) :
    b.coeff l ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) (-(l 0 : ℝ)) := by
  induction hb using Algebra.adjoin_induction generalizing l with
  | mem z hz =>
    rcases hz with ((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact logConeNc2_level_of_nonpos _ _ (by simp) _
      · exact zero_mem _
    · dsimp only
      rw [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        simpa using hx i
      · exact zero_mem _
    · dsimp only
      rw [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        have := logConeNc2_level_gen (Fin.append Y e)
          (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) (Fin.castAdd s j)
        simpa [Fin.append_left] using this
      · exact zero_mem _
    · dsimp only
      rw [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        have := logConeNc2_level_gen (Fin.append Y e)
          (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) (Fin.natAdd a j)
        simpa [Fin.append_right] using this
      · exact zero_mem _
  | algebraMap c =>
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · exact logConeNc2_level_of_nonpos _ _ (by subst h; simp) _
    · exact zero_mem _
  | add b b' _ _ hb hb' =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hb l) (hb' l)
  | mul b b' _ _ hb hb' =>
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine Ideal.sum_mem _ fun q _ => ?_
    have := logConeNc2_level_mul (hb q) (hb' (-q + l))
    convert this using 2
    simp only [Pi.add_apply, Pi.neg_apply]
    push_cast
    ring

private theorem logConeNc2_pow_mem_span {L : Type*} [CommRing L] [Algebra D L] {S : Subalgebra D L}
    (t z : S) (y : L) (hy : IsIntegral S y) (hz : (z : L) = t * y) :
    ∃ d : ℕ, z ^ d ∈ Ideal.span {t} := by
  obtain ⟨p, hpm, hp⟩ := hy
  have h1 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap S L) hp (s := t)
  have h2 : algebraMap S L t * y = algebraMap S L z := by
    change (t : L) * y = (z : L)
    rw [hz]
  rw [h2, Polynomial.eval₂_at_apply] at h1
  have h3 : (Polynomial.scaleRoots p t).eval z = 0 :=
    Subtype.val_injective (by simpa using h1)
  refine ⟨p.natDegree, ?_⟩
  rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 1)
    (by rw [Polynomial.natDegree_scaleRoots]; omega), Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hpm.coeff_natDegree,
    one_mul] at h3
  rw [eq_neg_of_add_eq_zero_right h3]
  refine neg_mem (Ideal.sum_mem _ fun i hi => ?_)
  rw [Polynomial.coeff_scaleRoots]
  have hi' : 1 ≤ p.natDegree - i := by
    have := Finset.mem_range.1 hi
    omega
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hi'
  rw [hq, pow_add, pow_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self t)))

private def logConeNc2_equiv : LaurentPolynomial D ≃ₐ[D] Laurent D 1 :=
  AddMonoidAlgebra.domCongr D D (AddEquiv.piUnique fun _ : Fin 1 => ℤ).symm

private theorem logConeNc2_equiv_single (n : ℤ) (c : D) :
    logConeNc2_equiv (AddMonoidAlgebra.single n c : LaurentPolynomial D) =
      Laurent.monomial (fun _ => n) c := by
  rw [logConeNc2_equiv, AddMonoidAlgebra.domCongr_single, Laurent.monomial]
  congr 1

private theorem logConeNc2_rees_le :
    (valuativeReesAlgebra (Fin.append Y e) (Fin.append nY nE)).map
        (logConeNc2_equiv (D := D)).toAlgHom ≤ logVertexAlgebra x Y e N nY nE := by
  rw [valuativeReesAlgebra, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with rfl | ⟨i, rfl⟩
  · have h1 : (logConeNc2_equiv (D := D)).toAlgHom (LaurentPolynomial.T 1) = Laurent.tau 0 := by
      rw [AlgEquiv.coe_toAlgHom, LaurentPolynomial.T, logConeNc2_equiv_single,
        Laurent.tau]
      congr 1
      funext i
      fin_cases i
      simp
    rw [SetLike.mem_coe, h1]
    exact (logVertexT x Y e N nY nE).2
  · induction i using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      rw [← LaurentPolynomial.single_eq_C_mul_T, AlgEquiv.coe_toAlgHom, logConeNc2_equiv_single]
      exact (logVertexY x Y e N nY nE j).2
    | right j =>
      simp only [Fin.append_right]
      rw [← LaurentPolynomial.single_eq_C_mul_T, AlgEquiv.coe_toAlgHom, logConeNc2_equiv_single]
      exact (logVertexE x Y e N nY nE j).2

end ConeLevels

theorem logCone_isNilpotent_iff (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (k : ℕ) (h : D) (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) h) :
    IsNilpotent (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b) ↔
      ∃ r : ℝ, (k : ℝ) < r ∧ h ∈ valuativeLevel (Fin.append Y e)
        (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) r := by
  constructor
  · rintro ⟨n, hn⟩
    have hmem : b ^ (n + 1) ∈ Ideal.span {logVertexT x Y e N nY nE} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, pow_succ, hn, zero_mul]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
    have hcoef := congrArg (fun z : logVertexAlgebra x Y e N nY nE =>
      (z : Laurent D 1).coeff ((n + 1) • fun _ : Fin 1 => -(k : ℤ))) hc
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hb, logVertexT, Laurent.tau,
      Laurent.monomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_mul_single_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one] at hcoef
    have hc' := logConeNc2_coeff_mem hS.mem c.2
      ((n + 1) • (fun _ : Fin 1 => -(k : ℤ)) + -Pi.single 0 1)
    rw [hcoef] at hc'
    refine ⟨(((n + 1) * k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ), ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      push_cast
      nlinarith
    · apply logConeNc2_level_of_pow (Nat.succ_pos n)
      convert hc' using 2
      simp
      ring
  · rintro ⟨r, hkr, hh⟩
    have := hS.germ.isReduced
    have := hS.germ.isNoetherianRing
    have hrk : 0 < r - k := sub_pos.2 hkr
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (r - k))
    have hM1 : 1 ≤ (M : ℝ) * (r - k) := by
      rw [div_lt_iff₀ hrk] at hM
      linarith
    have hω : (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
        fun i => ((Fin.append nY nE i : ℕ) : ℝ) := by
      funext i
      induction i using Fin.addCases <;> simp
    have hlev : h ^ M ∈ valuativeLevel (Fin.append Y e)
        (fun i => ((Fin.append nY nE i : ℕ) : ℝ)) ((M * k + 1 : ℕ) : ℝ) := by
      rw [← hω]
      refine logConeNc2_level_anti ?_ (logConeNc2_level_pow hh M)
      push_cast
      nlinarith
    rw [valuativeLevel_iff_isIntegral] at hlev
    have hint : IsIntegral (logVertexAlgebra x Y e N nY nE)
        (Laurent.monomial (fun _ : Fin 1 => -((M * k + 1 : ℕ) : ℤ)) (h ^ M) : Laurent D 1) := by
      let ρ := (Subalgebra.inclusion (logConeNc2_rees_le (x := x) (Y := Y) (e := e) (N := N)
        (nY := nY) (nE := nE))).comp
        ((logConeNc2_equiv (D := D)).toAlgHom.subalgebraMap
          (valuativeReesAlgebra (Fin.append Y e) (Fin.append nY nE)))
      have := IsIntegral.map_of_comp_eq ρ.toRingHom (logConeNc2_equiv (D := D)).toRingEquiv.toRingHom
        (RingHom.ext fun z => rfl) hlev
      rwa [← LaurentPolynomial.single_eq_C_mul_T, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgEquiv.coe_ringEquiv, logConeNc2_equiv_single] at this
    obtain ⟨d, hd⟩ := logConeNc2_pow_mem_span (logVertexT x Y e N nY nE) (b ^ M) _ hint (by
      rw [SubmonoidClass.coe_pow, hb, logVertexT]
      simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      funext i
      fin_cases i
      simp)
    exact ⟨M * d, by rw [← map_pow, pow_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hd⟩

section ConeSystem

open scoped TensorProduct

private theorem logConeNc2_mvPoly_isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm
  | n + 1 => by
    have := logConeNc2_mvPoly_isIntegrallyClosed (R := R) n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

private theorem logConeNc2_RR_isIntegrallyClosed (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] :
    IsIntegrallyClosed (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) := by
  obtain ⟨-, κ, _, ⟨φ⟩⟩ := logConeBase_equiv hS
  have : IsIntegrallyClosed (MvPowerSeries (Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ) :=
    mvPowerSeries_isIntegrallyClosed _
  have : IsDomain (MvPowerSeries (Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ) :=
    NoZeroDivisors.to_isDomain _
  have : IsIntegrallyClosed (logConeBase x Y e N nY nE) := IsIntegrallyClosed.of_equiv φ.symm
  have := logConeNc2_mvPoly_isIntegrallyClosed (R := logConeBase x Y e N nY nE)
    (Fintype.card (LogConeVar a nE))
  exact IsIntegrallyClosed.of_equiv
    (MvPolynomial.renameEquiv _ (Fintype.equivFin (LogConeVar a nE))).toRingEquiv.symm

private theorem logConeNc2_nilpotent_of_mul (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {r : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)} (hr : r ≠ 0)
    {z : logGr x Y e N nY nE} (hz : logConeMap x Y e N nY nE r * z = 0) : IsNilpotent z := by
  have hz' : z ∈ (⊥ : Ideal (logGr x Y e N nY nE)).radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    have hQp : Q.IsPrime := hQ.1.1
    have hcomap := logCone_minimalPrimes_comap hS Q hQ
    have hrQ : logConeMap x Y e N nY nE r ∉ Q := fun h => hr (by
      have h' : r ∈ Ideal.comap (logConeMap x Y e N nY nE) Q := h
      rwa [hcomap, Ideal.mem_bot] at h')
    exact (hQp.mem_or_mem (by rw [hz]; exact Q.zero_mem)).resolve_left hrQ
  exact mem_nilradical.1 hz'

private theorem logConeNc2_exists_smul_eq_zero {R E : Type*} [CommRing R] [IsDomain R] [CommRing E]
    [Algebra R E] [Module.Finite R E] (z : E) (P : Polynomial R)
    (hP : P.map (algebraMap R (FractionRing R)) = genericCharpoly R E z) :
    ∃ r : R, r ≠ 0 ∧ r • Polynomial.aeval z P = 0 := by
  have h1 : (Algebra.TensorProduct.includeRight : E →ₐ[R] FractionRing R ⊗[R] E)
      (Polynomial.aeval z P) = 0 := by
    rw [← Polynomial.aeval_algHom_apply]
    have h2 := aeval_genericCharpoly (R := R) (E := E) z
    rw [← hP, Polynomial.aeval_map_algebraMap] at h2
    exact h2
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors R)
    (f := TensorProduct.mk R (FractionRing R) E 1) (x₁ := Polynomial.aeval z P) (x₂ := 0)
    (by rw [map_zero]; exact h1)
  rw [smul_zero] at hc
  exact ⟨c, nonZeroDivisors.ne_zero c.2, hc⟩

private theorem logConeNc2_charpoly_of_isNilpotent {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [Algebra R E] [Module.Finite R E] (z : E) (hz : IsNilpotent z) :
    genericCharpoly R E z = Polynomial.X ^ genericRank R E := by
  have h3 : IsNilpotent (Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E)
      ((1 : FractionRing R) ⊗ₜ[R] z)) :=
    (hz.map (Algebra.TensorProduct.includeRight : E →ₐ[R] FractionRing R ⊗[R] E)).map _
  exact IsNilpotent.charpoly_eq_X_pow_finrank h3

private theorem logConeNc2_system_core (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] :
    ∃ F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m),
      IsLogConeSystem x Y e N nY nE F ∧
      (∀ i, IsNilpotent ((F.f i).eval₂ (logConeMap x Y e N nY nE) (logConeX x Y e N nY nE i))) ∧
      ∀ i, (F.f i = Polynomial.X ^ F.deg ↔ ∃ N' : ℝ, (N : ℝ) < N' ∧ x i ∈ valuativeLevel
        (Fin.append Y e) (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N') := by
  classical
  let _ := (logConeMap x Y e N nY nE).toAlgebra
  let _ : Module (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) :=
    Algebra.toModule
  have hfin : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) := logConeMap_finite hS
  have hic : IsIntegrallyClosed (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) := logConeNc2_RR_isIntegrallyClosed hS
  have hinj := logConeMap_injective hS
  have hchar : ∀ z, logConeCharpoly x Y e N nY nE z = genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) z :=
    fun z => by rw [logConeCharpoly, dif_pos hfin]
  choose P hP using fun i => exists_genericCharpoly_eq_map (R := (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))) (E := logGr x Y e N nY nE)
    (logConeX x Y e N nY nE i)
  have hmapinj : Function.Injective (algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))) :=
    IsFractionRing.injective (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))
  have hdeg : ∀ i, (P i).natDegree = genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) := fun i => by
    rw [← Polynomial.natDegree_map_eq_of_injective hmapinj, hP i, genericCharpoly_natDegree]
  have hmonic : ∀ i, (P i).Monic := fun i => by
    have h1 := genericCharpoly_monic (R := (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))) (logConeX x Y e N nY nE i)
    rw [← hP i] at h1
    exact Polynomial.monic_of_injective hmapinj h1
  have hpos : 0 < genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) := by
    rcases Nat.eq_zero_or_pos (genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE)) with h0 | h0
    · exfalso
      obtain ⟨r, hr, hr'⟩ := (genericRank_eq_zero_iff (R := (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))
        (E := logGr x Y e N nY nE)).1 h0
      have h1 := hr' 1
      rw [Algebra.smul_def, mul_one] at h1
      have h2 : logConeMap x Y e N nY nE r = logConeMap x Y e N nY nE 0 := by
        rw [map_zero]
        exact h1
      exact hr (hinj h2)
    · exact h0
  have hnil : ∀ i, IsNilpotent ((P i).eval₂ (logConeMap x Y e N nY nE)
      (logConeX x Y e N nY nE i)) := by
    intro i
    obtain ⟨r, hr, hz⟩ := logConeNc2_exists_smul_eq_zero (logConeX x Y e N nY nE i) (P i) (hP i)
    rw [Algebra.smul_def] at hz
    exact logConeNc2_nilpotent_of_mul hS hr hz
  refine ⟨⟨genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE), P, hmonic, hdeg, hpos⟩,
    ⟨rfl, fun i => by rw [hP i, hchar]⟩, hnil, fun i => ⟨fun hX => ?_, fun hlev => ?_⟩⟩
  · have h1 := hnil i
    simp only at hX
    rw [hX, Polynomial.eval₂_X_pow] at h1
    have h2 : IsNilpotent (logConeX x Y e N nY nE i) := IsNilpotent.of_pow h1
    exact (logCone_isNilpotent_iff hS N (x i) (logVertexX x Y e N nY nE i) rfl).1 h2
  · have h2 : IsNilpotent (logConeX x Y e N nY nE i) :=
      (logCone_isNilpotent_iff hS N (x i) (logVertexX x Y e N nY nE i) rfl).2 hlev
    have h4 := logConeNc2_charpoly_of_isNilpotent (R := (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))) _ h2
    apply Polynomial.map_injective _ hmapinj
    simp only
    rw [hP i, Polynomial.map_pow, Polynomial.map_X]
    exact h4

end ConeSystem

section ConeTwist

private def logConeNc2_twistChar (t : Dˣ) : Multiplicative (Fin 1 → ℤ) →* Laurent D 1 where
  toFun l := AddMonoidAlgebra.single (Multiplicative.toAdd l)
    (((t ^ (Multiplicative.toAdd l 0)) : Dˣ) : D)
  map_one' := by
    simp only [toAdd_one, Pi.zero_apply, zpow_zero, Units.val_one]
    rfl
  map_mul' l l' := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul,
      AddMonoidAlgebra.single_mul_single]

private def logConeNc2_twist (t : Dˣ) : Laurent D 1 →ₐ[D] Laurent D 1 :=
  AddMonoidAlgebra.lift D (Laurent D 1) (Fin 1 → ℤ) (logConeNc2_twistChar t)

private theorem logConeNc2_twist_single (t : Dˣ) (l : Fin 1 → ℤ) (c : D) :
    logConeNc2_twist t (AddMonoidAlgebra.single l c) =
      AddMonoidAlgebra.single l (c * ((t ^ (l 0) : Dˣ) : D)) := by
  rw [logConeNc2_twist, AddMonoidAlgebra.lift_single]
  simp [logConeNc2_twistChar]

private theorem logConeNc2_twist_comp (t t' : Dˣ) :
    (logConeNc2_twist t).comp (logConeNc2_twist t') = logConeNc2_twist (t * t') := by
  apply AddMonoidAlgebra.algHom_ext
  · intro l
    simp only [AlgHom.comp_apply, logConeNc2_twist_single, one_mul, mul_zpow, Units.val_mul]
    ring_nf
  · exact Subsingleton.elim _ _

private theorem logConeNc2_twist_one : logConeNc2_twist (1 : Dˣ) = AlgHom.id D (Laurent D 1) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro l
    simp [logConeNc2_twist_single]
  · exact Subsingleton.elim _ _

private theorem logConeNc2_single_mul_unit (l : Fin 1 → ℤ) (c v : D) :
    (AddMonoidAlgebra.single l (c * v) : Laurent D 1) =
      algebraMap D (Laurent D 1) v * AddMonoidAlgebra.single l c := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
    zero_add, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]

private theorem logConeNc2_twist_le (t : Dˣ) :
    (logVertexAlgebra x Y e N nY nE).map (logConeNc2_twist t) ≤ logVertexAlgebra x Y e N nY nE := by
  rw [logVertexAlgebra, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  have key : ∀ (l : Fin 1 → ℤ) (c : D),
      (AddMonoidAlgebra.single l c : Laurent D 1) ∈ logVertexAlgebra x Y e N nY nE →
      logConeNc2_twist t (AddMonoidAlgebra.single l c) ∈ logVertexAlgebra x Y e N nY nE :=
    fun l c h => by
      rw [logConeNc2_twist_single, logConeNc2_single_mul_unit]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) h
  rcases hz with ((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    exact key _ _ (logVertexT x Y e N nY nE).2
  · exact key _ _ (logVertexX x Y e N nY nE i).2
  · exact key _ _ (logVertexY x Y e N nY nE j).2
  · exact key _ _ (logVertexE x Y e N nY nE j).2

private def logConeNc2_twistBB (t : Dˣ) :
    logVertexAlgebra x Y e N nY nE →ₐ[D] logVertexAlgebra x Y e N nY nE :=
  ((logConeNc2_twist t).comp (logVertexAlgebra x Y e N nY nE).val).codRestrict _
    (fun z => logConeNc2_twist_le t (Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩))

private theorem logConeNc2_twistBB_coe (t : Dˣ) (z : logVertexAlgebra x Y e N nY nE) :
    (logConeNc2_twistBB t z : Laurent D 1) = logConeNc2_twist t z :=
  rfl

private def logConeNc2_twistEquiv (t : Dˣ) :
    logVertexAlgebra x Y e N nY nE ≃ₐ[D] logVertexAlgebra x Y e N nY nE :=
  AlgEquiv.ofAlgHom (logConeNc2_twistBB t) (logConeNc2_twistBB t⁻¹)
    (AlgHom.ext fun z => Subtype.ext (by
      change logConeNc2_twist t (logConeNc2_twist t⁻¹ z) = z
      rw [← AlgHom.comp_apply, logConeNc2_twist_comp, mul_inv_cancel, logConeNc2_twist_one]
      rfl))
    (AlgHom.ext fun z => Subtype.ext (by
      change logConeNc2_twist t⁻¹ (logConeNc2_twist t z) = z
      rw [← AlgHom.comp_apply, logConeNc2_twist_comp, inv_mul_cancel, logConeNc2_twist_one]
      rfl))

private theorem logConeNc2_twistEquiv_coe (t : Dˣ) (z : logVertexAlgebra x Y e N nY nE) :
    (logConeNc2_twistEquiv t z : Laurent D 1) = logConeNc2_twist t z :=
  rfl

private theorem logConeNc2_twistEquiv_T (t : Dˣ) :
    logConeNc2_twistEquiv t (logVertexT x Y e N nY nE) =
      algebraMap D _ (t : D) * logVertexT x Y e N nY nE := by
  apply Subtype.ext
  rw [logConeNc2_twistEquiv_coe, MulMemClass.coe_mul, Subalgebra.coe_algebraMap]
  show logConeNc2_twist t (AddMonoidAlgebra.single (Pi.single 0 1) 1) =
    algebraMap D (Laurent D 1) (t : D) * AddMonoidAlgebra.single (Pi.single 0 1) 1
  rw [logConeNc2_twist_single, ← logConeNc2_single_mul_unit]
  simp

private def logConeNc2_twistRE (t : Dˣ) :
    logVertexAlgebra x Y e N nY nE ≃+* logVertexAlgebra x Y e N nY nE :=
  (logConeNc2_twistEquiv t).toRingEquiv

private theorem logConeNc2_twistRE_apply (t : Dˣ) (z : logVertexAlgebra x Y e N nY nE) :
    logConeNc2_twistRE t z = logConeNc2_twistEquiv t z :=
  rfl

private theorem logConeNc2_twist_span (t : Dˣ) :
    Ideal.span {logVertexT x Y e N nY nE} = (Ideal.span {logVertexT x Y e N nY nE}).map
      (logConeNc2_twistRE (x := x) (Y := Y) (e := e) (N := N) (nY := nY) (nE := nE) t).toRingHom := by
  rw [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    logConeNc2_twistRE_apply, logConeNc2_twistEquiv_T,
    Ideal.span_singleton_mul_left_unit ((t.isUnit).map (algebraMap D _))]

private def logConeNc2_twistGr (t : Dˣ) : logGr x Y e N nY nE ≃+* logGr x Y e N nY nE :=
  Ideal.quotientEquiv _ _ (logConeNc2_twistRE t) (logConeNc2_twist_span t)

private theorem logConeNc2_twistGr_mk (t : Dˣ) (z : logVertexAlgebra x Y e N nY nE) :
    logConeNc2_twistGr t (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (logConeNc2_twistEquiv t z) :=
  rfl

end ConeTwist

section ConeTwistPoly

private def logConeNc2_deg (nY : Fin a → ℕ) (nE : Fin s → ℕ) : LogConeVar a nE → ℕ
  | Sum.inl j => nY j
  | Sum.inr j => nE j.1

private def logConeNc2_sigma (t : Dˣ) :
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →ₐ[logConeBase x Y e N nY nE]
      MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) :=
  MvPolynomial.aeval fun v => MvPolynomial.C (Ideal.Quotient.mk _
    ((t ^ (-(logConeNc2_deg nY nE v : ℤ)) : Dˣ) : D)) * MvPolynomial.X v

private theorem logConeNc2_twistEquiv_single (t : Dˣ) (z : logVertexAlgebra x Y e N nY nE)
    (l : Fin 1 → ℤ) (c : D) (hz : (z : Laurent D 1) = AddMonoidAlgebra.single l c) :
    logConeNc2_twistEquiv t z = algebraMap D _ ((t ^ (l 0) : Dˣ) : D) * z := by
  apply Subtype.ext
  rw [logConeNc2_twistEquiv_coe, MulMemClass.coe_mul, Subalgebra.coe_algebraMap, hz,
    logConeNc2_twist_single, logConeNc2_single_mul_unit]

private theorem logConeNc2_map_C (d : D) :
    logConeMap x Y e N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d)) =
      Ideal.Quotient.mk _ (algebraMap D (logVertexAlgebra x Y e N nY nE) d) := by
  simp only [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]
  rfl

private theorem logConeNc2_map_X (v : LogConeVar a nE) :
    logConeMap x Y e N nY nE (MvPolynomial.X v) = logConeGen x Y e N nY nE v := by
  simp only [logConeMap, MvPolynomial.eval₂Hom_X']

private theorem logConeNc2_twist_compat (t : Dˣ)
    (r : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :
    logConeNc2_twistGr t (logConeMap x Y e N nY nE r) =
      logConeMap x Y e N nY nE (logConeNc2_sigma t r) := by
  have key : (logConeNc2_twistGr (x := x) (Y := Y) (e := e) (N := N) (nY := nY) (nE := nE)
      t : logGr x Y e N nY nE →+* logGr x Y e N nY nE).comp (logConeMap x Y e N nY nE) =
      (logConeMap x Y e N nY nE).comp (logConeNc2_sigma (x := x) (Y := Y) (e := e) (N := N)
        (nY := nY) (nE := nE) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
        logConeNc2_sigma, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        logConeNc2_map_C, logConeNc2_twistGr_mk, AlgEquiv.commutes]
    · intro v
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
        logConeNc2_sigma, MvPolynomial.aeval_X, map_mul, logConeNc2_map_C,
        logConeNc2_map_X]
      cases v with
      | inl j =>
        simp only [logConeGen, logConeNc2_twistGr_mk, logConeNc2_deg]
        rw [logConeNc2_twistEquiv_single t _ (fun _ => -(nY j : ℤ)) (Y j) rfl, map_mul]
      | inr j =>
        simp only [logConeGen, logConeNc2_twistGr_mk, logConeNc2_deg]
        rw [logConeNc2_twistEquiv_single t _ (fun _ => -(nE j.1 : ℤ)) (e j.1) rfl, map_mul]
  exact congrArg (fun φ => φ r) key

end ConeTwistPoly

section ConeCharpolyScale

open Polynomial in
private theorem logConeNc2_coeff_comp_C_mul_X {K : Type*} [CommRing K] (p : K[X]) (s : K) (k : ℕ) :
    (p.comp (C s * X)).coeff k = s ^ k * p.coeff k := by
  classical
  rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  have hterm : ∀ n, (C (p.coeff n) * (C s * X) ^ n).coeff k =
      if k = n then s ^ n * p.coeff n else 0 := fun n => by
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, mul_comm]
  simp only [hterm]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, mul_zero]

open Polynomial in
private theorem logConeNc2_matrix_charpoly_smul {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] (M : Matrix ι ι K) (s : K) :
    (s • M).charpoly.comp (C s * X) = C s ^ Fintype.card ι * M.charpoly := by
  have h : (compRingHom (C s * X)).mapMatrix (s • M).charmatrix = C s • M.charmatrix := by
    refine Matrix.ext fun i j => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      coe_compRingHom_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
        sub_comp, X_comp, C_comp, C_mul]
      ring
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij,
        Matrix.smul_apply, smul_eq_mul, neg_comp, C_comp, C_mul]
      ring
  rw [Matrix.charpoly, Matrix.charpoly, ← coe_compRingHom_apply, RingHom.map_det, h,
    Matrix.det_smul]

open Polynomial in

private theorem logConeNc2_charpoly_smul_coeff {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] (φ : Module.End K M) {s : K} (hs : s ≠ 0) (k : ℕ)
    (hk : k ≤ Module.finrank K M) :
    (s • φ).charpoly.coeff k = s ^ (Module.finrank K M - k) * φ.charpoly.coeff k := by
  classical
  let b := Module.Free.chooseBasis K M
  have h1 := logConeNc2_matrix_charpoly_smul (LinearMap.toMatrix b b φ) s
  rw [← map_smul, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix,
    ← Module.finrank_eq_card_chooseBasisIndex] at h1
  have h2 := congrArg (fun p => p.coeff k) h1
  simp only [logConeNc2_coeff_comp_C_mul_X, ← C_pow, coeff_C_mul] at h2
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have e : s ^ Module.finrank K M = s ^ k * s ^ (Module.finrank K M - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [e, mul_assoc] at h2
  exact mul_left_cancel₀ hsk h2

end ConeCharpolyScale

section ConeCharpolyTwist

open scoped TensorProduct

private theorem logConeNc2_genericCharpoly_smul_coeff {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [Algebra R E] [Module.Finite R E] {r : R} (hr : r ≠ 0) (z : E) (k : ℕ)
    (hk : k ≤ genericRank R E) :
    (genericCharpoly R E (algebraMap R E r * z)).coeff k =
      (algebraMap R (FractionRing R) r) ^ (genericRank R E - k) * (genericCharpoly R E z).coeff k := by
  have hs : algebraMap R (FractionRing R) r ≠ 0 := fun h =>
    hr (IsFractionRing.injective R (FractionRing R) (by rw [h, map_zero]))
  have e : (1 : FractionRing R) ⊗ₜ[R] (algebraMap R E r * z) =
      algebraMap R (FractionRing R) r • ((1 : FractionRing R) ⊗ₜ[R] z) := by
    rw [← Algebra.smul_def, TensorProduct.tmul_smul, algebraMap_smul]
  unfold genericCharpoly
  rw [e, map_smul]
  exact logConeNc2_charpoly_smul_coeff _ hs k hk

private theorem logConeNc2_charpoly_transport {R R' E E' : Type*} [CommRing R] [CommRing R']
    [CommRing E] [CommRing E'] [IsDomain R] [IsDomain R'] [iRR' : Algebra R R'] [iRE : Algebra R E]
    [iR'E' : Algebra R' E'] [iRE' : Algebra R E'] [iT : IsScalarTower R R' E']
    (h : Function.Bijective (algebraMap R R')) (β : E ≃ₐ[R] E') [Module.Finite R E]
    [Module.Finite R' E'] (z : E) :
    genericCharpoly R' E' (β z) = (genericCharpoly R E z).map (ClassDDTransport.fracMap h.1) :=
  ClassDDTransport.genericCharpoly_eq_of_bijective h β z

private theorem logConeNc2_sigma_comp (t t' : Dˣ)
    (r : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :
    logConeNc2_sigma t (logConeNc2_sigma t' r) = logConeNc2_sigma (t * t') r := by
  have key : (logConeNc2_sigma (x := x) (Y := Y) (e := e) (N := N) (nY := nY) (nE := nE) t).comp
      (logConeNc2_sigma t') = logConeNc2_sigma (t * t') := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply]
    simp only [logConeNc2_sigma, MvPolynomial.aeval_X]
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
      ← mul_assoc, ← MvPolynomial.C_mul, ← map_mul, ← Units.val_mul, ← mul_zpow, mul_comm t' t]
  exact congrArg (fun φ => φ r) key

private theorem logConeNc2_sigma_one
    (r : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :
    logConeNc2_sigma 1 r = r := by
  have key : logConeNc2_sigma (x := x) (Y := Y) (e := e) (N := N) (nY := nY) (nE := nE) 1 =
      AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [logConeNc2_sigma]
  rw [key]
  rfl

private theorem logConeNc2_sigma_bijective (t : Dˣ) :
    Function.Bijective (logConeNc2_sigma (x := x) (Y := Y) (e := e) (N := N) (nY := nY)
      (nE := nE) t) := by
  refine ⟨fun r r' h => ?_, fun r => ⟨logConeNc2_sigma t⁻¹ r, ?_⟩⟩
  · have := congrArg (logConeNc2_sigma t⁻¹) h
    rwa [logConeNc2_sigma_comp, logConeNc2_sigma_comp, inv_mul_cancel, logConeNc2_sigma_one,
      logConeNc2_sigma_one] at this
  · rw [logConeNc2_sigma_comp, mul_inv_cancel, logConeNc2_sigma_one]

end ConeCharpolyTwist

section ConeCharpolySemilinear

private theorem logConeNc2_fracMap_comp {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R'] [iRR' : Algebra R R'] (h : Function.Injective (algebraMap R R')) :
    (ClassDDTransport.fracMap h).comp (algebraMap R (FractionRing R)) =
      (algebraMap R' (FractionRing R')).comp (algebraMap R R') :=
  RingHom.ext (ClassDDTransport.fracMap_algebraMap h)

private theorem logConeNc2_charpoly_semilinear {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [Algebra R E] [Module.Finite R E] (σ : R →+* R) (hσ : Function.Bijective σ)
    (θ : E ≃+* E) (hθ : ∀ r, θ (algebraMap R E r) = algebraMap R E (σ r)) (z : E)
    (P : Polynomial R) (hP : P.map (algebraMap R (FractionRing R)) = genericCharpoly R E z) :
    genericCharpoly R E (θ z) = (P.map σ).map (algebraMap R (FractionRing R)) := by
  have hT := logConeNc2_charpoly_transport (R := R) (R' := R) (E := E) (E' := E)
    (iRR' := σ.toAlgebra) (iRE' := ((algebraMap R E).comp σ).toAlgebra)
    (iT := @IsScalarTower.of_algebraMap_eq R R E _ _ _ σ.toAlgebra _
      ((algebraMap R E).comp σ).toAlgebra (fun _ => rfl)) hσ
    (@AlgEquiv.ofRingEquiv R E E _ _ _ _ ((algebraMap R E).comp σ).toAlgebra θ hθ) z
  have hcomp := logConeNc2_fracMap_comp (R := R) (R' := R) (iRR' := σ.toAlgebra) hσ.1
  change genericCharpoly R E (θ z) = _ at hT
  rw [hT, ← hP, Polynomial.map_map, hcomp, ← Polynomial.map_map]
  rfl

end ConeCharpolySemilinear

section ConeHomogeneous

private theorem logConeNc2_sigma_C_eq (t : Dˣ) (n : ℕ) :
    (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
      ((t ^ (-(n : ℤ)) : Dˣ) : D)) =
      (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) ((t⁻¹ : Dˣ) : D)) ^ n := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg]

private theorem logConeNc2_sigma_monomial (t : Dˣ) (u : LogConeVar a nE →₀ ℕ)
    (c : logConeBase x Y e N nY nE) :
    logConeNc2_sigma t (MvPolynomial.monomial u c) = MvPolynomial.monomial u
      ((Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) ((t⁻¹ : Dˣ) : D)) ^
        (u.sum fun v k => k * logConeNc2_deg nY nE v) * c) := by
  rw [logConeNc2_sigma, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have h1 : (u.prod fun v k => (MvPolynomial.C (Ideal.Quotient.mk
      (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        ((t ^ (-(logConeNc2_deg nY nE v : ℤ)) : Dˣ) : D)) * MvPolynomial.X v) ^ k :
        MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) =
      MvPolynomial.C ((Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        ((t⁻¹ : Dˣ) : D)) ^ (u.sum fun v k => k * logConeNc2_deg nY nE v)) *
        (u.prod fun v k => MvPolynomial.X v ^ k) := by
    simp only [mul_pow, logConeNc2_sigma_C_eq, ← map_pow]
    rw [Finsupp.prod_mul, ← map_finsuppProd]
    congr 2
    rw [Finsupp.prod, Finsupp.sum]
    simp only [← pow_mul]
    rw [← map_prod, Finset.prod_pow_eq_pow_sum]
    congr 2
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h1, ← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.monomial_eq, mul_comm]

private theorem logConeNc2_sigma_coeff (t : Dˣ)
    (p : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (b : LogConeVar a nE →₀ ℕ) :
    (logConeNc2_sigma t p).coeff b =
      (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) ((t⁻¹ : Dˣ) : D)) ^
        (b.sum fun v k => k * logConeNc2_deg nY nE v) * p.coeff b := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [logConeNc2_sigma_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      rfl
    · rw [mul_zero]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, hp, hq, mul_add]

private theorem logConeNc2_exists_unit (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] {n : ℕ} (hn : 0 < n) :
    ∃ t : Dˣ, (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
      ((t⁻¹ : Dˣ) : D)) ^ n ≠ 1 := by
  classical
  have := hS.germ.infinite_residueField
  obtain ⟨ρ, hρ⟩ := Infinite.exists_notMem_finset
    (insert 0 (Polynomial.nthRoots n (1 : ResidueField D)).toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn] at hρ
  obtain ⟨d, hd⟩ := IsLocalRing.residue_surjective ρ
  have hu : IsUnit d := (IsLocalRing.residue_ne_zero_iff_isUnit d).1 (by rw [hd]; exact hρ.1)
  refine ⟨hu.unit⁻¹, fun h => hρ.2 ?_⟩
  have hker : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≤ maximalIdeal D := by
    refine IsLocalRing.le_maximalIdeal fun htop => ?_
    have h1 : (1 : logConeBase x Y e N nY nE) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (htop ▸ Submodule.mem_top)
    exact one_ne_zero h1
  let φ : logConeBase x Y e N nY nE →+* ResidueField D :=
    Ideal.Quotient.lift _ (IsLocalRing.residue D) fun z hz =>
      (IsLocalRing.residue_eq_zero_iff z).2 (hker hz)
  have h2 := congrArg φ h
  rw [map_pow, map_one, inv_inv] at h2
  rw [← hd]
  exact h2

end ConeHomogeneous

section ConeHomogeneousMain

private theorem logConeNc2_final_eq {R : Type*} [CommRing R] [IsDomain R] {a b c : R} {n n' : ℕ}
    {X X' Y Z : FractionRing R} (hX : X = X')
    (hA : X' = algebraMap R (FractionRing R) c ^ n' * Y) (hn : n' = n)
    (hB : Y = algebraMap R (FractionRing R) b) (h1 : X = Z)
    (h3 : Z = algebraMap R (FractionRing R) a) : a = c ^ n * b := by
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_mul, map_pow, ← hB, ← hn, ← hA, ← hX, h1, h3]

private theorem logConeNc2_system_coeff (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) (t : Dˣ) (i : Fin m) (k : ℕ) (hk : k ≤ F.deg) :
    logConeNc2_sigma t ((F.f i).coeff k) =
      MvPolynomial.C ((Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        ((t⁻¹ : Dˣ) : D)) ^ N) ^ (F.deg - k) * (F.f i).coeff k := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  letI : Module (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (logGr x Y e N nY nE) := Algebra.toModule
  haveI hfin : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (logGr x Y e N nY nE) := logConeMap_finite hS
  have hP : (F.f i).map (algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))) =
      genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) (logConeX x Y e N nY nE i) := by
    rw [hF.map_eq i, logConeCharpoly, dif_pos hfin]
  have hσb : Function.Bijective (logConeNc2_sigma (x := x) (Y := Y) (e := e) (N := N)
      (nY := nY) (nE := nE) t).toRingHom := logConeNc2_sigma_bijective t
  have hθ : ∀ r, logConeNc2_twistGr t (algebraMap (MvPolynomial (LogConeVar a nE)
      (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) r) =
      algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) ((logConeNc2_sigma t).toRingHom r) :=
    fun r => logConeNc2_twist_compat t r
  have hsem := logConeNc2_charpoly_semilinear
    (R := MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (E := logGr x Y e N nY nE)
    _ hσb (logConeNc2_twistGr t) hθ _ _ hP
  have hθz : logConeNc2_twistGr t (logConeX x Y e N nY nE i) =
      algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) (MvPolynomial.C ((Ideal.Quotient.mk
          (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) ((t⁻¹ : Dˣ) : D)) ^ N)) *
        logConeX x Y e N nY nE i := by
    change logConeNc2_twistGr t (Ideal.Quotient.mk _ (logVertexX x Y e N nY nE i)) =
      logConeMap x Y e N nY nE _ * Ideal.Quotient.mk _ (logVertexX x Y e N nY nE i)
    rw [logConeNc2_twistGr_mk, logConeNc2_twistEquiv_single t _ (fun _ => -(N : ℤ)) (x i) rfl,
      map_mul, ← logConeNc2_sigma_C_eq, logConeNc2_map_C]
  have hunit : IsUnit ((Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
      ((t⁻¹ : Dˣ) : D)) ^ N) := (((t⁻¹).isUnit).map _).pow N
  have hc0 : MvPolynomial.C ((Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
      ((t⁻¹ : Dˣ) : D)) ^ N) ≠
      (0 : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact hunit.ne_zero
  have hrk : F.deg = genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) := hF.deg_eq
  have h1 := congrArg (fun q => q.coeff k) hsem
  have hk' : k ≤ genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) := by
    rw [← hrk]
    exact hk
  have hX := congrArg (fun w => (genericCharpoly
    (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) w).coeff k)
    hθz
  have hA := logConeNc2_genericCharpoly_smul_coeff
    (R := MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (E := logGr x Y e N nY nE) hc0 (logConeX x Y e N nY nE i) k hk'
  have hB : (genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) (logConeX x Y e N nY nE i)).coeff k =
      algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))
        ((F.f i).coeff k) := by
    rw [← hP]
    exact Polynomial.coeff_map _ _
  have h3 := (Polynomial.coeff_map _ _).trans (congrArg
    (algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))))
    (Polynomial.coeff_map (p := F.f i) (logConeNc2_sigma t).toRingHom k))
  exact logConeNc2_final_eq hX hA (by rw [Nat.sub_eq_iff_eq_add] <;> omega) hB h1 h3

private theorem logConeNc2_homogeneous (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) (i : Fin m) (l : ℕ) (b : LogConeVar a nE →₀ ℕ)
    (hl : l ≤ F.deg) (hb : b ∈ ((F.f i).coeff (F.deg - l)).support) :
    ∑ j, b (Sum.inl j) * nY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 =
      l * N := by
  classical
  have hW : (b.sum fun v k => k * logConeNc2_deg nY nE v) =
      ∑ j, b (Sum.inl j) * nY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
    rfl
  rw [← hW]
  by_contra hne
  set W := b.sum fun v k => k * logConeNc2_deg nY nE v with hWdef
  have hpos : 0 < (if l * N ≤ W then W - l * N else l * N - W) := by
    split_ifs <;> omega
  obtain ⟨t, ht⟩ := logConeNc2_exists_unit hS hpos
  have h1 := congrArg (fun p => MvPolynomial.coeff b p)
    (logConeNc2_system_coeff hS hF t i (F.deg - l) (Nat.sub_le _ _))
  rw [logConeNc2_sigma_coeff, ← MvPolynomial.C_pow, MvPolynomial.coeff_C_mul,
    Nat.sub_sub_self hl, ← pow_mul, ← hWdef] at h1
  have hcoef : MvPolynomial.coeff b ((F.f i).coeff (F.deg - l)) ≠ 0 :=
    MvPolynomial.mem_support_iff.1 hb
  have h2 := mul_right_cancel₀ hcoef h1
  set τ := (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
    ((t⁻¹ : Dˣ) : D)) with hτ
  have hτu : IsUnit τ := ((t⁻¹).isUnit).map _
  apply ht
  split_ifs with hle
  · have h3 : τ ^ (l * N) * τ ^ (W - l * N) = τ ^ (l * N) * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, mul_comm l N]
      exact h2
    exact (hτu.pow _).mul_left_cancel h3
  · have h3 : τ ^ W * τ ^ (l * N - W) = τ ^ W * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega), mul_one, mul_comm l N]
      exact h2.symm
    exact (hτu.pow _).mul_left_cancel h3

end ConeHomogeneousMain

theorem logCone_exists_system (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] :
    ∃ F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m),
      IsLogConeSystem x Y e N nY nE F ∧
      (∀ i, IsNilpotent ((F.f i).eval₂ (logConeMap x Y e N nY nE) (logConeX x Y e N nY nE i))) ∧
      (∀ i l (b : LogConeVar a nE →₀ ℕ), l ≤ F.deg → b ∈ ((F.f i).coeff (F.deg - l)).support →
        ∑ j, b (Sum.inl j) * nY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 =
          l * N) ∧
      ∀ i, (F.f i = Polynomial.X ^ F.deg ↔ ∃ N' : ℝ, (N : ℝ) < N' ∧ x i ∈ valuativeLevel
        (Fin.append Y e) (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N') := by
  obtain ⟨F, hF, hnil, hX⟩ := logConeNc2_system_core hS
  exact ⟨F, hF, hnil, fun i l b hl hb => logConeNc2_homogeneous hS hF i l b hl hb, hX⟩

section FiltrationBasics

private theorem logConeNc2_prod_single_pow {k : ℕ} (z : Fin k → D) (i : Fin k) :
    ∏ j, z j ^ (Pi.single i 1 : Fin k → ℕ) j = z i := by
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

private theorem logConeNc2_filt_top {ε : Fin s → ℝ} {r : ℝ} (hr : r ≤ 0) :
    logFiltration (e := e) x Y w ε r = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, 0, 0, by simpa using hr, by simp⟩)

private theorem logConeNc2_filt_anti {ε : Fin s → ℝ} {r r' : ℝ} (h : r ≤ r') :
    logFiltration (e := e) x Y w ε r' ≤ logFiltration (e := e) x Y w ε r :=
  Ideal.span_mono fun _ ⟨α, β, γ, hW, hg⟩ => ⟨α, β, γ, h.trans hW, hg⟩

private theorem logConeNc2_filt_mul {ε : Fin s → ℝ} (r r' : ℝ) :
    logFiltration (e := e) x Y w ε r * logFiltration (e := e) x Y w ε r' ≤
      logFiltration (e := e) x Y w ε (r + r') := by
  rw [logFiltration, logFiltration, Ideal.span_mul_span']
  apply Ideal.span_mono
  rintro _ ⟨_, ⟨α, β, γ, h1, rfl⟩, _, ⟨α', β', γ', h2, rfl⟩, rfl⟩
  refine ⟨α + α', β + β', γ + γ', ?_, ?_⟩
  · simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring

private theorem logConeNc2_x_mem_filt {ε : Fin s → ℝ} (i : Fin m) :
    x i ∈ logFiltration (e := e) x Y w ε 1 :=
  Ideal.subset_span ⟨Pi.single i 1, 0, 0, by simp [Pi.single_apply],
    by simp [logConeNc2_prod_single_pow]⟩

private theorem logConeNc2_Y_mem_filt {ε : Fin s → ℝ} (j : Fin a) :
    Y j ∈ logFiltration (e := e) x Y w ε (w j) :=
  Ideal.subset_span ⟨0, Pi.single j 1, 0, by simp [Pi.single_apply],
    by simp [logConeNc2_prod_single_pow]⟩

private theorem logConeNc2_e_mem_filt {ε : Fin s → ℝ} (j : Fin s) :
    e j ∈ logFiltration (e := e) x Y w ε (ε j) :=
  Ideal.subset_span ⟨0, 0, Pi.single j 1, by simp [Pi.single_apply],
    by simp [logConeNc2_prod_single_pow]⟩

private theorem logConeNc2_mem_of_forall_sup [IsNoetherianRing D] (I : Ideal D) {h : D}
    (hh : ∀ K : ℕ, h ∈ I ⊔ maximalIdeal D ^ K) : h ∈ I := by
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := D) (M := D ⧸ I) (maximalIdeal D)
    (IsLocalRing.maximalIdeal.isMaximal D).ne_top
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmem : (Ideal.Quotient.mk I h) ∈ (⨅ i : ℕ, maximalIdeal D ^ i • ⊤ : Submodule D (D ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro K
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hh K)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add]
    have hz' : Ideal.Quotient.mk I z = z • (Ideal.Quotient.mk I 1) := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_one, mul_one]
    rw [hz']
    exact Submodule.smul_mem_smul hz Submodule.mem_top
  rw [hbot] at hmem
  exact hmem

end FiltrationBasics

section FiltrationCone

variable {t : ℕ}

private theorem logConeNc2_level_prod {ι : Type*} {z : Fin t → D} {ω : Fin t → ℝ} (S : Finset ι)
    (g : ι → D) (c : ι → ℝ) (h : ∀ i ∈ S, g i ∈ valuativeLevel z ω (c i)) :
    ∏ i ∈ S, g i ∈ valuativeLevel z ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using logConeNc2_level_of_nonpos z ω (le_refl (0 : ℝ)) 1
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact logConeNc2_level_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem logConeNc2_filt_le_level {ε : Fin s → ℝ}
    (hx : ∀ i, x i ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) 1)
    (r : ℝ) :
    logFiltration (e := e) x Y w ε r ≤
      valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) r := by
  rw [logFiltration, Ideal.span_le]
  rintro _ ⟨α, β, γ, hW, rfl⟩
  refine logConeNc2_level_anti hW ?_
  refine logConeNc2_level_mul (logConeNc2_level_mul ?_ ?_) ?_
  · have := logConeNc2_level_prod Finset.univ (fun i => x i ^ α i) (fun i => (α i : ℝ) * 1)
      (fun i _ => logConeNc2_level_pow (hx i) _)
    simpa using this
  · have := logConeNc2_level_prod Finset.univ (fun j => Y j ^ β j)
      (fun j => (β j : ℝ) * (w j : ℝ)) (fun j _ => logConeNc2_level_pow (by
        simpa [Fin.append_left] using logConeNc2_level_gen (Fin.append Y e)
          (Fin.append (fun j => (w j : ℝ)) ε) (Fin.castAdd s j)) _)
    simpa using this
  · have := logConeNc2_level_prod Finset.univ (fun j => e j ^ γ j)
      (fun j => (γ j : ℝ) * ε j) (fun j _ => logConeNc2_level_pow (by
        simpa [Fin.append_right] using logConeNc2_level_gen (Fin.append Y e)
          (Fin.append (fun j => (w j : ℝ)) ε) (Fin.natAdd a j)) _)
    simpa using this

end FiltrationCone

private theorem logConeNc2_coeff_mem_filt {ε : Fin s → ℝ} (hN : 0 < N)
    (hwN : ∀ j, (w j : ℝ) = nY j / N) (hεN : ∀ j, ε j = nE j / N)
    {c : Laurent D 1} (hc : c ∈ logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) :
    c.coeff l ∈ logFiltration (e := e) x Y w ε (-(l 0 : ℝ) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction hc using Algebra.adjoin_induction generalizing l with
  | mem z hz =>
    rcases hz with ((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [logConeNc2_filt_top]
        · trivial
        · have h1 : ((Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) 0 : ℝ) = 1 := by simp
          rw [h1]
          exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hN'.le
      · exact zero_mem _
    · dsimp only
      rw [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        convert logConeNc2_x_mem_filt (e := e) (Y := Y) (w := w) (ε := ε) i using 2
        simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
        field_simp
      · exact zero_mem _
    · dsimp only
      rw [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        convert logConeNc2_Y_mem_filt (x := x) (e := e) (w := w) (ε := ε) j using 2
        simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
        rw [hwN]
      · exact zero_mem _
    · dsimp only
      rw [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        convert logConeNc2_e_mem_filt (x := x) (Y := Y) (w := w) (ε := ε) j using 2
        simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
        rw [hεN]
      · exact zero_mem _
  | algebraMap d =>
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [logConeNc2_filt_top (by simp)]
      trivial
    · exact zero_mem _
  | add b b' _ _ hb hb' =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hb l) (hb' l)
  | mul b b' _ _ hb hb' =>
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine Ideal.sum_mem _ fun q _ => ?_
    have := logConeNc2_filt_mul (x := x) (Y := Y) (e := e) (w := w) (ε := ε) _ _
      (Ideal.mul_mem_mul (hb q) (hb' (-q + l)))
    convert this using 2
    simp only [Pi.add_apply, Pi.neg_apply]
    push_cast
    ring

private theorem logConeNc2_T_class :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexT x Y e N nY nE) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

private theorem logConeNc2_algebraMap_class_mem (d : D) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (algebraMap D (logVertexAlgebra x Y e N nY nE) d) ∈ (logConeMap x Y e N nY nE).range :=
  ⟨MvPolynomial.C (Ideal.Quotient.mk _ d), by
    simp only [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]
    rfl⟩

private theorem logConeNc2_Y_class_mem (j : Fin a) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexY x Y e N nY nE j) ∈
      (logConeMap x Y e N nY nE).range :=
  ⟨MvPolynomial.X (Sum.inl j), by simp [logConeMap, logConeGen]⟩

private theorem logConeNc2_E_class_mem (j : Fin s) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexE x Y e N nY nE j) ∈
      (logConeMap x Y e N nY nE).range := by
  by_cases hj : 0 < nE j
  · exact ⟨MvPolynomial.X (Sum.inr ⟨j, hj⟩), by simp [logConeMap, logConeGen]⟩
  · have h0 : nE j = 0 := by omega
    have he : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
      apply Subtype.ext
      show Laurent.monomial (fun _ => -(nE j : ℤ)) (e j) = algebraMap D (Laurent D 1) (e j)
      simp [Laurent.monomial, h0, AddMonoidAlgebra.coe_algebraMap]
      rfl
    rw [he]
    exact logConeNc2_algebraMap_class_mem (e j)

private theorem logConeNc2_weight_nat {ε : Fin s → ℝ} (hN : 0 < N)
    (hwN : ∀ j, (w j : ℝ) = nY j / N) (hεN : ∀ j, ε j = nE j / N) {j : ℕ}
    {α : Fin m → ℕ} {β : Fin a → ℕ} {γ : Fin s → ℕ}
    (hW : (j : ℝ) / N ≤ ∑ i, (α i : ℝ) + ∑ k, (β k : ℝ) * (w k : ℝ) + ∑ k, (γ k : ℝ) * ε k) :
    j ≤ N * ∑ i, α i + ∑ k, nY k * β k + ∑ k, nE k * γ k := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : ∑ k, (β k : ℝ) * (w k : ℝ) = (∑ k, ((nY k * β k : ℕ) : ℝ)) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hwN]
    push_cast
    ring
  have e2 : ∑ k, (γ k : ℝ) * ε k = (∑ k, ((nE k * γ k : ℕ) : ℝ)) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hεN]
    push_cast
    ring
  have key : (j : ℝ) / N ≤
      ((N * ∑ i, α i + ∑ k, nY k * β k + ∑ k, nE k * γ k : ℕ) : ℝ) / N := by
    refine hW.trans (le_of_eq ?_)
    rw [e1, e2]
    push_cast
    field_simp
  exact_mod_cast (div_le_div_iff_of_pos_right hN').1 key

private theorem logConeNc2_class_prod_mem (k : ℕ) (α : Fin m → ℕ) (β : Fin a → ℕ)
    (γ : Fin s → ℕ) (h : k = 0 → ∀ i, α i = 0) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (logVertexT x Y e N nY nE ^ k * (∏ i, logVertexX x Y e N nY nE i ^ α i) *
          (∏ k, logVertexY x Y e N nY nE k ^ β k) * (∏ k, logVertexE x Y e N nY nE k ^ γ k)) ∈
      (logConeMap x Y e N nY nE).range := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have hα := h hk
    rw [map_mul, map_mul, map_mul]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ ?_ ?_) ?_) ?_
    · rw [hk, pow_zero, map_one]
      exact Subring.one_mem _
    · rw [map_prod]
      exact Subring.prod_mem _ fun i _ => by
        rw [hα i, pow_zero, map_one]
        exact Subring.one_mem _
    · rw [map_prod]
      exact Subring.prod_mem _ fun k _ => by
        rw [map_pow]
        exact Subring.pow_mem _ (logConeNc2_Y_class_mem (x := x) (Y := Y) (e := e) (N := N)
          (nY := nY) (nE := nE) k) _
    · rw [map_prod]
      exact Subring.prod_mem _ fun k _ => by
        rw [map_pow]
        exact Subring.pow_mem _ (logConeNc2_E_class_mem (x := x) (Y := Y) (e := e) (N := N)
          (nY := nY) (nE := nE) k) _
  · rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) k hk))))]
    exact Subring.zero_mem _

private theorem logConeNc2_monomial_mem {ε : Fin s → ℝ} (hN : 0 < N)
    (hwN : ∀ j, (w j : ℝ) = nY j / N) (hεN : ∀ j, ε j = nE j / N) (j : ℕ) {h : D}
    (hh : h ∈ logFiltration (e := e) x Y w ε ((j : ℝ) / N)) :
    ∃ c : logVertexAlgebra x Y e N nY nE,
      (c : Laurent D 1) = Laurent.monomial (fun _ => -(j : ℤ)) h ∧
      (j < N → Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) c ∈
        (logConeMap x Y e N nY nE).range) := by
  induction hh using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, β, γ, hW, rfl⟩ := hg
    have hjW := logConeNc2_weight_nat hN hwN hεN hW
    obtain ⟨W, hWdef⟩ : ∃ W, W = N * ∑ i, α i + ∑ k, nY k * β k + ∑ k, nE k * γ k := ⟨_, rfl⟩
    rw [← hWdef] at hjW
    refine ⟨logVertexT x Y e N nY nE ^ (W - j) *
      (∏ i, logVertexX x Y e N nY nE i ^ α i) * (∏ k, logVertexY x Y e N nY nE k ^ β k) *
      (∏ k, logVertexE x Y e N nY nE k ^ γ k), ?_, fun hjN => logConeNc2_class_prod_mem _ _ _ _ ?_⟩
    · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd,
        logVertexT, logVertexX, logVertexY, logVertexE, Laurent.tau, Laurent.monomial,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
        AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
      congr 1
      funext i
      fin_cases i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same, nsmul_eq_mul, mul_one]
      have e1 : ∑ x, (α x : ℤ) * -(N : ℤ) = -((N * ∑ i, α i : ℕ) : ℤ) := by
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∑ x, (β x : ℤ) * -(nY x : ℤ) = -((∑ k, nY k * β k : ℕ) : ℤ) := by
        push_cast
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have e3 : ∑ x, (γ x : ℤ) * -(nE x : ℤ) = -((∑ k, nE k * γ k : ℕ) : ℤ) := by
        push_cast
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1, e2, e3, Nat.cast_sub hjW, hWdef]
      push_cast
      ring
    · intro hk i
      have h1 : α i ≤ ∑ i, α i := Finset.single_le_sum (by simp) (Finset.mem_univ i)
      by_contra hne
      have h2 : N ≤ N * ∑ i, α i := Nat.le_mul_of_pos_right _ (by omega)
      omega
  | zero =>
    exact ⟨0, by simp [Laurent.monomial], fun _ => zero_mem _⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨c, hc, hc'⟩ := hg
    obtain ⟨c', hcc, hcc'⟩ := hg'
    refine ⟨c + c', ?_, fun hjN => ?_⟩
    · rw [AddMemClass.coe_add, hc, hcc, Laurent.monomial, Laurent.monomial, Laurent.monomial,
        AddMonoidAlgebra.single_add]
    · rw [map_add]
      exact add_mem (hc' hjN) (hcc' hjN)
  | smul d g _ hg =>
    obtain ⟨c, hc, hc'⟩ := hg
    refine ⟨algebraMap D _ d * c, ?_, fun hjN => ?_⟩
    · rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, hc, AddMonoidAlgebra.coe_algebraMap,
        Function.comp_apply, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_mul_single,
        zero_add, smul_eq_mul]
      rfl
    · rw [map_mul]
      exact mul_mem (logConeNc2_algebraMap_class_mem d) (hc' hjN)

private theorem logConeNc2_level_le_filt_data {ε : Fin s → ℝ}
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hwN : ∀ j, (w j : ℝ) = nY j / N) (hεN : ∀ j, ε j = nE j / N) {r : ℝ} (hr1 : r ≤ 1) {h : D}
    (hh : h ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) r) :
    h ∈ logFiltration (e := e) x Y w ε r := by
  classical
  have hN := hS.N_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_contra hnot
  have hex : ∃ j : ℕ, h ∉ logFiltration (e := e) x Y w ε (((j + 1 : ℕ) : ℝ) / N) := by
    obtain ⟨j, hj⟩ := exists_nat_ge ((N : ℝ) * r)
    refine ⟨j, fun hm => hnot (logConeNc2_filt_anti ?_ hm)⟩
    rw [le_div_iff₀ hN']
    push_cast
    linarith
  have hj1 : h ∉ logFiltration (e := e) x Y w ε (((Nat.find hex + 1 : ℕ) : ℝ) / N) :=
    Nat.find_spec hex
  have hj1' : h ∈ logFiltration (e := e) x Y w ε (((Nat.find hex : ℕ) : ℝ) / N) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_div, logConeNc2_filt_top le_rfl]
      trivial
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      rwa [Nat.sub_add_cancel hpos] at this
  have hj1r : ((Nat.find hex : ℕ) : ℝ) < N * r := by
    by_contra hge
    push Not at hge
    refine hnot (logConeNc2_filt_anti ?_ hj1')
    rw [le_div_iff₀ hN']
    linarith
  have hj1N : Nat.find hex < N := by
    have : ((Nat.find hex : ℕ) : ℝ) < N := lt_of_lt_of_le hj1r (by nlinarith)
    exact_mod_cast this
  obtain ⟨c, hc, hcl⟩ := logConeNc2_monomial_mem (x := x) (Y := Y) (e := e) (w := w)
    (nY := nY) (nE := nE) hN hwN hεN (Nat.find hex) hj1'
  obtain ⟨P, hP⟩ := hcl hj1N
  have hne : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) c ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 h0
    have hcoef := congrArg (fun z : logVertexAlgebra x Y e N nY nE =>
      (z : Laurent D 1).coeff (fun _ => -((Nat.find hex : ℕ) : ℤ))) hc'
    simp only [MulMemClass.coe_mul, logVertexT, Laurent.tau, Laurent.monomial,
      AddMonoidAlgebra.coeff_mul_single_apply, mul_one, hc, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hcoef
    have hm := logConeNc2_coeff_mem_filt (x := x) (Y := Y) (e := e) (w := w) (ε := ε) hN hwN hεN
      c'.2 ((fun _ => -((Nat.find hex : ℕ) : ℤ)) + -Pi.single 0 1)
    rw [hcoef] at hm
    apply hj1
    convert hm using 2
    simp
    ring
  have hnil : ¬ IsNilpotent (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) c) := by
    rintro ⟨k, hk⟩
    have hnt : Nontrivial (logGr x Y e N nY nE) := ⟨⟨_, 0, hne⟩⟩
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (logGr x Y e N nY nE)
    obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le (J := M) (bot_le : (⊥ : Ideal _) ≤ M)
    have hQp : Q.IsPrime := hQ.1.1
    have hcomap := logCone_minimalPrimes_comap hS Q hQ
    have hPQ : P ∈ Q.comap (logConeMap x Y e N nY nE) := by
      rw [Ideal.mem_comap, hP]
      exact hQp.mem_of_pow_mem k (by rw [hk]; exact Q.zero_mem)
    rw [hcomap, Ideal.mem_bot] at hPQ
    exact hne (by rw [← hP, hPQ, map_zero])
  have hω : (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => (w j : ℝ)) ε := by
    funext i
    induction i using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hwN]
      field_simp
    | right j =>
      simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hεN]
      field_simp
  have hh' : h ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) (N * r) := by
    rw [hω, valuativeLevel_smul_weights _ _ _ hN', mul_div_cancel_left₀ _ hN'.ne']
    exact hh
  exact hnil ((logCone_isNilpotent_iff hS (Nat.find hex) h c hc).2 ⟨N * r, hj1r, hh'⟩)

private theorem logConeNc2_common_den {k : ℕ} (t : Fin k → ℚ) (ht : ∀ i, 0 ≤ t i) :
    ∃ N : ℕ, 0 < N ∧ ∃ n : Fin k → ℕ, ∀ i, (t i : ℝ) = n i / N := by
  classical
  refine ⟨∏ i, (t i).den, Finset.prod_pos fun i _ => (t i).den_pos,
    fun i => (t i).num.toNat * ∏ j ∈ Finset.univ.erase i, (t j).den, fun i => ?_⟩
  have hpos : (0 : ℝ) < ((∏ i, (t i).den : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => (t i).den_pos
  rw [eq_div_iff hpos.ne']
  have hnum : ((t i).num.toNat : ℤ) = (t i).num := Int.toNat_of_nonneg (Rat.num_nonneg.2 (ht i))
  have hq : ((((t i).num.toNat * ∏ j ∈ Finset.univ.erase i, (t j).den : ℕ)) : ℚ) =
      t i * ((∏ i, (t i).den : ℕ) : ℚ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (t j).den) (Finset.mem_univ i)]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
    congr 1
    exact_mod_cast hnum
  have := congrArg (fun q : ℚ => (q : ℝ)) hq
  push_cast at this ⊢
  linarith

private theorem logConeNc2_level_mono_weights {t : ℕ} {z : Fin t → D} {ω ω' : Fin t → ℝ}
    (hω : ∀ i, ω i ≤ ω' i) (c : ℝ) : valuativeLevel z ω c ≤ valuativeLevel z ω' c := by
  intro g hg v hv h0 r hr hz
  exact hg v hv h0 r hr fun i =>
    le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (hω i) hr)) (hz i)

theorem logLevel_eq_logFiltration (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {ε : Fin s → ℝ} (hε : ε ∈ logOmega (e := e) x Y w)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) r =
      logFiltration (e := e) x Y w ε r := by
  classical
  refine le_antisymm ?_ (logConeNc2_filt_le_level hε.2 r)
  intro h hh
  have := hD.isNoetherianRing
  have hmax : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, z ∈ maximalIdeal D :=
    fun z hz => hL.1 ▸ Ideal.subset_span hz
  have hxm : ∀ i, x i ∈ maximalIdeal D := fun i => hmax _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hYm : ∀ j, Y j ∈ maximalIdeal D := fun j => hmax _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hem : ∀ j, e j ∈ maximalIdeal D := fun j => hmax _ (Or.inr ⟨j, rfl⟩)
  apply logConeNc2_mem_of_forall_sup
  intro K

  have hev : ∀ᶠ ε' in nhds ε, ∀ t : (Fin m → Fin K) × (Fin a → Fin K) × (Fin s → Fin K),
      (∑ i, ((t.1 i : ℕ) : ℝ) + ∑ k, ((t.2.1 k : ℕ) : ℝ) * (w k : ℝ) +
          ∑ k, ((t.2.2 k : ℕ) : ℝ) * ε k < r) →
        ∑ i, ((t.1 i : ℕ) : ℝ) + ∑ k, ((t.2.1 k : ℕ) : ℝ) * (w k : ℝ) +
          ∑ k, ((t.2.2 k : ℕ) : ℝ) * ε' k < r := by
    refine Filter.eventually_all.2 fun t => ?_
    by_cases hlt : ∑ i, ((t.1 i : ℕ) : ℝ) + ∑ k, ((t.2.1 k : ℕ) : ℝ) * (w k : ℝ) +
        ∑ k, ((t.2.2 k : ℕ) : ℝ) * ε k < r
    · have hc : Continuous fun ε' : Fin s → ℝ => ∑ i, ((t.1 i : ℕ) : ℝ) +
          ∑ k, ((t.2.1 k : ℕ) : ℝ) * (w k : ℝ) + ∑ k, ((t.2.2 k : ℕ) : ℝ) * ε' k := by
        fun_prop
      exact (hc.continuousAt.eventually_lt continuousAt_const hlt).mono fun ε' h _ => h
    · exact Filter.Eventually.of_forall fun ε' h => absurd h hlt
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  choose q hq using fun j => exists_rat_btwn (show ε j < ε j + δ / 2 by linarith)
  set ε' : Fin s → ℝ := fun j => (q j : ℝ) with hε'
  have hεε' : ∀ j, ε j ≤ ε' j := fun j => (hq j).1.le
  have hq0 : ∀ j, 0 < q j := fun j => by
    have := (hq j).1
    have := hε.1 j
    exact_mod_cast (show (0 : ℝ) < q j by linarith)
  have hdist : dist ε' ε < δ := (dist_pi_lt_iff hδ).2 fun j => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hq j).1, (hq j).2]
  have hP := hδP hdist

  have hw := fun j => (hL.2.2.1 j).1
  obtain ⟨N, hN, n, hn⟩ := logConeNc2_common_den (Fin.append w q) (fun i => by
    induction i using Fin.addCases with
    | left j => simpa using (hw j).le
    | right j => simpa using (hq0 j).le)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hwN : ∀ j, (w j : ℝ) = (n (Fin.castAdd s j) : ℕ) / N := fun j => by
    simpa using hn (Fin.castAdd s j)
  have hεN : ∀ j, ε' j = (n (Fin.natAdd a j) : ℕ) / N := fun j => by
    simpa using hn (Fin.natAdd a j)
  have hpos : ∀ {t : ℝ} {k : ℕ}, 0 < t → t = (k : ℝ) / N → 0 < k := fun ht htk => by
    rw [htk] at ht
    exact_mod_cast (div_pos_iff_of_pos_right hN').1 ht
  have hmono : ∀ c : ℝ, valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) c ≤
      valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε') c :=
    logConeNc2_level_mono_weights fun i => by
      induction i using Fin.addCases with
      | left j => simp
      | right j => simpa using hεε' j
  have hS : IsLogConeData (e := e) p₀ N₀ x Y u N (fun j => n (Fin.castAdd s j))
      (fun j => n (Fin.natAdd a j)) := by
    refine ⟨hD, IsLogGermLift.isLogPreLift g hD hL, hN, fun j => hpos (by exact_mod_cast hw j)
      (hwN j), fun i => ?_, ?_⟩
    · have hω : (Fin.append (fun j => ((n (Fin.castAdd s j) : ℕ) : ℝ))
          fun j => ((n (Fin.natAdd a j) : ℕ) : ℝ)) =
          (N : ℝ) • Fin.append (fun j => (w j : ℝ)) ε' := by
        funext i
        induction i using Fin.addCases with
        | left j =>
          simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hwN]
          field_simp
        | right j =>
          simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hεN]
          field_simp
      rw [hω, valuativeLevel_smul_weights _ _ _ hN', div_self hN'.ne']
      exact hmono 1 (hε.2 i)
    · rcases hD.vertical with hp | ⟨hs, -⟩
      · exact Or.inr hp
      · exact Or.inl ⟨⟨0, hs⟩, hpos (show (0 : ℝ) < ε' ⟨0, hs⟩ by
          rw [hε']
          show (0 : ℝ) < (q ⟨0, hs⟩ : ℝ)
          exact_mod_cast hq0 ⟨0, hs⟩) (hεN ⟨0, hs⟩)⟩
  have hF := logConeNc2_level_le_filt_data (w := w) (ε := ε') hS hwN hεN hr1 (hmono r hh)

  revert hF
  refine fun hF => (show logFiltration (e := e) x Y w ε' r ≤
      logFiltration (e := e) x Y w ε r ⊔ maximalIdeal D ^ K from ?_) hF
  rw [logFiltration, Ideal.span_le]
  rintro _ ⟨α, β, γ, hW, rfl⟩
  by_cases hsmall : (∀ i, α i < K) ∧ (∀ k, β k < K) ∧ (∀ k, γ k < K)
  · obtain ⟨hα, hβ, hγ⟩ := hsmall
    refine Ideal.mem_sup_left (Ideal.subset_span ⟨α, β, γ, ?_, rfl⟩)
    by_contra hlt
    push Not at hlt
    have := hP (fun i => ⟨α i, hα i⟩, fun k => ⟨β k, hβ k⟩, fun k => ⟨γ k, hγ k⟩)
      (by simpa using hlt)
    simp only at this
    linarith
  · refine Ideal.mem_sup_right ?_
    have hpow : ∀ {z : D} {c : ℕ}, z ∈ maximalIdeal D → K ≤ c → z ^ c ∈ maximalIdeal D ^ K :=
      fun hz hc => Ideal.pow_le_pow_right hc (Ideal.pow_mem_pow hz _)
    simp only [not_and_or, not_forall, not_lt] at hsmall
    rcases hsmall with ⟨i, hi⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => x i ^ α i) (Finset.mem_univ i)
      rw [hc, mul_assoc, mul_assoc]
      exact Ideal.mul_mem_right _ _ (hpow (hxm i) hi)
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k => Y k ^ β k) (Finset.mem_univ k)
      rw [hc]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
        (hpow (hYm k) hk)))
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k => e k ^ γ k) (Finset.mem_univ k)
      rw [hc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hpow (hem k) hk))

private theorem logConeNc2_span_eq {x' : Fin m → D} {Y' : Fin a → D}
    (hx : ∀ i, x' i - x i ∈ Ideal.span (Set.range e))
    (hY : ∀ j, Y' j - Y j ∈ Ideal.span (Set.range e)) :
    Ideal.span (Set.range x' ∪ Set.range Y' ∪ Set.range u ∪ Set.range e) =
      Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) := by
  have he : ∀ {S : Set D}, Set.range e ⊆ S → Ideal.span (Set.range e) ≤ Ideal.span S :=
    fun h => Ideal.span_mono h
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
    · have h1 : x' i = x i + (x' i - x i) := by ring
      rw [h1]
      exact add_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
        (he Set.subset_union_right (hx i))
    · have h1 : Y' j = Y j + (Y' j - Y j) := by ring
      rw [h1]
      exact add_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
        (he Set.subset_union_right (hY j))
    · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  · rw [Ideal.span_le]
    rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
    · have h1 : x i = x' i - (x' i - x i) := by ring
      rw [h1]
      exact sub_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
        (he Set.subset_union_right (hx i))
    · have h1 : Y j = Y' j - (Y' j - Y j) := by ring
      rw [h1]
      exact sub_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
        (he Set.subset_union_right (hY j))
    · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)

theorem logLift_of_sub_mem (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    {x' : Fin m → D} {Y' : Fin a → D} (hx : ∀ i, x' i - x i ∈ Ideal.span (Set.range e))
    (hY : ∀ j, Y' j - Y j ∈ Ideal.span (Set.range e)) :
    IsLogGermLift (e := e) g x' Y' u w := by
  unfold IsLogGermLift at hL ⊢
  obtain ⟨hspan, hdim, hw, hpsi, hlev⟩ := hL
  have hmk : ∀ z z' : D, z' - z ∈ Ideal.span (Set.range e) →
      logStratumMk D e z' = logStratumMk D e z :=
    fun z z' h => Ideal.Quotient.eq.2 (Ideal.le_radical h)
  refine ⟨(logConeNc2_span_eq hx hY).trans hspan, hdim, hw, hpsi, fun i => ?_⟩
  have hY' : (fun j => logStratumMk D e (Y' j)) = fun j => logStratumMk D e (Y j) :=
    funext fun j => hmk _ _ (hY j)
  rw [hY', hmk _ _ (hx i)]
  exact hlev i

private theorem logConeNsat_single_mem (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (n : ℕ) (d : D) :
    (AddMonoidAlgebra.single (n • Pi.single 0 1 : Fin 1 → ℤ) d : Laurent D 1) ∈
      logVertexAlgebra x Y e N nY nE := by
  have h1 : (AddMonoidAlgebra.single (n • Pi.single 0 1 : Fin 1 → ℤ) d : Laurent D 1) =
      algebraMap D (Laurent D 1) d * (Laurent.tau 0) ^ n := by
    rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [h1]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ d)
    (Subalgebra.pow_mem _ (logVertexT x Y e N nY nE).2 n)

private theorem logConeNsat_exists_mul_mem (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (c : Laurent D 1) :
    ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → c * (Laurent.tau 0) ^ k' ∈ logVertexAlgebra x Y e N nY nE := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun k' _ => by rw [zero_mul]; exact zero_mem _⟩
  | add c₁ c₂ h₁ h₂ =>
    obtain ⟨k₁, hk₁⟩ := h₁
    obtain ⟨k₂, hk₂⟩ := h₂
    refine ⟨max k₁ k₂, fun k' hk' => ?_⟩
    rw [add_mul]
    exact add_mem (hk₁ k' (le_of_max_le_left hk')) (hk₂ k' (le_of_max_le_right hk'))
  | single l d =>
    refine ⟨(-(l 0)).toNat, fun k' hk' => ?_⟩
    have hl : l + k' • (Pi.single 0 1 : Fin 1 → ℤ) = (l 0 + k').toNat • Pi.single 0 1 := by
      funext i
      fin_cases i
      simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
      simp only [nsmul_eq_mul, mul_one]
      omega
    rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, mul_one, hl]
    exact logConeNsat_single_mem x Y e N nY nE _ d

private theorem logConeNsat_sat_mem (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (J : Finset (Fin s)) (z : Laurent D 1)
    (hz : z ∈ Ideal.span ((fun j => Laurent.monomial (fun _ => (0 : ℤ)) (e j)) ''
      (J : Set (Fin s)))) :
    ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → ∃ v ∈ Ideal.span (logVertexE x Y e N nY nE '' (J : Set (Fin s))),
      (v : Laurent D 1) = z * (Laurent.tau 0) ^ k' := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    refine ⟨0, fun k' _ => ⟨logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ (k' + nE j),
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, hj, rfl⟩), ?_⟩⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
    show Laurent.monomial (fun _ => -((nE j : ℕ) : ℤ)) (e j) * (Laurent.tau 0) ^ (k' + nE j) =
      Laurent.monomial (fun _ => (0 : ℤ)) (e j) * (Laurent.tau 0) ^ k'
    simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single]
    congr 1
    funext i
    fin_cases i
    simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
    simp only [nsmul_eq_mul, mul_one]
    omega
  | zero => exact ⟨0, fun k' _ => ⟨0, zero_mem _, by rw [ZeroMemClass.coe_zero, zero_mul]⟩⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨k₁, hk₁⟩ := h₁
    obtain ⟨k₂, hk₂⟩ := h₂
    refine ⟨max k₁ k₂, fun k' hk' => ?_⟩
    obtain ⟨v₁, hv₁, e₁⟩ := hk₁ k' (le_of_max_le_left hk')
    obtain ⟨v₂, hv₂, e₂⟩ := hk₂ k' (le_of_max_le_right hk')
    exact ⟨v₁ + v₂, add_mem hv₁ hv₂, by rw [Subalgebra.coe_add, e₁, e₂, add_mul]⟩
  | smul c z _ h =>
    obtain ⟨k₁, hk₁⟩ := logConeNsat_exists_mul_mem x Y e N nY nE c
    obtain ⟨k₂, hk₂⟩ := h
    refine ⟨k₁ + k₂, fun k' hk' => ?_⟩
    obtain ⟨v, hv, hve⟩ := hk₂ (k' - k₁) (by omega)
    refine ⟨⟨c * (Laurent.tau 0) ^ k₁, hk₁ k₁ le_rfl⟩ * v, Ideal.mul_mem_left _ _ hv, ?_⟩
    rw [Subalgebra.coe_mul, hve, smul_eq_mul]
    show c * Laurent.tau 0 ^ k₁ * (z * Laurent.tau 0 ^ (k' - k₁)) = c * z * Laurent.tau 0 ^ k'
    have hk : k' = k₁ + (k' - k₁) := by omega
    rw [hk, pow_add, Nat.add_sub_cancel_left]
    ring

private theorem logConeNsat_sat_le (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (J : Finset (Fin s))
    (Q : Ideal (logVertexAlgebra x Y e N nY nE)) [Q.IsPrime]
    (hT : logVertexT x Y e N nY nE ∉ Q) (hJ : ∀ j ∈ J, logVertexE x Y e N nY nE j ∈ Q) :
    (Ideal.span ((fun j => Laurent.monomial (fun _ => (0 : ℤ)) (e j)) '' (J : Set (Fin s)))).comap
      (logVertexAlgebra x Y e N nY nE).val ≤ Q := by
  intro b hb
  obtain ⟨k, hk⟩ := logConeNsat_sat_mem x Y e N nY nE J _ hb
  obtain ⟨v, hv, hve⟩ := hk k le_rfl
  have hvQ : v ∈ Q := by
    refine (Ideal.span_le.2 ?_) hv
    rintro _ ⟨j, hj, rfl⟩
    exact hJ j hj
  have hvb : v = logVertexT x Y e N nY nE ^ k * b := by
    apply Subtype.ext
    rw [hve, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_comm]
    rfl
  rw [hvb] at hvQ
  rcases Ideal.IsPrime.mem_or_mem inferInstance hvQ with h | h
  · exact absurd (Ideal.IsPrime.mem_of_pow_mem inferInstance k h) hT
  · exact h

private theorem logConeNsat_height_succ_le {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (p₀ : Ideal R) [p₀.IsPrime]
    (hp₀ : ∀ z : Ideal S, z.IsPrime → p₀ < z.comap φ) (q : Ideal S) [q.IsPrime] (n : ℕ)
    (hn : (n : ℕ∞) ≤ q.height) : ((n + 1 : ℕ) : ℕ∞) ≤ (q.comap φ).height := by
  rw [PrimeSpectrum.height_eq_orderHeight (⟨q, inferInstance⟩ : PrimeSpectrum S)] at hn
  obtain ⟨p, hlast, hlen⟩ := Order.exists_series_of_le_height _ hn
  have hmono : StrictMono (PrimeSpectrum.comap φ) := RingHom.strictMono_comap_of_surjective hφ
  let pm := p.map (PrimeSpectrum.comap φ) hmono
  have hlt : (⟨p₀, inferInstance⟩ : PrimeSpectrum R) < pm.head := by
    rw [LTSeries.head_map, ← PrimeSpectrum.asIdeal_lt_asIdeal]
    exact hp₀ _ p.head.2
  let p' := pm.cons ⟨p₀, inferInstance⟩ hlt
  have h1 := Order.length_le_height_last (p := p')
  rw [RelSeries.last_cons, LTSeries.last_map, hlast] at h1
  rw [RelSeries.cons_length, LTSeries.map_length, hlen] at h1
  exact h1.trans_eq (PrimeSpectrum.height_eq_orderHeight _).symm

private def logConeNsat_K (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (nE : Fin s → ℕ)
    (S : Finset (Fin s)) : Ideal D :=
  Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, (0 < nE j ∨ j ∈ S) ∧ z = e j})

private theorem logConeNsat_K_centre (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (S : Finset (Fin s)) :
    (logConeNsat_K x Y e nE S).IsPrime ∧ ringKrullDim (D ⧸ logConeNsat_K x Y e nE S) =
      ((f + (Finset.univ.filter fun j => ¬ (0 < nE j ∨ j ∈ S)).card : ℕ) : WithBot ℕ∞) := by
  have := hS.germ.isNoetherianRing
  obtain ⟨-, hP, -, hdim⟩ := logConeNc_centre x Y u e (fun j => 0 < nE j ∨ j ∈ S)
    hS.preLift.1 hS.preLift.2.1 (fun i => by
      refine Ideal.radical_mono (Ideal.span_mono ?_) (logConeNc_data_mem_radical hS i)
      rintro z (hz | ⟨j, hj, rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨j, Or.inl hj, rfl⟩)
  exact ⟨hP, hdim⟩

private theorem logConeNsat_ker_le (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (S : Finset (Fin s)) :
    RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≤ logConeNsat_K x Y e nE S := by
  have h := logConeKer_eq hS
  unfold logConeKer at h
  rw [h]
  refine Ideal.span_mono ?_
  rintro z (hz | ⟨j, hj, rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨j, Or.inl hj, rfl⟩

private theorem logConeNsat_e_notMem (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {S : Finset (Fin s)} {j : Fin s} (hj : j ∉ S) (h0 : nE j = 0) :
    e j ∉ logConeNsat_K x Y e nE S := by
  intro he
  have heq : logConeNsat_K x Y e nE (insert j S) = logConeNsat_K x Y e nE S := by
    apply le_antisymm
    · conv_lhs => unfold logConeNsat_K
      rw [Ideal.span_le]
      rintro z ((hz | hz) | ⟨i, hi, rfl⟩)
      · exact Ideal.subset_span (Or.inl (Or.inl hz))
      · exact Ideal.subset_span (Or.inl (Or.inr hz))
      · by_cases hij : i = j
        · subst hij
          exact he
        · refine Ideal.subset_span (Or.inr ⟨i, ?_, rfl⟩)
          rcases hi with hi | hi
          · exact Or.inl hi
          · exact Or.inr ((Finset.mem_insert.1 hi).resolve_left hij)
    · refine Ideal.span_mono ?_
      rintro z (hz | ⟨i, hi, rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨i, hi.imp_right Finset.mem_insert_of_mem, rfl⟩
  obtain ⟨-, d1⟩ := logConeNsat_K_centre hS S
  obtain ⟨-, d2⟩ := logConeNsat_K_centre hS (insert j S)
  rw [heq, d1] at d2
  have hn : f + (Finset.univ.filter fun i => ¬ (0 < nE i ∨ i ∈ S)).card =
      f + (Finset.univ.filter fun i => ¬ (0 < nE i ∨ i ∈ insert j S)).card := by
    exact_mod_cast d2
  have hlt : (Finset.univ.filter fun i => ¬ (0 < nE i ∨ i ∈ insert j S)).card <
      (Finset.univ.filter fun i => ¬ (0 < nE i ∨ i ∈ S)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j, by simp [hj, h0], by simp⟩
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      tauto
  omega

private def logConeNsat_psi (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (S : Finset (Fin s))
    (h : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≤ logConeNsat_K x Y e nE S) :
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →+*
      MvPolynomial (LogConeVar a nE) (D ⧸ logConeNsat_K x Y e nE S) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Ideal.Quotient.factor h))
    (Sum.elim (fun j => MvPolynomial.X (Sum.inl j))
      (fun j => if j.1 ∈ S then 0 else MvPolynomial.X (Sum.inr j)))

private def logConeNsat_gen (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin s) :
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) :=
  if h : 0 < nE j then MvPolynomial.X (Sum.inr ⟨j, h⟩)
  else MvPolynomial.C (Ideal.Quotient.mk _ (e j))

private theorem logConeNsat_psi_gen (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (S : Finset (Fin s)) (j : Fin s) :
    logConeNsat_psi x Y e N nY nE S (logConeNsat_ker_le hS S)
        (logConeNsat_gen x Y e N nY nE j) = 0 ↔ j ∈ S := by
  have hP := (logConeNsat_K_centre hS S).1
  have : Nontrivial (D ⧸ logConeNsat_K x Y e nE S) :=
    Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  unfold logConeNsat_gen logConeNsat_psi
  by_cases h : 0 < nE j
  · rw [dif_pos h, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj, MvPolynomial.X_ne_zero]
  · rw [dif_neg h, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.factor_mk,
      MvPolynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro he
      by_contra hj
      exact logConeNsat_e_notMem hS hj (by omega) he
    · intro hj
      exact Ideal.subset_span (Or.inr ⟨j, Or.inr hj, rfl⟩)

private theorem logConeNsat_ker_psi_le (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (S : Finset (Fin s))
    (q : Ideal (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))
    (hq : ∀ j ∈ S, logConeNsat_gen x Y e N nY nE j ∈ q) :
    RingHom.ker (logConeNsat_psi x Y e N nY nE S (logConeNsat_ker_le hS S)) ≤ q := by
  have hker := logConeKer_eq hS
  unfold logConeKer at hker
  let π : D →+* MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ⧸ q :=
    (Ideal.Quotient.mk q).comp (MvPolynomial.C.comp
      (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))))
  have hπ : ∀ z ∈ Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}, π z = 0 := by
    intro z hz
    have hz' : z ∈ RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
      rw [hker]
      exact Ideal.subset_span hz
    simp only [π, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hz', map_zero]
  have hK : logConeNsat_K x Y e nE S ≤ RingHom.ker π := by
    unfold logConeNsat_K
    rw [Ideal.span_le]
    rintro z ((hz | hz) | ⟨i, hi, rfl⟩)
    · exact RingHom.mem_ker.2 (hπ _ (Or.inl (Or.inl hz)))
    · exact RingHom.mem_ker.2 (hπ _ (Or.inl (Or.inr hz)))
    · by_cases h : 0 < nE i
      · exact RingHom.mem_ker.2 (hπ _ (Or.inr ⟨i, h, rfl⟩))
      · have hg := hq i (hi.resolve_left h)
        unfold logConeNsat_gen at hg
        rw [dif_neg h] at hg
        refine RingHom.mem_ker.2 ?_
        simp only [π, RingHom.comp_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.2 hg
  let lam : D ⧸ logConeNsat_K x Y e nE S →+*
      MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ⧸ q :=
    Ideal.Quotient.lift _ π (fun z hz => RingHom.mem_ker.1 (hK hz))
  let χ : MvPolynomial (LogConeVar a nE) (D ⧸ logConeNsat_K x Y e nE S) →+*
      MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ⧸ q :=
    MvPolynomial.eval₂Hom lam (fun v => Ideal.Quotient.mk q (MvPolynomial.X v))
  have hcomp : χ.comp (logConeNsat_psi x Y e N nY nE S (logConeNsat_ker_le hS S)) =
      Ideal.Quotient.mk q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective r
      simp only [χ, lam, π, logConeNsat_psi, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        Ideal.Quotient.factor_mk, Ideal.Quotient.lift_mk]
    · intro v
      cases v with
      | inl j =>
        simp only [χ, logConeNsat_psi, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
      | inr j =>
        simp only [χ, logConeNsat_psi, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
        split_ifs with hj
        · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
          have hg := hq j.1 hj
          unfold logConeNsat_gen at hg
          rw [dif_pos j.2] at hg
          exact hg
        · rw [MvPolynomial.eval₂Hom_X']
  intro r hr
  rw [RingHom.mem_ker] at hr
  have h2 := congrArg χ hr
  rw [← RingHom.comp_apply, hcomp, map_zero] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

private theorem logConeNsat_height_ker_psi (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (S : Finset (Fin s)) :
    ((S.card : ℕ) : ℕ∞) ≤
      (RingHom.ker (logConeNsat_psi x Y e N nY nE S (logConeNsat_ker_le hS S))).height := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have := (logConeNsat_K_centre hS S).1
    have := (logConeNsat_K_centre hS (insert j S)).1
    have : (RingHom.ker (logConeNsat_psi x Y e N nY nE S (logConeNsat_ker_le hS S))).IsPrime :=
      RingHom.ker_isPrime _
    have : (RingHom.ker (logConeNsat_psi x Y e N nY nE (insert j S)
        (logConeNsat_ker_le hS (insert j S)))).IsPrime :=
      RingHom.ker_isPrime _
    have hlt : RingHom.ker (logConeNsat_psi x Y e N nY nE S (logConeNsat_ker_le hS S)) <
        RingHom.ker (logConeNsat_psi x Y e N nY nE (insert j S)
          (logConeNsat_ker_le hS (insert j S))) := by
      refine lt_of_le_of_ne (logConeNsat_ker_psi_le hS S _ (fun i hi => ?_)) (fun heq => ?_)
      · exact RingHom.mem_ker.2
          ((logConeNsat_psi_gen hS (insert j S) i).2 (Finset.mem_insert_of_mem hi))
      · have h1 : logConeNsat_gen x Y e N nY nE j ∈ RingHom.ker (logConeNsat_psi x Y e N nY nE
            (insert j S) (logConeNsat_ker_le hS (insert j S))) :=
          RingHom.mem_ker.2 ((logConeNsat_psi_gen hS _ j).2 (Finset.mem_insert_self j S))
        rw [← heq, RingHom.mem_ker, logConeNsat_psi_gen hS S j] at h1
        exact hj h1
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Finset.card_insert_of_notMem hj]
    calc ((S.card + 1 : ℕ) : ℕ∞) = ((S.card : ℕ) : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ _ + 1 := add_le_add_left ih 1
      _ ≤ _ := h2

private theorem logConeNsat_T_nonZeroDivisor (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    logVertexT x Y e N nY nE ∈ nonZeroDivisors (logVertexAlgebra x Y e N nY nE) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  ext l
  have h := congrArg (fun v : logVertexAlgebra x Y e N nY nE =>
    (v : Laurent D 1).coeff (l + Pi.single 0 1)) hz
  simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h
  change ((z : Laurent D 1) * AddMonoidAlgebra.single (Pi.single 0 1) (1 : D)).coeff _ = 0 at h
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, add_neg_cancel_right] at h
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

private theorem logConeNsat_map_gen (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j : Fin s) :
    logConeMap x Y e N nY nE (logConeNsat_gen x Y e N nY nE j) =
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexE x Y e N nY nE j) := by
  unfold logConeNsat_gen
  by_cases hj : 0 < nE j
  · rw [dif_pos hj, logConeMap, MvPolynomial.eval₂Hom_X']
    rfl
  · rw [dif_neg hj, logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]
    have h0 : nE j = 0 := by omega
    have : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap]
      show Laurent.monomial (fun _ => -((nE j : ℕ) : ℤ)) (e j) = algebraMap D (Laurent D 1) (e j)
      rw [h0, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
    rw [this, Ideal.Quotient.mk_algebraMap]

private theorem logConeNsat_mvPolynomial_fin_isIntegrallyClosed {R : Type*} [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm
  | succ n ih => exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

private theorem logConeNsat_mvPolynomial_isIntegrallyClosed {A κ : Type*} [CommRing A] [IsDomain A]
    [Field κ] {τ : Type} [Fintype τ] (α : A ≃+* MvPowerSeries τ κ) (ν : Type) [Fintype ν] :
    IsIntegrallyClosed (MvPolynomial ν A) := by
  have : IsDomain (MvPowerSeries τ κ) := NoZeroDivisors.to_isDomain _
  have : IsIntegrallyClosed (MvPowerSeries τ κ) := LargeCharacteristic.mvPowerSeries_isIntegrallyClosed τ
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv α.symm
  have := logConeNsat_mvPolynomial_fin_isIntegrallyClosed (R := A) (Fintype.card ν)
  exact IsIntegrallyClosed.of_equiv
    (MvPolynomial.renameEquiv A (Fintype.equivFin ν).symm).toRingEquiv

private theorem logConeNsat_height_lower (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (J : Finset (Fin s)) (Q₀ : Ideal (logVertexAlgebra x Y e N nY nE)) [Q₀.IsPrime]
    (hT : logVertexT x Y e N nY nE ∈ Q₀) (hJ : ∀ j ∈ J, logVertexE x Y e N nY nE j ∈ Q₀) :
    ((J.card + 1 : ℕ) : ℕ∞) ≤ Q₀.height := by
  classical
  have := hS.germ.isNoetherianRing
  have hadj : Algebra.FiniteType D (logVertexAlgebra x Y e N nY nE) :=
    Algebra.FiniteType.adjoin_of_finite (((Set.finite_singleton _).union (Set.finite_range _)).union
      (Set.finite_range _) |>.union (Set.finite_range _))
  have : IsNoetherianRing (logVertexAlgebra x Y e N nY nE) :=
    Algebra.FiniteType.isNoetherianRing D _
  have hIQ : Ideal.span {logVertexT x Y e N nY nE} ≤ Q₀ :=
    (Ideal.span_singleton_le_iff_mem _).2 hT
  have hQG : (Q₀.map (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIQ)
  obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (logGr x Y e N nY nE)))
    (J := Q₀.map (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}))) bot_le
  have hPp : P.IsPrime := hPmin.1.1
  let fBC : logVertexAlgebra x Y e N nY nE →+* logGr x Y e N nY nE ⧸ P :=
    (Ideal.Quotient.mk P).comp (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}))
  have hfBC : Function.Surjective fBC :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let QC : Ideal (logGr x Y e N nY nE ⧸ P) :=
    (Q₀.map (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}))).map (Ideal.Quotient.mk P)
  have hQC : QC.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPQ)
  have hcomap : QC.comap fBC = Q₀ := by
    show ((Q₀.map (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}))).map
      (Ideal.Quotient.mk P)).comap ((Ideal.Quotient.mk P).comp
        (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}))) = Q₀
    rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.2 hPQ,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.2 hIQ]
  obtain ⟨hker, κ, _, ⟨α⟩⟩ := logConeBase_equiv hS
  have : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := hker
  have : IsIntegrallyClosed (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :=
    logConeNsat_mvPolynomial_isIntegrallyClosed α _
  have hfin : ((Ideal.Quotient.mk P).comp (logConeMap x Y e N nY nE)).Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
      (logConeMap_finite hS)
  let _ : Algebra (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (logConeMap x Y e N nY nE)).toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE ⧸ P) := ⟨fun z => hfin.to_isIntegral z⟩
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE ⧸ P)) := by
    rw [RingHom.injective_iff_map_eq_zero]
    intro r hr
    have hr' : r ∈ P.comap (logConeMap x Y e N nY nE) := by
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
      exact hr
    rw [logCone_minimalPrimes_comap hS P hPmin] at hr'
    exact (Submodule.mem_bot _).1 hr'
  have := (faithfulSMul_iff_algebraMap_injective
    (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE ⧸ P)).2 hinj
  have hht := LargeCharacteristic.dimensionFormula_height_eq_under
    (R := MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) QC
  have hgen : ∀ j ∈ J, logConeNsat_gen x Y e N nY nE j ∈
      QC.under (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) := by
    intro j hj
    show (Ideal.Quotient.mk P) (logConeMap x Y e N nY nE (logConeNsat_gen x Y e N nY nE j)) ∈ QC
    rw [logConeNsat_map_gen]
    have h1 : fBC (logVertexE x Y e N nY nE j) ∈ QC := by
      rw [← Ideal.mem_comap, hcomap]
      exact hJ j hj
    exact h1
  have hq0 : ((J.card : ℕ) : ℕ∞) ≤ QC.height := by
    rw [hht]
    exact (logConeNsat_height_ker_psi hS J).trans
      (Ideal.height_mono (logConeNsat_ker_psi_le hS J _ hgen))
  have : (RingHom.ker fBC).IsPrime := RingHom.ker_isPrime fBC
  obtain ⟨P₀, hP₀min, hP₀le⟩ := Ideal.exists_minimalPrimes_le
    (I := (⊥ : Ideal (logVertexAlgebra x Y e N nY nE))) (J := RingHom.ker fBC) bot_le
  have : P₀.IsPrime := hP₀min.1.1
  have hTP₀ : logVertexT x Y e N nY nE ∉ P₀ := fun h =>
    Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP₀min) h
      (logConeNsat_T_nonZeroDivisor x Y e N nY nE)
  have hfT : fBC (logVertexT x Y e N nY nE) = 0 := by
    show Ideal.Quotient.mk P (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (logVertexT x Y e N nY nE)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hlow := logConeNsat_height_succ_le fBC hfBC P₀ (fun z hz => by
    have hTz : logVertexT x Y e N nY nE ∈ z.comap fBC := by
      rw [Ideal.mem_comap, hfT]
      exact zero_mem _
    refine lt_of_le_of_ne (hP₀le.trans fun r hr => ?_) fun heq => hTP₀ (heq ▸ hTz)
    rw [Ideal.mem_comap, RingHom.mem_ker.1 hr]
    exact zero_mem _) QC J.card hq0
  rwa [hcomap] at hlow

theorem logCone_saturation_le (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (J : Finset (Fin s)) (Q : Ideal (logVertexAlgebra x Y e N nY nE)) [Q.IsPrime]
    (hT : logVertexT x Y e N nY nE ∈ Q) (hJ : ∀ j ∈ J, logVertexE x Y e N nY nE j ∈ Q) :
    (Ideal.span ((fun j => Laurent.monomial (fun _ => (0 : ℤ)) (e j)) '' (J : Set (Fin s)))).comap
      (logVertexAlgebra x Y e N nY nE).val ≤ Q := by
  classical
  have := hS.germ.isNoetherianRing
  have hadj : Algebra.FiniteType D (logVertexAlgebra x Y e N nY nE) :=
    Algebra.FiniteType.adjoin_of_finite (((Set.finite_singleton _).union (Set.finite_range _)).union
      (Set.finite_range _) |>.union (Set.finite_range _))
  have : IsNoetherianRing (logVertexAlgebra x Y e N nY nE) :=
    Algebra.FiniteType.isNoetherianRing D _
  have hspan : Ideal.span ((J.image (logVertexE x Y e N nY nE) : Finset _) :
      Set (logVertexAlgebra x Y e N nY nE)) ≤ Q := by
    rw [Ideal.span_le]
    intro z hz
    rw [Finset.coe_image] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    exact hJ j hj
  obtain ⟨Q₀, hQ₀min, hQ₀Q⟩ := Ideal.exists_minimalPrimes_le hspan
  have : Q₀.IsPrime := hQ₀min.1.1
  have hE : ∀ j ∈ J, logVertexE x Y e N nY nE j ∈ Q₀ := fun j hj =>
    hQ₀min.1.2 (Ideal.subset_span (by rw [Finset.coe_image]; exact ⟨j, hj, rfl⟩))
  have hT₀ : logVertexT x Y e N nY nE ∉ Q₀ := by
    intro hT₀
    have h1 := logConeNsat_height_lower hS J Q₀ hT₀ hE
    have h2 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ₀min
    have h3 : (((J.image (logVertexE x Y e N nY nE)).card : ℕ) : ℕ∞) ≤ ((J.card : ℕ) : ℕ∞) := by
      exact_mod_cast Finset.card_image_le
    have h5 : J.card + 1 ≤ J.card := by exact_mod_cast h1.trans (h2.trans h3)
    omega
  exact (logConeNsat_sat_le x Y e N nY nE J Q₀ hT₀ hE).trans hQ₀Q

def logConeRestrict (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) :
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →+*
      MvPowerSeries (Fin a) (logConeBase x Y e N nY nE) :=
  (MvPolynomial.aeval fun v : LogConeVar a nE => match v with
    | Sum.inl j => (MvPowerSeries.X j : MvPowerSeries (Fin a) (logConeBase x Y e N nY nE))
    | Sum.inr _ => 0).toRingHom

end Cone

end LargeCharacteristic.Mixed

end
