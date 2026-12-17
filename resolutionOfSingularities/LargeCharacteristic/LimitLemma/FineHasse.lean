import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.TaylorExistence
import LargeCharacteristic.LimitLemma.FineHasseSeries
import LargeCharacteristic.LimitLemma.FineHasseLink

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

private theorem fineHasse_linearPart_mul_eq_zero {σ k : Type*} [Field k]
    {a b : MvPowerSeries σ k} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    linearPart (a * b) = 0 := by
  funext t
  simp only [linearPart, Pi.zero_apply]
  apply MvPowerSeries.coeff_of_lt_order
  have h1 : (1 : ℕ∞) ≤ a.order := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 ha
  have h2 : (1 : ℕ∞) ≤ b.order := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 hb
  calc (((Finsupp.single t 1 : σ →₀ ℕ).degree : ℕ) : ℕ∞) = 1 := by simp
    _ < 1 + 1 := by norm_num
    _ ≤ a.order + b.order := add_le_add h1 h2
    _ ≤ (a * b).order := MvPowerSeries.le_order_mul

private theorem fineHasse_familyMonomial_mem {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {c : σ →₀ ℕ} (hc : c ≠ 0) :
    constantCoeff (familyMonomial C.Y c) = 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, c s ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (Finsupp.ext h)
  have hm : familyMonomial C.Y c ∈ seriesMaximalIdeal σ k := by
    unfold familyMonomial
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (C.isParameters.mem_maximalIdeal s) _ (Nat.pos_of_ne_zero hs))
  exact mem_seriesMaximalIdeal.1 hm

open Classical in

private theorem fineHasse_linearPart_mem_span {σ k : Type*} [Fintype σ] [Field k]
    (Ce : Centre σ k) {t : ℝ} (ht : 0 < t) {g : MvPowerSeries σ k}
    (hg : g ∈ Ce.ideal t) :
    linearPart g ∈ Submodule.span k
      (((Finset.univ.filter fun i => t ≤ Ce.w i).image fun i => linearPart (Ce.Y i) :
        Finset (σ → k)) : Set (σ → k)) := by
  classical
  set W := Submodule.span k
      (((Finset.univ.filter fun i => t ≤ Ce.w i).image fun i => linearPart (Ce.Y i) :
        Finset (σ → k)) : Set (σ → k)) with hW
  let J : Ideal (MvPowerSeries σ k) :=
    { carrier := {g | constantCoeff g = 0 ∧ linearPart g ∈ W}
      add_mem' := by
        rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
        refine ⟨by simp [ha0, hb0], ?_⟩
        have : linearPart (a + b) = linearPart a + linearPart b :=
          (linearPartMap σ k).map_add a b
        rw [this]
        exact W.add_mem ha1 hb1
      zero_mem' := by
        refine ⟨by simp, ?_⟩
        have : linearPart (0 : MvPowerSeries σ k) = 0 :=
          (linearPartMap σ k).map_zero
        rw [this]
        exact W.zero_mem
      smul_mem' := by
        rintro c b ⟨hb0, hb1⟩
        refine ⟨by simp [smul_eq_mul, hb0], ?_⟩
        have hsplit : c • b = constantCoeff c • b + (c - C (constantCoeff c)) * b := by
          rw [smul_eq_mul, MvPowerSeries.smul_eq_C_mul]
          ring
        have h0 : linearPart ((c - C (constantCoeff c)) * b) = 0 :=
          fineHasse_linearPart_mul_eq_zero (by simp) hb0
        have hl : linearPart (c • b) = constantCoeff c • linearPart b := by
          rw [hsplit]
          have := (linearPartMap σ k).map_add (constantCoeff c • b)
            ((c - C (constantCoeff c)) * b)
          simp only [linearPartMap_apply] at this
          rw [this, h0, add_zero]
          exact (linearPartMap σ k).map_smul (constantCoeff c) b
        rw [hl]
        exact W.smul_mem _ hb1 }
  have hle : Ce.ideal t ≤ J := by
    rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hb
      linarith
    refine ⟨fineHasse_familyMonomial_mem Ce hb0, ?_⟩
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
      by_contra h
      push Not at h
      exact hb0 (Finsupp.ext h)
    by_cases hbs : b = Finsupp.single s 1
    · subst hbs
      rw [familyMonomial_single]
      rw [exponentWeight_single] at hb
      exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, by simpa using hb, rfl⟩))
    · have hle1 : Finsupp.single s 1 ≤ b := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 hs
      have hne : b - Finsupp.single s 1 ≠ 0 := by
        intro h
        apply hbs
        have := tsub_add_cancel_of_le hle1
        rw [h, zero_add] at this
        exact this.symm
      have hsplit : familyMonomial Ce.Y b =
          familyMonomial Ce.Y (Finsupp.single s 1) * familyMonomial Ce.Y (b - Finsupp.single s 1) := by
        rw [← familyMonomial_add, add_tsub_cancel_of_le hle1]
      rw [hsplit, fineHasse_linearPart_mul_eq_zero (fineHasse_familyMonomial_mem Ce
        (Finsupp.single_ne_zero.2 one_ne_zero)) (fineHasse_familyMonomial_mem Ce hne)]
      exact W.zero_mem
  exact (hle hg).2

private theorem fineHasse_sum_le_sum_of_card_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ∀ (s : Finset ι) (u : Finset κ),
      (∀ t : ℝ, 0 < t → (s.filter fun x => t ≤ f x).card ≤ (u.filter fun x => t ≤ g x).card) →
        ∑ x ∈ s, f x ≤ ∑ x ∈ u, g x := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro u hcard
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using Finset.sum_nonneg fun x _ => hg x
    obtain ⟨l0, hl0, hmax⟩ := Finset.exists_max_image s f hs
    rcases (hf l0).lt_or_eq with hpos | hzero
    · have h1 := hcard (f l0) hpos
      have hmem : l0 ∈ s.filter fun x => f l0 ≤ f x := by simp [hl0]
      have hne : (u.filter fun x => f l0 ≤ g x).Nonempty := by
        rw [← Finset.card_pos]
        exact lt_of_lt_of_le (Finset.card_pos.2 ⟨l0, hmem⟩) h1
      obtain ⟨x1, hx1⟩ := hne
      rw [Finset.mem_filter] at hx1
      obtain ⟨i0, hi0, gmax⟩ := Finset.exists_max_image u g ⟨x1, hx1.1⟩
      have hgi0 : f l0 ≤ g i0 := hx1.2.trans (gmax x1 hx1.1)
      have hrec := ih (s.erase l0) (Finset.erase_ssubset hl0) (u.erase i0) (by
        intro t ht
        rw [Finset.filter_erase, Finset.filter_erase]
        by_cases htl : t ≤ f l0
        · rw [Finset.card_erase_of_mem (by simp [hl0, htl]),
            Finset.card_erase_of_mem (by simp [hi0, htl.trans hgi0])]
          exact Nat.sub_le_sub_right (hcard t ht) 1
        · push Not at htl
          have : (s.filter fun x => t ≤ f x) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx
            exact not_le.2 (lt_of_le_of_lt (hmax x hx) htl)
          simp [this])
      rw [← Finset.add_sum_erase s f hl0, ← Finset.add_sum_erase u g hi0]
      exact add_le_add hgi0 hrec
    · have : ∀ x ∈ s, f x = 0 := fun x hx => le_antisymm (hzero ▸ hmax x hx) (hf x)
      rw [Finset.sum_eq_zero this]
      exact Finset.sum_nonneg fun x _ => hg x

theorem recentred_facts {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) (be : Fin n → ℝ)
    (hbe0 : ∀ l, 0 ≤ be l) (hbe : ∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l)) (l : Fin n) :
    (0 < be l → S.recentred Xc l = S.io (Xc l)) ∧
      ENNReal.ofReal (be l) ≤ S.centre.value (S.recentred Xc l) := by
  have key : 0 < be l → S.recentred Xc l = S.io (Xc l) := by
    intro hpos
    have hv : (0 : ℝ≥0∞) < S.centre.value (S.io (Xc l)) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpos) (hbe l)
    obtain ⟨a, ha, hlt⟩ : ∃ a : ℝ≥0, S.io (Xc l) ∈ S.centre.ideal a ∧ (0 : ℝ≥0∞) < a := by
      simpa [Centre.value, lt_iSup_iff] using hv
    have ha0 : (0 : ℝ) < a := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hlt)
    have hm := S.centre.ideal_le_seriesMaximalIdeal ha0 ha
    rw [mem_seriesMaximalIdeal] at hm
    simp [recentred, ev, hm]
  refine ⟨key, ?_⟩
  rcases (hbe0 l).lt_or_eq with h | h
  · rw [key h]
    exact hbe l
  · rw [← h]
    simp

theorem card_be_le_card_w {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) (be : Fin n → ℝ)
    (hbe0 : ∀ l, 0 ≤ be l) (hbe : ∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l)) (t : ℝ) :
    (Finset.univ.filter fun l => t ≤ be l).card ≤
      (Finset.univ.filter fun i => t ≤ S.centre.w i).card ∧
      ∑ l, be l ≤ ∑ i, S.centre.w i := by
  classical
  have hcount : ∀ t : ℝ, 0 < t → (Finset.univ.filter fun l => t ≤ be l).card ≤
      (Finset.univ.filter fun i => t ≤ S.centre.w i).card := by
    intro t ht
    set L := Finset.univ.filter fun l => t ≤ be l with hL
    set W := Submodule.span S.K'
      (((Finset.univ.filter fun i => t ≤ S.centre.w i).image
        fun i => linearPart (S.centre.Y i) : Finset (Fin n → S.K')) : Set (Fin n → S.K'))
    have hpar := S.isParameters_recentred hX
    have hmemW : ∀ l : L, linearPart (S.recentred Xc l) ∈ W := by
      rintro ⟨l, hl⟩
      rw [hL, Finset.mem_filter] at hl
      have hv : ENNReal.ofReal t ≤ S.centre.value (S.recentred Xc l) :=
        (ENNReal.ofReal_le_ofReal hl.2).trans (S.recentred_facts hX be hbe0 hbe l).2
      obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable S.centre.Y).1
        S.centre.isParameters
      have hmem : S.recentred Xc l ∈ S.centre.ideal t := by
        rw [S.centre.mem_ideal_iff hφ]
        intro b hb
        rw [S.centre.value_eq_iInf hφ] at hv
        have := le_iInf₂_iff.1 hv b hb
        exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun s _ =>
          mul_nonneg (Nat.cast_nonneg _) (S.centre.nonneg s))).1 this
      exact fineHasse_linearPart_mem_span S.centre ht hmem
    let v : L → W := fun l => ⟨linearPart (S.recentred Xc l), hmemW l⟩
    have hli : LinearIndependent S.K' v := by
      apply LinearIndependent.of_comp W.subtype
      exact hpar.linearIndependent.comp (fun l : L => (l : Fin n)) Subtype.val_injective
    calc L.card = Fintype.card L := (Fintype.card_coe L).symm
      _ ≤ Module.finrank S.K' W := hli.fintype_card_le_finrank
      _ ≤ _ := finrank_span_finset_le_card _
      _ ≤ _ := Finset.card_image_le
  refine ⟨?_, ?_⟩
  · rcases le_or_gt t 0 with ht | ht
    · have : (Finset.univ.filter fun i => t ≤ S.centre.w i) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => ht.trans (S.centre.nonneg i)
      rw [this]
      exact Finset.card_le_univ _
    · exact hcount t ht
  · exact fineHasse_sum_le_sum_of_card_le be S.centre.w hbe0 S.centre.nonneg _ _ hcount

theorem nuK_le_nuK_hasseDeriv_single {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l) (be : Fin n → ℝ)
    (hbe0 : ∀ l, 0 ≤ be l) (hbe : ∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l)) (i : Fin n)
    (s : ℕ) (g : S.Lam) :
    S.nuK g ≤ S.nuK (φ (hasseDerivRing (Finsupp.single i s) (φ.symm g))) +
      ENNReal.ofReal (s * (be i + 2 * (∑ l, S.centre.w l - ∑ l, be l))) := by
  obtain ⟨Tr, -, h2, h3⟩ := S.fineHasseLink_hasse hX φ hφ i
  have key := h3 be hbe0 (fun l => (S.recentred_facts hX be hbe0 hbe l).2)
    (sub_nonneg.2 (S.card_be_le_card_w hX be hbe0 hbe 0).2) (S.io g) s
  rw [h2, PowerSeries.coeff_map, PowerSeries.coeff_mk] at key
  exact key

theorem exists_hasseTranslation {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l) (i : Fin n) :
    ∃ Tr : S.BB →+* PowerSeries S.BB, (∀ g, PowerSeries.constantCoeff (Tr g) = g) ∧
      (∀ g : S.Lam, Tr (S.io g) = PowerSeries.map S.io
        (PowerSeries.mk fun s => φ (hasseDerivRing (Finsupp.single i s) (φ.symm g)))) ∧
      ∀ be : Fin n → ℝ, (∀ l, 0 ≤ be l) → (∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l)) →
        ∀ (g : S.BB) (s : ℕ), S.centre.value g ≤ S.centre.value (PowerSeries.coeff s (Tr g)) +
          ENNReal.ofReal (s * (be i + 2 * (∑ l, S.centre.w l - ∑ l, be l))) := by
  obtain ⟨Tr, h1, h2, h3⟩ := S.fineHasseLink_hasse hX φ hφ i
  exact ⟨Tr, h1, h2, fun be hbe0 hbe g s => h3 be hbe0
    (fun l => (S.recentred_facts hX be hbe0 hbe l).2)
    (sub_nonneg.2 (S.card_be_le_card_w hX be hbe0 hbe 0).2) g s⟩

def pBasisDeriv {ι : Type*} (B : ι → S.k) (i₀ : ι) (s : ℕ) (g : S.Lam) : S.Lam :=
  fun e => PowerSeries.mk fun m =>
    coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ s)
      (taylorMap B {i₀} (PowerSeries.coeff m (coeff e g)))

private def fineHasse_unitEmb {ι : Type*} (i₀ : ι) : Unit ↪ ({i₀} : Set ι) :=
  ⟨fun _ => ⟨i₀, Set.mem_singleton i₀⟩, fun _ _ _ => Subsingleton.elim _ _⟩

private def fineHasse_taylor1 {ι : Type*} (B : ι → S.k) (i₀ : ι) : S.k →+* PowerSeries S.k :=
  (MvPowerSeries.killCompl (R := S.k) (fineHasse_unitEmb i₀)).toRingHom.comp (taylorMap B {i₀})

private theorem fineHasse_coeff_taylor1 {ι : Type*} (B : ι → S.k) (i₀ : ι) (c : S.k) (s : ℕ) :
    PowerSeries.coeff s (fineHasse_taylor1 S B i₀ c) =
      coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ s) (taylorMap B {i₀} c) := by
  rw [PowerSeries.coeff_def (s := Finsupp.single () s) (by simp)]
  simp only [fineHasse_taylor1, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPowerSeries.coeff_killCompl, Finsupp.embDomain_single]
  rfl

private def fineHasse_taylorO {ι : Type*} (B : ι → S.k) (i₀ : ι) :
    PowerSeries S.k →+* PowerSeries (PowerSeries S.k) :=
  FineHasseSeries.coefMap Unit (fineHasse_taylor1 S B i₀)

private def fineHasse_taylorLam {ι : Type*} (B : ι → S.k) (i₀ : ι) :
    S.Lam →+* PowerSeries S.Lam :=
  FineHasseSeries.coefMap (Fin n) (fineHasse_taylorO S B i₀)

private theorem fineHasse_coeff_taylorLam {ι : Type*} (B : ι → S.k) (i₀ : ι) (g : S.Lam)
    (s : ℕ) : PowerSeries.coeff s (fineHasse_taylorLam S B i₀ g) = S.pBasisDeriv B i₀ s g := by
  ext e m
  rw [fineHasse_taylorLam, FineHasseSeries.coeff_coeff_coefMap]
  have h1 : coeff e (S.pBasisDeriv B i₀ s g) = PowerSeries.mk fun m =>
      coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ s)
        (taylorMap B {i₀} (PowerSeries.coeff m (coeff e g))) := rfl
  rw [h1, PowerSeries.coeff_mk, ← fineHasse_coeff_taylor1]
  rw [PowerSeries.coeff_def (s := Finsupp.single () m) (by simp), fineHasse_taylorO,
    FineHasseSeries.coeff_coeff_coefMap, ← PowerSeries.coeff_def (s := Finsupp.single () m) (n := m) (by simp)]

theorem exists_pBasisTranslationLam [Fact p.Prime] {ι : Type*} {B : ι → S.k} (hB : IsPBasis p B)
    (i₀ : ι) :
    ∃ Tr : S.Lam →+* PowerSeries S.Lam, (∀ g, PowerSeries.constantCoeff (Tr g) = g) ∧
      ∀ (g : S.Lam) (s : ℕ), PowerSeries.coeff s (Tr g) = S.pBasisDeriv B i₀ s g := by
  refine ⟨fineHasse_taylorLam S B i₀, fun g => ?_, fineHasse_coeff_taylorLam S B i₀⟩
  have hT := taylorMap_isTaylorMap_of_isPBasis hB {i₀}
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, fineHasse_coeff_taylorLam]
  ext e m
  have h1 : coeff e (S.pBasisDeriv B i₀ 0 g) = PowerSeries.mk fun m =>
      coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ 0)
        (taylorMap B {i₀} (PowerSeries.coeff m (coeff e g))) := rfl
  rw [h1, PowerSeries.coeff_mk, Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    hT.constantCoeff_apply]

private theorem fineHasse_ev_eq_zero {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (be : Fin n → ℝ) (hbe0 : ∀ l, 0 ≤ be l) (hbe : ∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l))
    (l : Fin n) (hl : 0 < be l) : S.ev (Xc l) = 0 := by
  have h := (S.recentred_facts hX be hbe0 hbe l).1 hl
  rw [recentred, sub_eq_self] at h
  have := congrArg constantCoeff h
  simpa using this

private theorem fineHasse_pbasis [Fact p.Prime] {ι : Type*} {B : ι → S.k} (hB : IsPBasis p B)
    (i₀ : ι) {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l) :
    ∃ Tr : S.BB →+* PowerSeries S.BB,
      (∀ g, PowerSeries.constantCoeff (Tr g) = g) ∧
      (∀ c : S.K', ∃ f : PowerSeries S.K', Tr (C c) = PowerSeries.map C f) ∧
      (∀ g : S.Lam, Tr (S.io g) =
        PowerSeries.map S.io (PowerSeries.mk fun s => φ (S.pBasisDeriv B i₀ s (φ.symm g)))) ∧
      (∀ (g : S.BB) (s : ℕ), S.centre.value g ≤
        S.centre.value (PowerSeries.coeff s (Tr g)) + ENNReal.ofReal (s * S.maxWeight)) ∧
      ∀ be : Fin n → ℝ, (∀ l, 0 ≤ be l) → (∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l)) →
        ∀ (g : S.BB) (s : ℕ), S.centre.value g ≤ S.centre.value (PowerSeries.coeff s (Tr g)) +
          ENNReal.ofReal (s * (2 * (∑ l, S.centre.w l - ∑ l, be l))) := by
  obtain ⟨Tr, h1, h2, h3, h4, h5⟩ := S.fineHasseLink_pbasis hB i₀ hX φ hφ
  refine ⟨Tr, h1, h2, fun g => ?_, h4, fun be hbe0 hbe g s => h5 be hbe0
    (fun l => (S.recentred_facts hX be hbe0 hbe l).2)
    (fun l hl => S.fineHasse_ev_eq_zero hX be hbe0 hbe l hl)
    (sub_nonneg.2 (S.card_be_le_card_w hX be hbe0 hbe 0).2) g s⟩
  rw [h3 g]
  congr 2
  funext s
  have hlam : FineHasseSeries.coefMap (Fin n) (S.fineHasseTaylor_O B i₀) =
      fineHasse_taylorLam S B i₀ := rfl
  rw [hlam, fineHasse_coeff_taylorLam]

theorem nuK_le_nuK_pBasisDeriv [Fact p.Prime] {ι : Type*} {B : ι → S.k} (hB : IsPBasis p B)
    (i₀ : ι) {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l) (be : Fin n → ℝ)
    (hbe0 : ∀ l, 0 ≤ be l) (hbe : ∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l)) (s : ℕ)
    (g : S.Lam) :
    S.nuK g ≤ S.nuK (φ (S.pBasisDeriv B i₀ s (φ.symm g))) +
      ENNReal.ofReal (s * (2 * (∑ l, S.centre.w l - ∑ l, be l))) := by
  obtain ⟨Tr, -, -, h3, -, h5⟩ := S.fineHasse_pbasis hB i₀ hX φ hφ
  have key := h5 be hbe0 hbe (S.io g) s
  rw [h3, PowerSeries.coeff_map, PowerSeries.coeff_mk] at key
  exact key

theorem nuK_le_nuK_pBasisDeriv_maxWeight [Fact p.Prime] {ι : Type*} {B : ι → S.k}
    (hB : IsPBasis p B) (i₀ : ι) {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l) (s : ℕ) (g : S.Lam) :
    S.nuK g ≤ S.nuK (φ (S.pBasisDeriv B i₀ s (φ.symm g))) +
      ENNReal.ofReal (s * S.maxWeight) := by
  obtain ⟨Tr, -, -, h3, h4, -⟩ := S.fineHasse_pbasis hB i₀ hX φ hφ
  have key := h4 (S.io g) s
  rw [h3, PowerSeries.coeff_map, PowerSeries.coeff_mk] at key
  exact key

theorem exists_pBasisTranslation [Fact p.Prime] {ι : Type*} {B : ι → S.k} (hB : IsPBasis p B)
    (i₀ : ι) {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l) :
    ∃ Tr : S.BB →+* PowerSeries S.BB,
      (∀ g, PowerSeries.constantCoeff (Tr g) = g) ∧
      (∀ c : S.K', ∃ f : PowerSeries S.K', Tr (C c) = PowerSeries.map C f) ∧
      (∀ g : S.Lam, Tr (S.io g) =
        PowerSeries.map S.io (PowerSeries.mk fun s => φ (S.pBasisDeriv B i₀ s (φ.symm g)))) ∧
      (∀ (g : S.BB) (s : ℕ), S.centre.value g ≤
        S.centre.value (PowerSeries.coeff s (Tr g)) + ENNReal.ofReal (s * S.maxWeight)) ∧
      ∀ be : Fin n → ℝ, (∀ l, 0 ≤ be l) → (∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l)) →
        ∀ (g : S.BB) (s : ℕ), S.centre.value g ≤ S.centre.value (PowerSeries.coeff s (Tr g)) +
          ENNReal.ofReal (s * (2 * (∑ l, S.centre.w l - ∑ l, be l))) := by
  exact S.fineHasse_pbasis hB i₀ hX φ hφ

end Setting

end LimitLemma

end LargeCharacteristic

end
