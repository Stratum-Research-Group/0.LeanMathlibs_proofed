import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import LargeCharacteristic.RealValuation
import LargeCharacteristic.Foundations.Cohen

noncomputable section

namespace LargeCharacteristic.Mixed

open IsLocalRing

section Monomial

variable {R : Type*} [CommRing R] {n : ℕ}

def regularMonomialIdeal (z : Fin n → R) (w : Fin n → ℝ) (a : ℝ) : Ideal R :=
  Ideal.span {g | ∃ β : Fin n → ℕ, a ≤ ∑ i, (β i : ℝ) * w i ∧ g = ∏ i, z i ^ β i}

def regularMonomialIdealGT (z : Fin n → R) (w : Fin n → ℝ) (a : ℝ) : Ideal R :=
  Ideal.span {g | ∃ β : Fin n → ℕ, a < ∑ i, (β i : ℝ) * w i ∧ g = ∏ i, z i ^ β i}

private def regularMonomial_mono (z : Fin n → R) (β : Fin n → ℕ) : R := ∏ i, z i ^ β i

private def regularMonomial_wt (w : Fin n → ℝ) (β : Fin n → ℕ) : ℝ := ∑ i, (β i : ℝ) * w i

private def regularMonomial_span (z : Fin n → R) (P : (Fin n → ℕ) → Prop) : Ideal R :=
  Ideal.span {g | ∃ β, P β ∧ g = regularMonomial_mono z β}

private theorem regularMonomial_ideal_eq (z : Fin n → R) (w : Fin n → ℝ) (a : ℝ) :
    regularMonomialIdeal z w a =
      regularMonomial_span z (fun β => a ≤ regularMonomial_wt w β) := rfl

private theorem regularMonomial_idealGT_eq (z : Fin n → R) (w : Fin n → ℝ) (a : ℝ) :
    regularMonomialIdealGT z w a =
      regularMonomial_span z (fun β => a < regularMonomial_wt w β) := rfl

private theorem regularMonomial_mono_add (z : Fin n → R) (β γ : Fin n → ℕ) :
    regularMonomial_mono z (β + γ) = regularMonomial_mono z β * regularMonomial_mono z γ := by
  simp [regularMonomial_mono, pow_add, Finset.prod_mul_distrib]

private theorem regularMonomial_wt_add (w : Fin n → ℝ) (β γ : Fin n → ℕ) :
    regularMonomial_wt w (β + γ) = regularMonomial_wt w β + regularMonomial_wt w γ := by
  simp [regularMonomial_wt, add_mul, Finset.sum_add_distrib]

private theorem regularMonomial_mono_single (z : Fin n → R) (i : Fin n) :
    regularMonomial_mono z (Pi.single i 1) = z i := by
  classical
  simp [regularMonomial_mono, Pi.single_apply]

private theorem regularMonomial_wt_single (w : Fin n → ℝ) (i : Fin n) :
    regularMonomial_wt w (Pi.single i 1) = w i := by
  classical
  simp [regularMonomial_wt, Pi.single_apply]

private theorem regularMonomial_mono_zero (z : Fin n → R) : regularMonomial_mono z 0 = 1 := by
  simp [regularMonomial_mono]

private theorem regularMonomial_wt_zero (w : Fin n → ℝ) : regularMonomial_wt w 0 = 0 := by
  simp [regularMonomial_wt]

private theorem regularMonomial_mem_span {z : Fin n → R} {P : (Fin n → ℕ) → Prop}
    {β : Fin n → ℕ} (h : P β) : regularMonomial_mono z β ∈ regularMonomial_span z P :=
  Ideal.subset_span ⟨β, h, rfl⟩

private theorem regularMonomial_span_mono {z : Fin n → R} {P Q : (Fin n → ℕ) → Prop}
    (h : ∀ β, P β → Q β) : regularMonomial_span z P ≤ regularMonomial_span z Q :=
  Ideal.span_mono (fun _ ⟨β, hβ, hg⟩ => ⟨β, h β hβ, hg⟩)

private theorem regularMonomial_mem_span_iff {z : Fin n → R} {P : (Fin n → ℕ) → Prop} {g : R} :
    g ∈ regularMonomial_span z P ↔ ∃ (Γ : Finset (Fin n → ℕ)) (r : (Fin n → ℕ) → R),
      (∀ γ ∈ Γ, P γ) ∧ g = ∑ γ ∈ Γ, r γ * regularMonomial_mono z γ := by
  classical
  constructor
  · intro hg
    obtain ⟨N, f, v, hv⟩ := Submodule.mem_span_set'.mp hg
    choose β hβ using fun j => (v j).2
    refine ⟨Finset.univ.image β, fun γ => ∑ j ∈ Finset.univ.filter (fun j => β j = γ), f j,
      ?_, ?_⟩
    · intro γ hγ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hγ
      exact (hβ j).1
    · rw [← hv]
      calc ∑ j, f j • (v j : R) = ∑ j, f j * regularMonomial_mono z (β j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [smul_eq_mul, (hβ j).2]
        _ = ∑ γ ∈ Finset.univ.image β, ∑ j ∈ Finset.univ.filter (fun j => β j = γ),
              f j * regularMonomial_mono z (β j) :=
            (Finset.sum_fiberwise_of_maps_to
              (fun j _ => Finset.mem_image_of_mem β (Finset.mem_univ j)) _).symm
        _ = _ := by
            refine Finset.sum_congr rfl (fun γ _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [(Finset.mem_filter.mp hj).2]
  · rintro ⟨Γ, r, hΓ, rfl⟩
    exact Ideal.sum_mem _ (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span (hΓ γ hγ)))

private theorem regularMonomial_mul_mem {z : Fin n → R} {P Q T : (Fin n → ℕ) → Prop}
    (hT : ∀ γ δ, P γ → Q δ → T (γ + δ)) {g h : R} (hg : g ∈ regularMonomial_span z P)
    (hh : h ∈ regularMonomial_span z Q) : g * h ∈ regularMonomial_span z T := by
  obtain ⟨Γ, r, hΓ, rfl⟩ := regularMonomial_mem_span_iff.mp hg
  obtain ⟨Δ, s, hΔ, rfl⟩ := regularMonomial_mem_span_iff.mp hh
  rw [Finset.sum_mul_sum]
  refine Ideal.sum_mem _ (fun γ hγ => Ideal.sum_mem _ (fun δ hδ => ?_))
  have : r γ * regularMonomial_mono z γ * (s δ * regularMonomial_mono z δ) =
      (r γ * s δ) * regularMonomial_mono z (γ + δ) := by
    rw [regularMonomial_mono_add]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (regularMonomial_mem_span (hT γ δ (hΓ γ hγ) (hΔ δ hδ)))

private theorem regularMonomial_mul_mono_mem {z : Fin n → R} {Q : (Fin n → ℕ) → Prop}
    {β : Fin n → ℕ} (hQ : ∀ i, Q (β + Pi.single i 1)) {r : R}
    (hr : r ∈ Ideal.span (Set.range z)) : r * regularMonomial_mono z β ∈ regularMonomial_span z Q := by
  obtain ⟨e, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hr
  rw [Finset.sum_mul]
  refine Ideal.sum_mem _ (fun i _ => ?_)
  have : e i * z i * regularMonomial_mono z β = e i * regularMonomial_mono z (β + Pi.single i 1) := by
    rw [regularMonomial_mono_add, regularMonomial_mono_single]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (regularMonomial_mem_span (hQ i))

private theorem regularMonomial_spanFinrank_le {S : Type*} [CommRing S] {m : ℕ} (f : Fin m → S) :
    (Ideal.span (Set.range f)).spanFinrank ≤ m := by
  classical
  have hfs : Set.range f = ↑(Finset.univ.image f) := by simp
  calc _ ≤ (Set.range f).ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
    _ = (Finset.univ.image f).card := by rw [hfs, Set.ncard_coe_finset]
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

section Quotient

open scoped Pointwise

variable [IsRegularLocalRing R] {m : ℕ}

private theorem regularMonomial_last_mem (z : Fin (m + 1) → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) : z (Fin.last m) ∈ maximalIdeal R :=
  hz ▸ Ideal.subset_span ⟨_, rfl⟩

private theorem regularMonomial_quot_local (z : Fin (m + 1) → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) :
    IsLocalRing (R ⧸ Ideal.span {z (Fin.last m)}) := by
  have hIm : Ideal.span {z (Fin.last m)} ≤ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).mpr (regularMonomial_last_mem z hz)
  have hItop := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIm
  have : Nontrivial (R ⧸ Ideal.span {z (Fin.last m)}) := Ideal.Quotient.nontrivial_iff.mpr hItop
  exact .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

private theorem regularMonomial_quot_max (z : Fin (m + 1) → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {z (Fin.last m)})] :
    maximalIdeal (R ⧸ Ideal.span {z (Fin.last m)}) = Ideal.span (Set.range fun i : Fin m =>
      Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc)) := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective, ← hz,
    Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    induction i using Fin.lastCases with
    | last =>
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact zero_mem _
    | cast j => exact Ideal.subset_span ⟨j, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨z j.castSucc, ⟨_, rfl⟩, rfl⟩

private theorem regularMonomial_quot_dim (z : Fin (m + 1) → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = (m + 1 : ℕ))
    [IsLocalRing (R ⧸ Ideal.span {z (Fin.last m)})] :
    ringKrullDim (R ⧸ Ideal.span {z (Fin.last m)}) = m := by
  set I := Ideal.span {z (Fin.last m)} with hI
  have hle : (maximalIdeal (R ⧸ I)).spanFinrank ≤ m := by
    rw [regularMonomial_quot_max z hz]
    exact regularMonomial_spanFinrank_le _
  have hdimle : ringKrullDim (R ⧸ I) ≤ m :=
    (ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)).trans (by exact_mod_cast hle)
  have hdimge : ringKrullDim R ≤ ringKrullDim (R ⧸ I) + 1 := by
    have := ringKrullDim_le_ringKrullDim_quotSMulTop_succ (R := R) (regularMonomial_last_mem z hz)
    have hsm : z (Fin.last m) • (⊤ : Ideal R) = I := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    rwa [hsm] at this
  rw [hdim] at hdimge
  generalize ringKrullDim (R ⧸ I) = e at hdimle hdimge ⊢
  induction e using WithBot.recBotCoe with
  | bot => simp at hdimge
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hdimle
      have h'' : (⊤ : ℕ∞) ≤ (m : ℕ∞) := WithBot.coe_le_coe.mp h'
      exact absurd h'' (by simp)
    | coe k =>
      norm_cast at hdimle hdimge ⊢
      omega

private theorem regularMonomial_quot_regular (z : Fin (m + 1) → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = (m + 1 : ℕ)) :
    IsRegularLocalRing (R ⧸ Ideal.span {z (Fin.last m)}) := by
  have := regularMonomial_quot_local z hz
  refine _root_.IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [regularMonomial_quot_dim z hz hdim, regularMonomial_quot_max z hz]
  exact_mod_cast regularMonomial_spanFinrank_le _

private theorem regularMonomial_last_ne_zero (z : Fin (m + 1) → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = (m + 1 : ℕ)) :
    z (Fin.last m) ≠ 0 := by
  intro h0
  have hsf := _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hmax : maximalIdeal R = Ideal.span (Set.range fun i : Fin m => z i.castSucc) := by
    rw [← hz]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => rw [h0]; exact zero_mem _
      | cast j => exact Ideal.subset_span ⟨j, rfl⟩
    · exact Ideal.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
  have hle : (maximalIdeal R).spanFinrank ≤ m := by
    rw [hmax]
    exact regularMonomial_spanFinrank_le _
  rw [hdim] at hsf
  have : (maximalIdeal R).spanFinrank = m + 1 := by exact_mod_cast hsf
  omega

end Quotient

section Reduction

variable {m : ℕ}

private theorem regularMonomial_mono_castSucc (z : Fin (m + 1) → R) (γ : Fin (m + 1) → ℕ) :
    regularMonomial_mono z γ =
      regularMonomial_mono (fun i => z i.castSucc) (Fin.init γ) * z (Fin.last m) ^ γ (Fin.last m) := by
  simp [regularMonomial_mono, Fin.prod_univ_castSucc, Fin.init]

private theorem regularMonomial_wt_castSucc (w : Fin (m + 1) → ℝ) (γ : Fin (m + 1) → ℕ) :
    regularMonomial_wt w γ =
      regularMonomial_wt (fun i => w i.castSucc) (Fin.init γ) + (γ (Fin.last m) : ℝ) * w (Fin.last m) := by
  simp [regularMonomial_wt, Fin.sum_univ_castSucc, Fin.init]

private theorem regularMonomial_wt_snoc (w : Fin (m + 1) → ℝ) (β : Fin m → ℕ) :
    regularMonomial_wt w (Fin.snoc β 0) = regularMonomial_wt (fun i => w i.castSucc) β := by
  rw [regularMonomial_wt_castSucc, Fin.init_snoc, Fin.snoc_last]
  simp

private theorem regularMonomial_mono_snoc (z : Fin (m + 1) → R) (β : Fin m → ℕ) :
    regularMonomial_mono z (Fin.snoc β 0) = regularMonomial_mono (fun i => z i.castSucc) β := by
  rw [regularMonomial_mono_castSucc, Fin.init_snoc, Fin.snoc_last]
  simp

private theorem regularMonomial_snoc_init {γ : Fin (m + 1) → ℕ} (h : γ (Fin.last m) = 0) :
    (Fin.snoc (Fin.init γ) 0 : Fin (m + 1) → ℕ) = γ := by
  conv_rhs => rw [← Fin.snoc_init_self γ]
  rw [h]

private theorem regularMonomial_mk_mono (z : Fin (m + 1) → R) (γ : Fin (m + 1) → ℕ) :
    Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (regularMonomial_mono z γ) =
      if γ (Fin.last m) = 0 then
        regularMonomial_mono (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
          (Fin.init γ)
      else 0 := by
  rw [regularMonomial_mono_castSucc, map_mul, map_pow]
  have h0 : Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z (Fin.last m)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  split_ifs with h
  · rw [h, pow_zero, mul_one]
    simp [regularMonomial_mono, map_prod, map_pow]
  · rw [h0, zero_pow h, mul_zero]

private theorem regularMonomial_mk_mem (z : Fin (m + 1) → R) {P : (Fin (m + 1) → ℕ) → Prop} {g : R}
    (hg : g ∈ regularMonomial_span z P) :
    Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) g ∈ regularMonomial_span
      (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
      (fun β => P (Fin.snoc β 0)) := by
  obtain ⟨Γ, r, hΓ, rfl⟩ := regularMonomial_mem_span_iff.mp hg
  rw [map_sum]
  refine Ideal.sum_mem _ (fun γ hγ => ?_)
  rw [map_mul, regularMonomial_mk_mono]
  split_ifs with h
  · refine Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_)
    rw [regularMonomial_snoc_init h]
    exact hΓ γ hγ
  · rw [mul_zero]
    exact zero_mem _

end Reduction

section Step

variable [IsLocalRing R] {m : ℕ}

private def regularMonomial_Indep {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (z : Fin n → R)
    (w : Fin n → ℝ) : Prop :=
  ∀ (a : ℝ) (S : Finset (Fin n → ℕ)), (∀ β ∈ S, regularMonomial_wt w β = a) →
    ∀ c : (Fin n → ℕ) → R, ∑ β ∈ S, c β * regularMonomial_mono z β ∈
      regularMonomial_span z (fun γ => a < regularMonomial_wt w γ) → ∀ β ∈ S, c β ∈ maximalIdeal R

private theorem regularMonomial_level_zero (z : Fin (m + 1) → R) (w : Fin (m + 1) → ℝ)
    [IsLocalRing (R ⧸ Ideal.span {z (Fin.last m)})]
    (hQ : regularMonomial_Indep
      (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
      (fun i => w i.castSucc))
    (a : ℝ) (S : Finset (Fin (m + 1) → ℕ)) (hS : ∀ β ∈ S, regularMonomial_wt w β = a)
    (c : (Fin (m + 1) → ℕ) → R)
    (hred : Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (∑ β ∈ S, c β * regularMonomial_mono z β) ∈
      regularMonomial_span (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
        (fun β => a < regularMonomial_wt (fun i => w i.castSucc) β)) :
    ∀ β ∈ S, β (Fin.last m) = 0 → c β ∈ maximalIdeal R := by
  classical
  set mk := Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) with hmk
  set S0 := S.filter (fun β => β (Fin.last m) = 0) with hS0
  have hinj : ∀ x ∈ S0, ∀ y ∈ S0, Fin.init x = Fin.init y → x = y := by
    intro x hx y hy hxy
    rw [← regularMonomial_snoc_init (Finset.mem_filter.mp hx).2,
      ← regularMonomial_snoc_init (Finset.mem_filter.mp hy).2, hxy]
  have hsum : mk (∑ β ∈ S, c β * regularMonomial_mono z β) =
      ∑ β' ∈ S0.image Fin.init, mk (c (Fin.snoc β' 0)) *
        regularMonomial_mono (fun i => mk (z i.castSucc)) β' := by
    rw [Finset.sum_image hinj, map_sum, hS0, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [map_mul, regularMonomial_mk_mono]
    split_ifs with hβ
    · rw [regularMonomial_snoc_init hβ]
    · rw [mul_zero]
  rw [hsum] at hred
  intro β hβ hβ0
  have hβS0 : β ∈ S0 := Finset.mem_filter.mpr ⟨hβ, hβ0⟩
  have hwt : ∀ β' ∈ S0.image Fin.init,
      regularMonomial_wt (fun i => w i.castSucc) β' = a := by
    intro β' hβ'
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hβ'
    rw [← regularMonomial_wt_snoc, regularMonomial_snoc_init (Finset.mem_filter.mp hγ).2]
    exact hS γ (Finset.mem_filter.mp hγ).1
  have hmem := hQ a _ hwt _ hred (Fin.init β) (Finset.mem_image_of_mem _ hβS0)
  rw [regularMonomial_snoc_init hβ0] at hmem
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem ⊢
  exact fun hu => hmem (hu.map mk)

private theorem regularMonomial_dec_add {n : ℕ} {l : Fin n} {β : Fin n → ℕ} (h : β l ≠ 0) :
    (β - Pi.single l 1) + Pi.single l 1 = β := by
  funext i
  by_cases hi : i = l
  · subst hi
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [hi]

private theorem regularMonomial_indep_of_colon (z : Fin (m + 1) → R) (w : Fin (m + 1) → ℝ)
    (hw : ∀ i, 0 < w i) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (h0 : ∀ (a : ℝ) (S : Finset (Fin (m + 1) → ℕ)), (∀ β ∈ S, regularMonomial_wt w β = a) →
      ∀ c : (Fin (m + 1) → ℕ) → R, ∑ β ∈ S, c β * regularMonomial_mono z β ∈
        regularMonomial_span z (fun γ => a < regularMonomial_wt w γ) →
        ∀ β ∈ S, β (Fin.last m) = 0 → c β ∈ maximalIdeal R)
    (hcolon : ∀ (b : ℝ) (G : R), z (Fin.last m) * G ∈
      regularMonomial_span z (fun γ => b < regularMonomial_wt w γ) →
      G ∈ regularMonomial_span z (fun γ => b - w (Fin.last m) < regularMonomial_wt w γ)) :
    regularMonomial_Indep z w := by
  classical
  set l := Fin.last m with hl
  suffices H : ∀ (D : ℕ) (a : ℝ) (S : Finset (Fin (m + 1) → ℕ)), (∀ β ∈ S, β l ≤ D) →
      (∀ β ∈ S, regularMonomial_wt w β = a) → ∀ c : (Fin (m + 1) → ℕ) → R,
      ∑ β ∈ S, c β * regularMonomial_mono z β ∈
        regularMonomial_span z (fun γ => a < regularMonomial_wt w γ) →
      ∀ β ∈ S, c β ∈ maximalIdeal R by
    intro a S hS c h
    exact H (S.sup (fun β => β l)) a S (fun β hβ => Finset.le_sup (f := fun β => β l) hβ) hS c h
  intro D
  induction D with
  | zero =>
    intro a S hD hS c h β hβ
    exact h0 a S hS c h β hβ (Nat.le_zero.mp (hD β hβ))
  | succ D ih =>
    intro a S hD hS c h β hβ
    by_cases hβ0 : β l = 0
    · exact h0 a S hS c h β hβ hβ0
    set S1 := S.filter (fun β => β l ≠ 0) with hS1
    have hlow : ∑ β ∈ S.filter (fun β => ¬ β l ≠ 0), c β * regularMonomial_mono z β ∈
        regularMonomial_span z (fun γ => a < regularMonomial_wt w γ) := by
      refine Ideal.sum_mem _ (fun γ hγ => ?_)
      rw [Finset.mem_filter, not_not] at hγ
      refine regularMonomial_mul_mono_mem (fun i => ?_) ?_
      · rw [regularMonomial_wt_add, regularMonomial_wt_single, hS γ hγ.1]
        linarith [hw i]
      · rw [hz]
        exact h0 a S hS c h γ hγ.1 hγ.2
    have hhigh : ∑ β ∈ S1, c β * regularMonomial_mono z β ∈
        regularMonomial_span z (fun γ => a < regularMonomial_wt w γ) := by
      have := Ideal.sub_mem _ h hlow
      rwa [← Finset.sum_filter_add_sum_filter_not S (fun β => β l ≠ 0),
        add_sub_cancel_right] at this
    have hfac : ∑ β ∈ S1, c β * regularMonomial_mono z β =
        z l * ∑ β ∈ S1, c β * regularMonomial_mono z (β - Pi.single l 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun γ hγ => ?_)
      have hm : regularMonomial_mono z γ = z l * regularMonomial_mono z (γ - Pi.single l 1) := by
        have := regularMonomial_mono_add z (γ - Pi.single l 1) (Pi.single l 1)
        rw [regularMonomial_dec_add (Finset.mem_filter.mp hγ).2, regularMonomial_mono_single] at this
        rw [this]
        ring
      rw [hm]
      ring
    rw [hfac] at hhigh
    have hG := hcolon a _ hhigh
    have hinj : ∀ x ∈ S1, ∀ y ∈ S1, x - Pi.single l 1 = y - Pi.single l 1 → x = y := by
      intro x hx y hy hxy
      rw [← regularMonomial_dec_add (Finset.mem_filter.mp hx).2,
        ← regularMonomial_dec_add (Finset.mem_filter.mp hy).2, hxy]
    have key := ih (a - w l) (S1.image (fun β => β - Pi.single l 1)) ?_ ?_
      (fun β' => c (β' + Pi.single l 1)) ?_
    · have hβS1 : β ∈ S1 := Finset.mem_filter.mpr ⟨hβ, hβ0⟩
      have := key _ (Finset.mem_image_of_mem _ hβS1)
      rwa [regularMonomial_dec_add hβ0] at this
    · intro β' hβ'
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hβ'
      have := hD γ (Finset.mem_filter.mp hγ).1
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega
    · intro β' hβ'
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hβ'
      have h1 := regularMonomial_wt_add w (γ - Pi.single l 1) (Pi.single l 1)
      rw [regularMonomial_dec_add (Finset.mem_filter.mp hγ).2, regularMonomial_wt_single,
        hS γ (Finset.mem_filter.mp hγ).1] at h1
      linarith
    · rw [Finset.sum_image hinj]
      have : ∑ x ∈ S1, c (x - Pi.single l 1 + Pi.single l 1) *
          regularMonomial_mono z (x - Pi.single l 1) =
          ∑ β ∈ S1, c β * regularMonomial_mono z (β - Pi.single l 1) := by
        refine Finset.sum_congr rfl (fun γ hγ => ?_)
        rw [regularMonomial_dec_add (Finset.mem_filter.mp hγ).2]
      rw [this]
      exact hG

private theorem regularMonomial_mk_mem_gt (z : Fin (m + 1) → R) (w : Fin (m + 1) → ℝ) {a : ℝ} {g : R}
    (hg : g ∈ regularMonomial_span z (fun γ => a < regularMonomial_wt w γ)) :
    Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) g ∈
      regularMonomial_span (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
        (fun β => a < regularMonomial_wt (fun i => w i.castSucc) β) := by
  have h := regularMonomial_mk_mem z hg
  simp only [regularMonomial_wt_snoc] at h
  exact h

private theorem regularMonomial_split (z : Fin (m + 1) → R) {T : (Fin (m + 1) → ℕ) → Prop}
    {γ : Fin (m + 1) → ℕ} (hT : ∀ j : Fin m, T (γ + Pi.single j.castSucc 1)) {r : R}
    (hr : r ∈ Ideal.span (Set.range z)) : ∃ x : R,
      r * regularMonomial_mono z γ - z (Fin.last m) * (x * regularMonomial_mono z γ) ∈
        regularMonomial_span z T := by
  obtain ⟨e, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hr
  refine ⟨e (Fin.last m), ?_⟩
  rw [Fin.sum_univ_castSucc]
  have : (∑ j : Fin m, e j.castSucc * z j.castSucc + e (Fin.last m) * z (Fin.last m)) *
      regularMonomial_mono z γ - z (Fin.last m) * (e (Fin.last m) * regularMonomial_mono z γ) =
      ∑ j : Fin m, e j.castSucc * regularMonomial_mono z (γ + Pi.single j.castSucc 1) := by
    rw [add_mul, Finset.sum_mul]
    have hs : ∀ j : Fin m, e j.castSucc * z j.castSucc * regularMonomial_mono z γ =
        e j.castSucc * regularMonomial_mono z (γ + Pi.single j.castSucc 1) := by
      intro j
      rw [regularMonomial_mono_add, regularMonomial_mono_single]
      ring
    simp_rw [hs]
    ring
  rw [this]
  exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span (hT j)))

private theorem regularMonomial_exists_box {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) :
    ∃ F : Finset (Fin n → ℕ), ∀ γ, regularMonomial_wt w γ < B → γ ∈ F := by
  refine ⟨Fintype.piFinset (fun i => Finset.range (⌈B / w i⌉₊ + 1)), fun γ hγ => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  have h1 : (γ i : ℝ) * w i ≤ regularMonomial_wt w γ :=
    Finset.single_le_sum (f := fun j => (γ j : ℝ) * w j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j).le) (Finset.mem_univ i)
  have h2 : (γ i : ℝ) ≤ B / w i := by
    rw [le_div_iff₀ (hw i)]
    linarith
  exact_mod_cast h2.trans (Nat.le_ceil _)

private theorem regularMonomial_onestep (z : Fin (m + 1) → R) (w : Fin (m + 1) → ℝ)
    (hw : ∀ i, 0 < w i) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {z (Fin.last m)})]
    (hQ : regularMonomial_Indep
      (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
      (fun i => w i.castSucc))
    (δ c bl : ℝ) (Y : R) (hY1 : Y ∈ Ideal.span {z (Fin.last m)})
    (hY2 : Y ∈ regularMonomial_span z (fun γ => γ (Fin.last m) = 0 ∧
      c ≤ regularMonomial_wt w γ ∧ bl < regularMonomial_wt w γ)) :
    Y ∈ regularMonomial_span z (fun γ => γ (Fin.last m) = 0 ∧
      c + δ ≤ regularMonomial_wt w γ ∧ bl < regularMonomial_wt w γ) ∨
    ∃ γs : Fin (m + 1) → ℕ, bl < regularMonomial_wt w γs ∧ regularMonomial_wt w γs < c + δ ∧
      ∃ X ∈ regularMonomial_span z (fun γ => bl < regularMonomial_wt w γ),
        Y - z (Fin.last m) * X ∈ regularMonomial_span z (fun γ => γ (Fin.last m) = 0 ∧
          c ≤ regularMonomial_wt w γ ∧ regularMonomial_wt w γs < regularMonomial_wt w γ) := by
  classical
  obtain ⟨Γ, r, hΓ, rfl⟩ := regularMonomial_mem_span_iff.mp hY2
  by_cases hlow : ∃ γ ∈ Γ, regularMonomial_wt w γ < c + δ
  swap
  · left
    simp only [not_exists, not_and, not_lt] at hlow
    exact regularMonomial_mem_span_iff.mpr ⟨Γ, r, fun γ hγ =>
      ⟨(hΓ γ hγ).1, hlow γ hγ, (hΓ γ hγ).2.2⟩, rfl⟩
  right
  obtain ⟨γ1, hγ1, hγ1c⟩ := hlow
  have hne : Γ.Nonempty := ⟨γ1, hγ1⟩
  obtain ⟨γs, hγs, hγsmin⟩ := Finset.exists_mem_eq_inf' hne (regularMonomial_wt w)
  have hmin : ∀ γ ∈ Γ, regularMonomial_wt w γs ≤ regularMonomial_wt w γ := by
    intro γ hγ
    rw [← hγsmin]
    exact Finset.inf'_le _ hγ
  refine ⟨γs, (hΓ γs hγs).2.2, lt_of_le_of_lt (hmin γ1 hγ1) hγ1c, ?_⟩
  set b0 := regularMonomial_wt w γs with hb0
  set L0 := Γ.filter (fun γ => regularMonomial_wt w γ = b0) with hL0
  set Rest := Γ.filter (fun γ => ¬ regularMonomial_wt w γ = b0) with hRest
  have hsplit : ∑ γ ∈ Γ, r γ * regularMonomial_mono z γ =
      ∑ γ ∈ L0, r γ * regularMonomial_mono z γ + ∑ γ ∈ Rest, r γ * regularMonomial_mono z γ :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hrest : ∑ γ ∈ Rest, r γ * regularMonomial_mono z γ ∈
      regularMonomial_span z (fun γ => b0 < regularMonomial_wt w γ) := by
    refine Ideal.sum_mem _ (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_))
    obtain ⟨hγΓ, hγ0⟩ := Finset.mem_filter.mp hγ
    exact lt_of_le_of_ne (hmin γ hγΓ) (Ne.symm hγ0)
  have hred : Ideal.Quotient.mk (Ideal.span {z (Fin.last m)})
      (∑ γ ∈ L0, r γ * regularMonomial_mono z γ) ∈
      regularMonomial_span (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
        (fun β => b0 < regularMonomial_wt (fun i => w i.castSucc) β) := by
    have h1 : ∑ γ ∈ L0, r γ * regularMonomial_mono z γ =
        ∑ γ ∈ Γ, r γ * regularMonomial_mono z γ - ∑ γ ∈ Rest, r γ * regularMonomial_mono z γ := by
      rw [hsplit]
      ring
    rw [h1, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hY1, zero_sub]
    exact neg_mem (regularMonomial_mk_mem_gt z w hrest)
  have hcoef := regularMonomial_level_zero z w hQ b0 L0
    (fun β hβ => (Finset.mem_filter.mp hβ).2) r hred
  have hsp : ∀ γ ∈ L0, ∃ x : R, r γ * regularMonomial_mono z γ -
      z (Fin.last m) * (x * regularMonomial_mono z γ) ∈ regularMonomial_span z
        (fun γ' => γ' (Fin.last m) = 0 ∧ c ≤ regularMonomial_wt w γ' ∧ b0 < regularMonomial_wt w γ') := by
    intro γ hγ
    obtain ⟨hγΓ, hγb⟩ := Finset.mem_filter.mp hγ
    have hT : ∀ j : Fin m, (γ + Pi.single j.castSucc 1 : Fin (m + 1) → ℕ) (Fin.last m) = 0 ∧
        c ≤ regularMonomial_wt w (γ + Pi.single j.castSucc 1) ∧
        b0 < regularMonomial_wt w (γ + Pi.single j.castSucc 1) := by
      intro j
      have hc := (hΓ γ hγΓ).2.1
      have hwj := hw j.castSucc
      refine ⟨?_, ?_, ?_⟩
      · simp [(hΓ γ hγΓ).1, (Fin.castSucc_lt_last j).ne]
      · rw [regularMonomial_wt_add, regularMonomial_wt_single]
        linarith
      · rw [regularMonomial_wt_add, regularMonomial_wt_single, hγb]
        linarith
    exact regularMonomial_split z hT (by rw [hz]; exact hcoef γ hγ (hΓ γ hγΓ).1)
  choose! x hx using hsp
  refine ⟨∑ γ ∈ L0, x γ * regularMonomial_mono z γ, ?_, ?_⟩
  · refine Ideal.sum_mem _ (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_))
    obtain ⟨hγΓ, hγb⟩ := Finset.mem_filter.mp hγ
    rw [hγb]
    exact (hΓ γs hγs).2.2
  · have h2 : ∑ γ ∈ Γ, r γ * regularMonomial_mono z γ -
        z (Fin.last m) * ∑ γ ∈ L0, x γ * regularMonomial_mono z γ =
        ∑ γ ∈ L0, (r γ * regularMonomial_mono z γ -
          z (Fin.last m) * (x γ * regularMonomial_mono z γ)) +
        ∑ γ ∈ Rest, r γ * regularMonomial_mono z γ := by
      rw [hsplit, Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    rw [h2]
    refine Ideal.add_mem _ (Ideal.sum_mem _ (fun γ hγ => hx γ hγ)) (Ideal.sum_mem _ (fun γ hγ => ?_))
    refine Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_)
    obtain ⟨hγΓ, hγ0⟩ := Finset.mem_filter.mp hγ
    exact ⟨(hΓ γ hγΓ).1, (hΓ γ hγΓ).2.1, lt_of_le_of_ne (hmin γ hγΓ) (Ne.symm hγ0)⟩

private theorem regularMonomial_window (z : Fin (m + 1) → R) (w : Fin (m + 1) → ℝ)
    (hw : ∀ i, 0 < w i) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {z (Fin.last m)})]
    (hQ : regularMonomial_Indep
      (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
      (fun i => w i.castSucc))
    (δ b' c : ℝ) (F : Finset (Fin (m + 1) → ℕ))
    (hF : ∀ γ, regularMonomial_wt w γ < c + δ → γ ∈ F) :
    ∀ (k : ℕ) (bl : ℝ), b' ≤ bl →
      (F.filter (fun γ => bl < regularMonomial_wt w γ ∧ regularMonomial_wt w γ < c + δ)).card ≤ k →
      ∀ Y ∈ Ideal.span {z (Fin.last m)},
      Y ∈ regularMonomial_span z (fun γ => γ (Fin.last m) = 0 ∧
        c ≤ regularMonomial_wt w γ ∧ bl < regularMonomial_wt w γ) →
      ∃ X ∈ regularMonomial_span z (fun γ => b' < regularMonomial_wt w γ),
        Y - z (Fin.last m) * X ∈ regularMonomial_span z (fun γ => γ (Fin.last m) = 0 ∧
          c + δ ≤ regularMonomial_wt w γ ∧ b' < regularMonomial_wt w γ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro bl hbl hk Y hY1 hY2
    rcases regularMonomial_onestep z w hw hz hQ δ c bl Y hY1 hY2 with h | ⟨γs, h1, h2, -⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero]
      exact regularMonomial_span_mono (fun γ hγ => ⟨hγ.1, hγ.2.1, lt_of_le_of_lt hbl hγ.2.2⟩) h
    · exfalso
      have hmem : γs ∈ F.filter (fun γ => bl < regularMonomial_wt w γ ∧
          regularMonomial_wt w γ < c + δ) := Finset.mem_filter.mpr ⟨hF γs h2, h1, h2⟩
      have := Finset.card_pos.mpr ⟨γs, hmem⟩
      omega
  | succ k ih =>
    intro bl hbl hk Y hY1 hY2
    rcases regularMonomial_onestep z w hw hz hQ δ c bl Y hY1 hY2 with h | ⟨γs, h1, h2, X1, hX1, hY'⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero]
      exact regularMonomial_span_mono (fun γ hγ => ⟨hγ.1, hγ.2.1, lt_of_le_of_lt hbl hγ.2.2⟩) h
    · have hlt : (F.filter (fun γ => regularMonomial_wt w γs < regularMonomial_wt w γ ∧
            regularMonomial_wt w γ < c + δ)).card <
          (F.filter (fun γ => bl < regularMonomial_wt w γ ∧
            regularMonomial_wt w γ < c + δ)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨γs, Finset.mem_filter.mpr ⟨hF γs h2, h1, h2⟩,
            fun h => lt_irrefl _ (Finset.mem_filter.mp h).2.1⟩
        · intro γ hγ
          obtain ⟨hγF, hγ1, hγ2⟩ := Finset.mem_filter.mp hγ
          exact Finset.mem_filter.mpr ⟨hγF, h1.trans hγ1, hγ2⟩
      have hY1' : Y - z (Fin.last m) * X1 ∈ Ideal.span {z (Fin.last m)} :=
        sub_mem hY1 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      obtain ⟨X2, hX2, hfin⟩ := ih (regularMonomial_wt w γs) (hbl.trans h1.le) (by omega) _ hY1' hY'
      refine ⟨X1 + X2, add_mem (regularMonomial_span_mono
        (fun γ hγ => lt_of_le_of_lt hbl hγ) hX1) hX2, ?_⟩
      have : Y - z (Fin.last m) * (X1 + X2) = Y - z (Fin.last m) * X1 - z (Fin.last m) * X2 := by
        ring
      rw [this]
      exact hfin

private theorem regularMonomial_push (z : Fin (m + 1) → R) (w : Fin (m + 1) → ℝ)
    (hw : ∀ i, 0 < w i) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {z (Fin.last m)})]
    (hQ : regularMonomial_Indep
      (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
      (fun i => w i.castSucc)) (b' : ℝ) :
    ∀ (K : ℕ) (Y : R), Y ∈ Ideal.span {z (Fin.last m)} →
      Y ∈ regularMonomial_span z (fun γ => γ (Fin.last m) = 0 ∧ b' < regularMonomial_wt w γ) →
      ∃ X ∈ regularMonomial_span z (fun γ => b' < regularMonomial_wt w γ),
        Y - z (Fin.last m) * X ∈ regularMonomial_span z (fun γ => γ (Fin.last m) = 0 ∧
          b' + K ≤ regularMonomial_wt w γ ∧ b' < regularMonomial_wt w γ) := by
  intro K
  induction K with
  | zero =>
    intro Y _ hY2
    refine ⟨0, zero_mem _, ?_⟩
    rw [mul_zero, sub_zero]
    exact regularMonomial_span_mono (fun γ hγ => ⟨hγ.1, by simpa using hγ.2.le, hγ.2⟩) hY2
  | succ K ih =>
    intro Y hY1 hY2
    obtain ⟨X, hX, hY'⟩ := ih Y hY1 hY2
    obtain ⟨F, hF⟩ := regularMonomial_exists_box w hw (b' + K + 1)
    have hY1' : Y - z (Fin.last m) * X ∈ Ideal.span {z (Fin.last m)} :=
      sub_mem hY1 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    obtain ⟨X', hX', hfin⟩ := regularMonomial_window z w hw hz hQ 1 b' (b' + K) F hF _ b' le_rfl
      le_rfl _ hY1' hY'
    refine ⟨X + X', add_mem hX hX', ?_⟩
    have : Y - z (Fin.last m) * (X + X') = Y - z (Fin.last m) * X - z (Fin.last m) * X' := by ring
    rw [this]
    refine regularMonomial_span_mono (fun γ hγ => ⟨hγ.1, ?_, hγ.2.2⟩) hfin
    push_cast
    linarith [hγ.2.1]

private theorem regularMonomial_mono_mem_pow {n : ℕ} (z : Fin n → R) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hW : 0 < ∑ i, w i) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (N : ℕ) (γ : Fin n → ℕ) (h : (N : ℝ) * (∑ i, w i) ≤ regularMonomial_wt w γ) :
    regularMonomial_mono z γ ∈ maximalIdeal R ^ N := by
  have hmem : regularMonomial_mono z γ ∈ maximalIdeal R ^ (∑ i, γ i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (hz ▸ Ideal.subset_span ⟨i, rfl⟩) _)
  have hle : N ≤ ∑ i, γ i := by
    by_contra hlt
    have hlt' : ((∑ i, γ i : ℕ) : ℝ) < N := by exact_mod_cast not_le.mp hlt
    have h1 : regularMonomial_wt w γ ≤ ((∑ i, γ i : ℕ) : ℝ) * ∑ i, w i := by
      unfold regularMonomial_wt
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)) (Nat.cast_nonneg _))
    have h2 : ((∑ i, γ i : ℕ) : ℝ) * ∑ i, w i < (N : ℝ) * ∑ i, w i :=
      mul_lt_mul_of_pos_right hlt' hW
    linarith
  exact Ideal.pow_le_pow_right hle hmem

private theorem regularMonomial_mem_of_forall_pow [IsNoetherianRing R] (I : Ideal R) (g : R)
    (h : ∀ N : ℕ, ∃ u ∈ I, g - u ∈ maximalIdeal R ^ N) : g ∈ I := by
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ I) (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hm : Ideal.Quotient.mk I g ∈ (⨅ i : ℕ, maximalIdeal R ^ i • (⊤ : Submodule R (R ⧸ I))) := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨u, hu, hgu⟩ := h N
    have e : Ideal.Quotient.mk I g = (g - u) • (1 : R ⧸ I) := by
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
      simpa using hu
    rw [e]
    exact Submodule.smul_mem_smul hgu Submodule.mem_top
  rw [hbot] at hm
  exact (Submodule.mem_bot _).mp hm

private theorem regularMonomial_principal_pow [IsNoetherianRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    ∃ k : ℕ, ∀ (N : ℕ) (e : R), x * e ∈ maximalIdeal R ^ (N + k) → e ∈ maximalIdeal R ^ N := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal R)
    (Ideal.span {x} : Submodule R R)
  refine ⟨k, fun N e he => ?_⟩
  have h1 : x * e ∈ (maximalIdeal R ^ (N + k) • (⊤ : Submodule R R) ⊓ Ideal.span {x}) := by
    refine ⟨?_, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact he
  rw [hk (N + k) (by omega), Nat.add_sub_cancel] at h1
  have h2 : (maximalIdeal R ^ N • (maximalIdeal R ^ k • (⊤ : Submodule R R) ⊓ Ideal.span {x})) ≤
      maximalIdeal R ^ N * Ideal.span {x} := by
    rw [Ideal.smul_eq_mul]
    exact Ideal.mul_mono_right inf_le_right
  obtain ⟨y, hy, hyx⟩ := Ideal.mem_mul_span_singleton.mp (h2 h1)
  have : y = e := mul_left_cancel₀ hx (by rw [mul_comm x y, hyx])
  rw [← this]
  exact hy

private theorem regularMonomial_colon [IsNoetherianRing R] [IsDomain R] (z : Fin (m + 1) → R)
    (w : Fin (m + 1) → ℝ) (hw : ∀ i, 0 < w i) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {z (Fin.last m)})]
    (hQ : regularMonomial_Indep
      (fun i => Ideal.Quotient.mk (Ideal.span {z (Fin.last m)}) (z i.castSucc))
      (fun i => w i.castSucc))
    (hzl : z (Fin.last m) ≠ 0) (b : ℝ) (G : R)
    (hG : z (Fin.last m) * G ∈ regularMonomial_span z (fun γ => b < regularMonomial_wt w γ)) :
    G ∈ regularMonomial_span z (fun γ => b - w (Fin.last m) < regularMonomial_wt w γ) := by
  classical
  set l := Fin.last m with hl
  obtain ⟨Γ, r, hΓ, hrep⟩ := regularMonomial_mem_span_iff.mp hG
  set X0 := ∑ γ ∈ Γ.filter (fun γ => γ l ≠ 0), r γ * regularMonomial_mono z (γ - Pi.single l 1)
    with hX0def
  have hX0 : X0 ∈ regularMonomial_span z (fun γ => b - w l < regularMonomial_wt w γ) := by
    refine Ideal.sum_mem _ (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_))
    obtain ⟨hγΓ, hγl⟩ := Finset.mem_filter.mp hγ
    have h1 := regularMonomial_wt_add w (γ - Pi.single l 1) (Pi.single l 1)
    rw [regularMonomial_dec_add hγl, regularMonomial_wt_single] at h1
    linarith [hΓ γ hγΓ]
  have hY : z l * G - z l * X0 =
      ∑ γ ∈ Γ.filter (fun γ => ¬ γ l ≠ 0), r γ * regularMonomial_mono z γ := by
    have hs : ∀ γ ∈ Γ.filter (fun γ => γ l ≠ 0), r γ * regularMonomial_mono z γ =
        z l * (r γ * regularMonomial_mono z (γ - Pi.single l 1)) := by
      intro γ hγ
      have := regularMonomial_mono_add z (γ - Pi.single l 1) (Pi.single l 1)
      rw [regularMonomial_dec_add (Finset.mem_filter.mp hγ).2, regularMonomial_mono_single] at this
      rw [this]
      ring
    rw [hrep, ← Finset.sum_filter_add_sum_filter_not Γ (fun γ => γ l ≠ 0), Finset.sum_congr rfl hs,
      hX0def, Finset.mul_sum]
    ring
  have hY1 : z l * G - z l * X0 ∈ Ideal.span {z l} :=
    sub_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hY2 : z l * G - z l * X0 ∈ regularMonomial_span z
      (fun γ => γ l = 0 ∧ b < regularMonomial_wt w γ) := by
    rw [hY]
    refine Ideal.sum_mem _ (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_))
    obtain ⟨hγΓ, hγl⟩ := Finset.mem_filter.mp hγ
    exact ⟨not_not.mp hγl, hΓ γ hγΓ⟩
  apply regularMonomial_mem_of_forall_pow
  intro N
  obtain ⟨k, hk⟩ := regularMonomial_principal_pow hzl
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ((N + k : ℕ) : ℝ) * (∑ i, w i) ≤ b + K :=
    ⟨⌈((N + k : ℕ) : ℝ) * (∑ i, w i) - b⌉₊,
      by linarith [Nat.le_ceil (((N + k : ℕ) : ℝ) * (∑ i, w i) - b)]⟩
  obtain ⟨X1, hX1, hfin⟩ := regularMonomial_push z w hw hz hQ b K _ hY1 hY2
  refine ⟨X0 + X1, add_mem hX0 (regularMonomial_span_mono
    (fun γ hγ => by linarith [hw l]) hX1), ?_⟩
  apply hk N
  have : z l * (G - (X0 + X1)) = z l * G - z l * X0 - z l * X1 := by ring
  rw [this]
  have hle : regularMonomial_span z (fun γ => γ l = 0 ∧ b + K ≤ regularMonomial_wt w γ ∧
      b < regularMonomial_wt w γ) ≤ maximalIdeal R ^ (N + k) := by
    rw [regularMonomial_span, Ideal.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact regularMonomial_mono_mem_pow z w hw hW hz (N + k) γ (by linarith [hγ.2.1])
  exact hle hfin

end Step

section Main

universe u

private theorem regularMonomial_indep_all : ∀ (n : ℕ) (R : Type u) [CommRing R]
    [IsRegularLocalRing R] (z : Fin n → R), Ideal.span (Set.range z) = maximalIdeal R →
    ringKrullDim R = n → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → regularMonomial_Indep z w := by
  intro n
  induction n with
  | zero =>
    intro R _ _ z _ _ w _ a S hS c h β hβ
    have hwt : ∀ γ : Fin 0 → ℕ, regularMonomial_wt w γ = 0 := fun γ => by
      simp [regularMonomial_wt]
    have ha : a = 0 := by rw [← hS β hβ, hwt]
    have hbot : regularMonomial_span z (fun γ => a < regularMonomial_wt w γ) = ⊥ := by
      rw [regularMonomial_span, Ideal.span_eq_bot]
      rintro _ ⟨γ, hγ, rfl⟩
      rw [hwt, ha] at hγ
      exact absurd hγ (lt_irrefl 0)
    rw [hbot, Ideal.mem_bot] at h
    have hS' : S = {β} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hβ, fun x _ => Subsingleton.elim x β⟩
    rw [hS', Finset.sum_singleton] at h
    have hm : regularMonomial_mono z β = 1 := by simp [regularMonomial_mono]
    rw [hm, mul_one] at h
    rw [h]
    exact zero_mem _
  | succ m ih =>
    intro R _ _ z hz hdim w hw
    have := IsRegularLocalRing.isDomain R
    have hreg := regularMonomial_quot_regular z hz hdim
    have hQ := ih (R ⧸ Ideal.span {z (Fin.last m)})
      (fun i => Ideal.Quotient.mk _ (z i.castSucc))
      (regularMonomial_quot_max z hz).symm (regularMonomial_quot_dim z hz hdim)
      (fun i => w i.castSucc) (fun i => hw _)
    refine regularMonomial_indep_of_colon z w hw hz ?_ ?_
    · intro a S hS c h
      exact regularMonomial_level_zero z w hQ a S hS c (regularMonomial_mk_mem_gt z w h)
    · intro b G hG
      exact regularMonomial_colon z w hw hz hQ (regularMonomial_last_ne_zero z hz hdim) b G hG

end Main

theorem regularMonomial_coeff_mem_maximalIdeal [IsRegularLocalRing R] (z : Fin n → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (a : ℝ) (S : Finset (Fin n → ℕ))
    (hS : ∀ β ∈ S, ∑ i, (β i : ℝ) * w i = a) (c : (Fin n → ℕ) → R)
    (h : ∑ β ∈ S, c β * ∏ i, z i ^ β i ∈ regularMonomialIdealGT z w a) :
    ∀ β ∈ S, c β ∈ maximalIdeal R := by
  exact regularMonomial_indep_all n R z hz hdim w hw a S hS c h

private theorem regularMonomial_mono_mem_pow' [IsLocalRing R] (z : Fin n → R) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (N : ℕ) (γ : Fin n → ℕ) (h : (N : ℝ) * (∑ i, w i) < regularMonomial_wt w γ) :
    regularMonomial_mono z γ ∈ maximalIdeal R ^ N := by
  have hmem : regularMonomial_mono z γ ∈ maximalIdeal R ^ (∑ i, γ i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (hz ▸ Ideal.subset_span ⟨i, rfl⟩) _)
  have hle : N ≤ ∑ i, γ i := by
    by_contra hlt
    have hlt' : ((∑ i, γ i : ℕ) : ℝ) ≤ N := by exact_mod_cast (not_le.mp hlt).le
    have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => (hw i).le)
    have h1 : regularMonomial_wt w γ ≤ ((∑ i, γ i : ℕ) : ℝ) * ∑ i, w i := by
      unfold regularMonomial_wt
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)) (Nat.cast_nonneg _))
    have h2 : ((∑ i, γ i : ℕ) : ℝ) * ∑ i, w i ≤ (N : ℝ) * ∑ i, w i :=
      mul_le_mul_of_nonneg_right hlt' hW
    linarith
  exact Ideal.pow_le_pow_right hle hmem

private theorem regularMonomial_ideal_le_max [IsLocalRing R] (z : Fin n → R) (w : Fin n → ℝ)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) {a : ℝ} (ha : 0 < a) :
    regularMonomialIdeal z w a ≤ maximalIdeal R := by
  rw [regularMonomial_ideal_eq, regularMonomial_span, Ideal.span_le]
  rintro _ ⟨γ, hγ, rfl⟩
  have hne : ∃ i, γ i ≠ 0 := by
    by_contra h
    push Not at h
    have : γ = 0 := funext h
    rw [this, regularMonomial_wt_zero] at hγ
    linarith
  obtain ⟨i, hi⟩ := hne
  have := regularMonomial_mono_add z (γ - Pi.single i 1) (Pi.single i 1)
  rw [regularMonomial_dec_add hi, regularMonomial_mono_single] at this
  rw [SetLike.mem_coe, this]
  exact Ideal.mul_mem_left _ _ (hz ▸ Ideal.subset_span ⟨i, rfl⟩)

private theorem regularMonomial_exists_value [IsRegularLocalRing R] (z : Fin n → R)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    {g : R} (hg : g ≠ 0) : ∃ v : ℝ, ∀ a : ℝ, g ∈ regularMonomialIdeal z w a ↔ a ≤ v := by
  classical
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  obtain ⟨N, hN⟩ : ∃ N : ℕ, g ∉ maximalIdeal R ^ N := by
    by_contra h
    push Not at h
    have : g ∈ (⨅ i : ℕ, maximalIdeal R ^ i) := Submodule.mem_iInf _ |>.mpr h
    rw [hK] at this
    exact hg ((Submodule.mem_bot _).mp this)
  set B := (N : ℝ) * (∑ i, w i) + 1 with hB
  have hIB : regularMonomialIdeal z w B ≤ maximalIdeal R ^ N := by
    rw [regularMonomial_ideal_eq, regularMonomial_span, Ideal.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact regularMonomial_mono_mem_pow' z w hw hz N γ (by linarith)
  have hgB : g ∉ regularMonomialIdeal z w B := fun h => hN (hIB h)
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => (hw i).le)
  have hB0 : 0 < B := by
    have : (0 : ℝ) ≤ (N : ℝ) * (∑ i, w i) := mul_nonneg (Nat.cast_nonneg _) hW
    linarith
  have htop : ∀ a : ℝ, a ≤ 0 → g ∈ regularMonomialIdeal z w a := by
    intro a ha
    have h1 : (1 : R) ∈ regularMonomialIdeal z w a := by
      rw [regularMonomial_ideal_eq, ← regularMonomial_mono_zero z]
      exact regularMonomial_mem_span (by rw [regularMonomial_wt_zero]; exact ha)
    simpa using Ideal.mul_mem_left _ g h1
  obtain ⟨F, hF⟩ := regularMonomial_exists_box w hw B
  set V := (F.filter (fun γ => g ∈ regularMonomialIdeal z w (regularMonomial_wt w γ))).image
    (regularMonomial_wt w) with hV
  have h0V : (0 : ℝ) ∈ V := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨hF 0 ?_, ?_⟩, regularMonomial_wt_zero w⟩
    · rw [regularMonomial_wt_zero]; exact hB0
    · rw [regularMonomial_wt_zero]; exact htop 0 le_rfl
  have hVne : V.Nonempty := ⟨0, h0V⟩
  refine ⟨V.max' hVne, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    rw [regularMonomial_ideal_eq] at ha
    obtain ⟨Γ, r, hΓ, hrep⟩ := regularMonomial_mem_span_iff.mp ha
    have hΓne : Γ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hrep
      exact hg hrep
    obtain ⟨γ', hγ', hγ'min⟩ := Finset.exists_mem_eq_inf' hΓne (regularMonomial_wt w)
    have hgγ' : g ∈ regularMonomialIdeal z w (regularMonomial_wt w γ') := by
      rw [regularMonomial_ideal_eq, hrep]
      refine Ideal.sum_mem _ (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_))
      rw [← hγ'min]
      exact Finset.inf'_le _ hγ
    by_cases hsmall : regularMonomial_wt w γ' < B
    · have hmem : regularMonomial_wt w γ' ∈ V :=
        Finset.mem_image.mpr ⟨γ', Finset.mem_filter.mpr ⟨hF γ' hsmall, hgγ'⟩, rfl⟩
      have h1 := V.le_max' _ hmem
      linarith [hΓ γ' hγ']
    · push Not at hsmall
      exact hgB (regularMonomial_span_mono (fun γ hγ => le_trans hsmall hγ) hgγ')
  · obtain ⟨γ0, hγ0, hγ0v⟩ := Finset.mem_image.mp (V.max'_mem hVne)
    have hgγ0 := (Finset.mem_filter.mp hγ0).2
    rw [hγ0v] at hgγ0
    exact regularMonomial_span_mono (fun γ hγ => le_trans ha hγ) hgγ0

private theorem regularMonomial_leading [IsLocalRing R] (z : Fin n → R) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hz : Ideal.span (Set.range z) = maximalIdeal R) {g : R} {s : ℝ}
    (hg : g ∈ regularMonomialIdeal z w s) (hg' : g ∉ regularMonomialIdealGT z w s) :
    ∃ (Γ : Finset (Fin n → ℕ)) (r : (Fin n → ℕ) → R), (∀ γ ∈ Γ, regularMonomial_wt w γ = s) ∧
      (∃ γ0 ∈ Γ, r γ0 ∉ maximalIdeal R) ∧
      g - ∑ γ ∈ Γ, r γ * regularMonomial_mono z γ ∈ regularMonomialIdealGT z w s := by
  classical
  rw [regularMonomial_ideal_eq] at hg
  rw [regularMonomial_idealGT_eq] at hg' ⊢
  obtain ⟨Γ, r, hΓ, rfl⟩ := regularMonomial_mem_span_iff.mp hg
  have hrest : ∑ γ ∈ Γ.filter (fun γ => ¬ regularMonomial_wt w γ = s),
      r γ * regularMonomial_mono z γ ∈
        regularMonomial_span z (fun γ => s < regularMonomial_wt w γ) := by
    refine Ideal.sum_mem _ (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_))
    obtain ⟨hγΓ, hγs⟩ := Finset.mem_filter.mp hγ
    exact lt_of_le_of_ne (hΓ γ hγΓ) (Ne.symm hγs)
  refine ⟨Γ.filter (fun γ => regularMonomial_wt w γ = s), r,
    fun γ hγ => (Finset.mem_filter.mp hγ).2, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hg'
    rw [← Finset.sum_filter_add_sum_filter_not Γ (fun γ => regularMonomial_wt w γ = s)]
    refine add_mem (Ideal.sum_mem _ (fun γ hγ => ?_)) hrest
    refine regularMonomial_mul_mono_mem (fun i => ?_) (hz ▸ hall γ hγ)
    rw [regularMonomial_wt_add, regularMonomial_wt_single, (Finset.mem_filter.mp hγ).2]
    linarith [hw i]
  · rw [← Finset.sum_filter_add_sum_filter_not Γ (fun γ => regularMonomial_wt w γ = s),
      add_sub_cancel_left]
    exact hrest

private theorem regularMonomial_weight_eq (w : Fin n → ℝ) (γ : Fin n → ℕ) :
    Finsupp.weight w (Finsupp.equivFunOnFinite.symm γ) = regularMonomial_wt w γ := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun i (c : ℕ) => c • w i) (fun i => zero_smul ℕ (w i))]
  simp [regularMonomial_wt, nsmul_eq_mul]

private theorem regularMonomial_eval_monomial (z : Fin n → R) (γ : Fin n → ℕ) (a : R) :
    MvPolynomial.eval z (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) a) =
      a * regularMonomial_mono z γ := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [regularMonomial_mono]

private theorem regularMonomial_coeff_sum_monomial (Γ : Finset (Fin n → ℕ)) (r : (Fin n → ℕ) → R)
    {γ0 : Fin n → ℕ} (hγ0 : γ0 ∈ Γ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm γ0)
      (∑ γ ∈ Γ, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) (r γ)) = r γ0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
  rw [Finset.sum_ite_eq_of_mem' _ _ _ hγ0]

private theorem regularMonomial_mul_not_mem [IsRegularLocalRing R] (z : Fin n → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {x y : R} {s t : ℝ}
    (hx : x ∈ regularMonomialIdeal z w s) (hx' : x ∉ regularMonomialIdealGT z w s)
    (hy : y ∈ regularMonomialIdeal z w t) (hy' : y ∉ regularMonomialIdealGT z w t) :
    x * y ∉ regularMonomialIdealGT z w (s + t) := by
  classical
  have hind := regularMonomial_indep_all n R z hz hdim w hw
  obtain ⟨Γ, r, hΓ, ⟨γ0, hγ0, hr0⟩, hxr⟩ := regularMonomial_leading z w hw hz hx hx'
  obtain ⟨Δ, q, hΔ, ⟨δ0, hδ0, hq0⟩, hyq⟩ := regularMonomial_leading z w hw hz hy hy'
  set xa := ∑ γ ∈ Γ, r γ * regularMonomial_mono z γ with hxa
  set yb := ∑ δ ∈ Δ, q δ * regularMonomial_mono z δ with hyb
  intro hxy
  have hxaI : xa ∈ regularMonomialIdeal z w s :=
    Ideal.sum_mem _ (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span (hΓ γ hγ).ge))
  have hab : xa * yb ∈ regularMonomialIdealGT z w (s + t) := by
    have e : xa * yb = x * y - ((x - xa) * y + xa * (y - yb)) := by ring
    rw [e]
    refine sub_mem hxy (add_mem ?_ ?_)
    · exact regularMonomial_mul_mem (fun γ δ (h1 : s < regularMonomial_wt w γ)
        (h2 : t ≤ regularMonomial_wt w δ) => by
          show s + t < regularMonomial_wt w (γ + δ)
          rw [regularMonomial_wt_add]; linarith) hxr hy
    · exact regularMonomial_mul_mem (fun γ δ (h1 : s ≤ regularMonomial_wt w γ)
        (h2 : t < regularMonomial_wt w δ) => by
          show s + t < regularMonomial_wt w (γ + δ)
          rw [regularMonomial_wt_add]; linarith) hxaI hyq
  set P : MvPolynomial (Fin n) R :=
    ∑ γ ∈ Γ, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) (r γ) with hP
  set Q : MvPolynomial (Fin n) R :=
    ∑ δ ∈ Δ, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm δ) (q δ) with hQ
  have hPh : P.IsWeightedHomogeneous w s := by
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ (fun γ hγ => (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr
      (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (by rw [regularMonomial_weight_eq, hΓ γ hγ])))
  have hQh : Q.IsWeightedHomogeneous w t := by
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ (fun δ hδ => (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr
      (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (by rw [regularMonomial_weight_eq, hΔ δ hδ])))
  have hTh := hPh.mul hQh
  have hevalT : MvPolynomial.eval z (P * Q) = xa * yb := by
    rw [map_mul, hP, hQ, map_sum, map_sum]
    simp only [regularMonomial_eval_monomial]
    rw [hxa, hyb]
  have hcoef : ∀ d ∈ (P * Q).support, (P * Q).coeff d ∈ maximalIdeal R := by
    have hinj : ∀ d₁ ∈ (P * Q).support, ∀ d₂ ∈ (P * Q).support,
        (d₁ : Fin n → ℕ) = d₂ → d₁ = d₂ := fun d₁ _ d₂ _ h => DFunLike.coe_injective h
    have key := hind (s + t) ((P * Q).support.image (fun d : Fin n →₀ ℕ => (⇑d : Fin n → ℕ))) ?_
      (fun β => (P * Q).coeff (Finsupp.equivFunOnFinite.symm β)) ?_
    · intro d hd
      have := key _ (Finset.mem_image_of_mem _ hd)
      simpa using this
    · intro β hβ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hβ
      have h1 := hTh (MvPolynomial.mem_support_iff.mp hd)
      rw [← regularMonomial_weight_eq]
      simpa using h1
    · rw [Finset.sum_image hinj]
      have : ∑ d ∈ (P * Q).support, (P * Q).coeff (Finsupp.equivFunOnFinite.symm (d : Fin n → ℕ)) *
          regularMonomial_mono z (d : Fin n → ℕ) = MvPolynomial.eval z (P * Q) := by
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl (fun d _ => ?_)
        simp [regularMonomial_mono]
      rw [this, hevalT]
      exact hab
  have hmapT : MvPolynomial.map (IsLocalRing.residue R) (P * Q) = 0 := by
    ext d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    by_cases hd : d ∈ (P * Q).support
    · exact (IsLocalRing.residue_eq_zero_iff _).mpr (hcoef d hd)
    · rw [MvPolynomial.mem_support_iff, not_not] at hd
      rw [hd, map_zero]
  have hPne : MvPolynomial.map (IsLocalRing.residue R) P ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm γ0)) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, hP,
      regularMonomial_coeff_sum_monomial Γ r hγ0] at this
    exact hr0 ((IsLocalRing.residue_eq_zero_iff _).mp this)
  have hQne : MvPolynomial.map (IsLocalRing.residue R) Q ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm δ0)) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, hQ,
      regularMonomial_coeff_sum_monomial Δ q hδ0] at this
    exact hq0 ((IsLocalRing.residue_eq_zero_iff _).mp this)
  rw [map_mul] at hmapT
  exact mul_ne_zero hPne hQne hmapT

private theorem regularMonomial_gt_exists (z : Fin n → R) (w : Fin n → ℝ) {a : ℝ} {g : R}
    (hg : g ∈ regularMonomialIdealGT z w a) : ∃ a' > a, g ∈ regularMonomialIdeal z w a' := by
  classical
  rw [regularMonomial_idealGT_eq] at hg
  obtain ⟨Γ, r, hΓ, rfl⟩ := regularMonomial_mem_span_iff.mp hg
  by_cases hne : Γ.Nonempty
  · obtain ⟨γ', hγ', hmin⟩ := Finset.exists_mem_eq_inf' hne (regularMonomial_wt w)
    refine ⟨regularMonomial_wt w γ', hΓ γ' hγ', Ideal.sum_mem _
      (fun γ hγ => Ideal.mul_mem_left _ _ (regularMonomial_mem_span ?_))⟩
    rw [← hmin]
    exact Finset.inf'_le _ hγ
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨a + 1, by linarith, by rw [hne, Finset.sum_empty]; exact zero_mem _⟩

private theorem regularMonomial_withTop_le {p q : WithTop ℝ}
    (h : ∀ a : ℝ, (a : WithTop ℝ) ≤ p → (a : WithTop ℝ) ≤ q) : p ≤ q := by
  induction q using WithTop.recTopCoe with
  | top => exact le_top
  | coe t =>
    induction p using WithTop.recTopCoe with
    | top =>
      have := h (t + 1) le_top
      rw [WithTop.coe_le_coe] at this
      linarith
    | coe s => exact h s le_rfl

theorem regularMonomial_exists_valuation [IsRegularLocalRing R] (z : Fin n → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ v : RealValuation R, ∀ (a : ℝ) (g : R),
      g ∈ regularMonomialIdeal z w a ↔ ((a : ℝ) : WithTop ℝ) ≤ v g := by
  classical
  have := IsRegularLocalRing.isDomain R
  have hex := fun (g : R) (hg : g ≠ 0) => regularMonomial_exists_value z w hw hz hg
  let f : R → WithTop ℝ := fun g =>
    if hg : g = 0 then ⊤ else ((Classical.choose (hex g hg) : ℝ) : WithTop ℝ)
  have hf : ∀ (a : ℝ) (g : R), g ∈ regularMonomialIdeal z w a ↔ ((a : ℝ) : WithTop ℝ) ≤ f g := by
    intro a g
    by_cases hg : g = 0
    · constructor
      · intro _
        simp [f, hg]
      · intro _
        rw [hg]
        exact zero_mem _
    · simp only [f, dif_neg hg, WithTop.coe_le_coe]
      exact Classical.choose_spec (hex g hg) a
  have hfin : ∀ g, g ≠ 0 → ∃ u : ℝ, f g = u := fun g hg => ⟨_, dif_neg hg⟩
  have hin : ∀ g (u : ℝ), f g = u → g ∈ regularMonomialIdeal z w u :=
    fun g u hu => (hf u g).mpr (hu ▸ le_rfl)
  have hnotgt : ∀ g (u : ℝ), f g = u → g ∉ regularMonomialIdealGT z w u := by
    intro g u hu hgt
    obtain ⟨a', ha', hga'⟩ := regularMonomial_gt_exists z w hgt
    have := (hf a' g).mp hga'
    rw [hu, WithTop.coe_le_coe] at this
    linarith
  have h0 : f 0 = ⊤ := dif_pos rfl
  have h1 : f 1 = 0 := by
    obtain ⟨u, hu⟩ := hfin 1 one_ne_zero
    have h1I : (1 : R) ∈ regularMonomialIdeal z w 0 := by
      rw [regularMonomial_ideal_eq, ← regularMonomial_mono_zero z]
      exact regularMonomial_mem_span (by rw [regularMonomial_wt_zero])
    have hge := (hf 0 1).mp h1I
    rw [hu, WithTop.coe_le_coe] at hge
    rw [hu]
    norm_cast
    by_contra hne
    have hpos : 0 < u := lt_of_le_of_ne hge (Ne.symm hne)
    have hm := regularMonomial_ideal_le_max z w hz hpos (hin 1 u hu)
    exact (IsLocalRing.mem_maximalIdeal _).mp hm isUnit_one
  have hadd : ∀ x y, min (f x) (f y) ≤ f (x + y) := by
    intro x y
    refine regularMonomial_withTop_le (fun a ha => ?_)
    rw [le_min_iff] at ha
    exact (hf a _).mp (add_mem ((hf a x).mpr ha.1) ((hf a y).mpr ha.2))
  have hmul : ∀ x y, f (x * y) = f x + f y := by
    intro x y
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · simp [f, hy]
    obtain ⟨s, hs⟩ := hfin x hx
    obtain ⟨t, ht⟩ := hfin y hy
    obtain ⟨u, hu⟩ := hfin _ (mul_ne_zero hx hy)
    rw [hs, ht, hu]
    norm_cast
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      exact regularMonomial_mul_not_mem z hz hdim w hw (hin x s hs) (hnotgt x s hs) (hin y t ht)
        (hnotgt y t ht) (regularMonomial_span_mono
          (fun γ (hγ : u ≤ regularMonomial_wt w γ) => lt_of_lt_of_le hlt hγ) (hin _ u hu))
    · have := (hf (s + t) (x * y)).mp (regularMonomial_mul_mem
        (fun γ δ (h1 : s ≤ regularMonomial_wt w γ) (h2 : t ≤ regularMonomial_wt w δ) => by
          show s + t ≤ regularMonomial_wt w (γ + δ)
          rw [regularMonomial_wt_add]; linarith) (hin x s hs) (hin y t ht))
      rw [hu, WithTop.coe_le_coe] at this
      exact this
  refine ⟨AddValuation.of f h0 h1 hadd hmul, fun a g => ?_⟩
  rw [AddValuation.of_apply]
  exact hf a g

end Monomial

end LargeCharacteristic.Mixed

end
