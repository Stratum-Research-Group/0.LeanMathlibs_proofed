import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.PowerSeriesComplete
import LargeCharacteristic.ClassDD
import LargeCharacteristic.PBasisRegular
import LargeCharacteristic.Descent.GenericInitialSystem
import LargeCharacteristic.Descent.GenericPrimeR
import LargeCharacteristic.Descent.Completion
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.LocalInvariant.BaseChangeCore

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

section PowerSeries

variable {κ : Type*} [Field κ]

theorem genericPsi_mem_maximalIdeal_iff {σ : Type*} (g : MvPowerSeries σ κ) :
    g ∈ maximalIdeal (MvPowerSeries σ κ) ↔ constantCoeff g = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    not_not]

theorem genericPsi_le_order_of_mem_pow {σ : Type*} {k : ℕ} {g : MvPowerSeries σ κ}
    (hg : g ∈ maximalIdeal (MvPowerSeries σ κ) ^ k) : (k : ℕ∞) ≤ g.order := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have h1 : (1 : ℕ∞) ≤ b.order := by
        rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
        exact (genericPsi_mem_maximalIdeal_iff b).1 hb
      calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ a.order + b.order := add_le_add (ih ha) h1
        _ ≤ (a * b).order := MvPowerSeries.le_order_mul
    · exact le_trans (le_min ha hb) MvPowerSeries.min_order_le_add

theorem genericPsi_mem_pow_of_le_order {n : ℕ} (k : ℕ) (g : MvPowerSeries (Fin n) κ)
    (hg : (k : ℕ∞) ≤ g.order) : g ∈ maximalIdeal (MvPowerSeries (Fin n) κ) ^ k := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have h0 : constantCoeff g = 0 := by
      rw [← MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
      exact le_trans (by exact_mod_cast Nat.succ_pos k) hg
    rw [PowerSeriesComplete.eq_sum_X_mul_peel g h0, pow_succ']
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ (ih _ ?_)
    · rw [genericPsi_mem_maximalIdeal_iff, MvPowerSeries.constantCoeff_X]
    · refine MvPowerSeries.nat_le_order fun d hd => ?_
      change (if ∀ i, i < j → d i = 0 then coeff (d + Finsupp.single j 1) g else 0) = 0
      split_ifs
      · apply MvPowerSeries.coeff_of_lt_order
        refine lt_of_lt_of_le ?_ hg
        rw [map_add, Finsupp.degree_single]
        exact_mod_cast Nat.succ_lt_succ hd
      · rfl

theorem genericPsi_maximalIdeal_eq_span {σ : Type*} [Fintype σ] :
    maximalIdeal (MvPowerSeries σ κ) = Ideal.span (Set.range X) := by
  let eqv := Fintype.equivFin σ
  let R : MvPowerSeries (Fin (Fintype.card σ)) κ ≃+* MvPowerSeries σ κ :=
    (MvPowerSeries.renameEquiv κ eqv.symm).toRingEquiv
  rw [← PowerSeriesComplete.map_maximalIdeal R, PowerSeriesComplete.maximalIdeal_eq_span,
    Ideal.map_span, ← Set.range_comp]
  congr 1
  ext g
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨eqv.symm i, ?_⟩
    change _ = MvPowerSeries.rename _ (X i)
    rw [MvPowerSeries.rename_X]
  · rintro ⟨i, rfl⟩
    refine ⟨eqv i, ?_⟩
    change MvPowerSeries.rename _ (X (eqv i)) = _
    rw [MvPowerSeries.rename_X, Equiv.symm_apply_apply]

theorem genericPsi_isAdicComplete {σ : Type*} [Fintype σ] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ κ)) (MvPowerSeries σ κ) := by
  rw [genericPsi_maximalIdeal_eq_span]
  infer_instance

theorem genericPsi_liftU_eq_rename (e f : ℕ) (g : MvPowerSeries (Fin f) κ) :
    genericInitialLiftU κ e f g = MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) g := by
  rw [MvPowerSeries.rename_eq_subst, genericInitialLiftU, MvPowerSeries.substAlgHom_apply]
  rfl

end PowerSeries

end Descent

end LargeCharacteristic

end

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

section PowerSeriesSplit

variable {κ : Type*} [Field κ]

def genericPsi_peelY {e : ℕ} {τ : Type*} (j : Fin e) (G : MvPowerSeries (Fin e ⊕ τ) κ) :
    MvPowerSeries (Fin e ⊕ τ) κ :=
  fun d => if ∀ i, i < j → d (Sum.inl i) = 0 then coeff (d + Finsupp.single (Sum.inl j) 1) G else 0

theorem genericPsi_eq_rename_killCompl_add {e : ℕ} {τ : Type*} (G : MvPowerSeries (Fin e ⊕ τ) κ) :
    G = MvPowerSeries.rename (Function.Embedding.inr : τ ↪ Fin e ⊕ τ)
        (MvPowerSeries.killCompl Function.Embedding.inr G) +
      ∑ j, X (Sum.inl j) * genericPsi_peelY j G := by
  classical
  ext d
  rw [map_add, map_sum]
  have hterm : ∀ j : Fin e, coeff d (X (Sum.inl j) * genericPsi_peelY j G) =
      if Finsupp.single (Sum.inl j) 1 ≤ d ∧ ∀ i, i < j → d (Sum.inl i) = 0 then coeff d G else 0 := by
    intro j
    rw [X, coeff_monomial_mul, one_mul]
    by_cases hj : Finsupp.single (Sum.inl j) 1 ≤ d
    · have hsub : ∀ i, i < j →
          (d - Finsupp.single (Sum.inl j) 1 : Fin e ⊕ τ →₀ ℕ) (Sum.inl i) = d (Sum.inl i) :=
        fun i hi => by
          rw [Finsupp.tsub_apply, Finsupp.single_apply,
            if_neg (fun h => (ne_of_lt hi) (Sum.inl_injective h).symm), Nat.sub_zero]
      rw [if_pos hj]
      show (if ∀ i, i < j → (d - Finsupp.single (Sum.inl j) 1 : Fin e ⊕ τ →₀ ℕ) (Sum.inl i) = 0 then
        coeff (d - Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inl j) 1) G else 0) = _
      rw [tsub_add_cancel_of_le hj]
      by_cases hl : ∀ i, i < j → d (Sum.inl i) = 0
      · rw [if_pos (fun i hi => (hsub i hi).trans (hl i hi)), if_pos ⟨hj, hl⟩]
      · rw [if_neg (fun h => hl fun i hi => (hsub i hi).symm.trans (h i hi)),
          if_neg (fun h => hl h.2)]
    · rw [if_neg hj, if_neg (fun h => hj h.1)]
  simp only [hterm]
  by_cases hA : ∀ i, d (Sum.inl i) = 0
  · obtain ⟨d', rfl⟩ : ∃ d' : τ →₀ ℕ, d = Finsupp.embDomain Function.Embedding.inr d' := by
      refine ⟨Finsupp.comapDomain Sum.inr d Sum.inr_injective.injOn, ?_⟩
      ext s
      rcases s with i | t
      · rw [hA i, Finsupp.embDomain_of_notMem_range]
        rintro ⟨t, ht⟩
        cases ht
      · rw [show (Sum.inr t : Fin e ⊕ τ) = Function.Embedding.inr t from rfl,
          Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
        rfl
    rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h => ?_)), add_zero,
      MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_killCompl]
    have h1 := Finsupp.single_le_iff.1 h.1
    rw [hA j] at h1
    exact absurd h1 (by norm_num)
  · push Not at hA
    obtain ⟨i, hi⟩ := hA
    have hren : coeff d (MvPowerSeries.rename (Function.Embedding.inr : τ ↪ Fin e ⊕ τ)
        (MvPowerSeries.killCompl Function.Embedding.inr G)) = 0 := by
      refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
      rintro ⟨d', hd'⟩
      apply hi
      rw [← hd', Finsupp.mapDomain_of_notMem_range]
      rintro ⟨t, ht⟩
      cases ht
    rw [hren, zero_add]
    let S := Finset.univ.filter (fun i : Fin e => d (Sum.inl i) ≠ 0)
    have hne : S.Nonempty := ⟨i, by simp [S, hi]⟩
    have hj0 : d (Sum.inl (S.min' hne)) ≠ 0 := (Finset.mem_filter.1 (S.min'_mem hne)).2
    have hlow : ∀ i, i < S.min' hne → d (Sum.inl i) = 0 := fun i hi' => by
      by_contra h
      exact absurd (S.min'_le i (by simp [S, h])) (not_le.2 hi')
    rw [Finset.sum_eq_single (S.min' hne)]
    · rw [if_pos ⟨Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj0), hlow⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have hjd : d (Sum.inl j) ≠ 0 := Nat.one_le_iff_ne_zero.1 (Finsupp.single_le_iff.1 h1)
      have hle : S.min' hne ≤ j := S.min'_le j (by simp [S, hjd])
      exact hj0 (h2 _ (lt_of_le_of_ne hle (Ne.symm hj)))
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem genericPsi_sub_rename_mem_span {e : ℕ} {τ : Type*} (G : MvPowerSeries (Fin e ⊕ τ) κ) :
    G - MvPowerSeries.rename (Function.Embedding.inr : τ ↪ Fin e ⊕ τ)
        (MvPowerSeries.killCompl Function.Embedding.inr G) ∈
      Ideal.span (Set.range fun j : Fin e => (X (Sum.inl j) : MvPowerSeries (Fin e ⊕ τ) κ)) := by
  have h : G - MvPowerSeries.rename (Function.Embedding.inr : τ ↪ Fin e ⊕ τ)
      (MvPowerSeries.killCompl Function.Embedding.inr G) =
      ∑ j, X (Sum.inl j) * genericPsi_peelY j G := by
    rw [sub_eq_iff_eq_add']
    exact genericPsi_eq_rename_killCompl_add G
  rw [h]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem genericPsi_prod_X_pow {e : ℕ} {τ : Type*} (γ : Fin e →₀ ℕ) :
    (γ.prod fun j n => (X (Sum.inl j) : MvPowerSeries (Fin e ⊕ τ) κ) ^ n) =
      monomial (Finsupp.mapDomain Sum.inl γ) 1 := by
  classical
  induction γ using Finsupp.induction with
  | zero => simp
  | single_add j n γ hj hn ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]

theorem genericPsi_coeff_eval₂ {e : ℕ} {τ : Type*} (h : MvPolynomial (Fin e) (MvPowerSeries τ κ))
    (β : Fin e →₀ ℕ) (ν : τ →₀ ℕ) :
    coeff (Finsupp.sumElim β ν) (MvPolynomial.eval₂
      (MvPowerSeries.rename (Function.Embedding.inr : τ ↪ Fin e ⊕ τ)).toRingHom
      (fun j => (X (Sum.inl j) : MvPowerSeries (Fin e ⊕ τ) κ)) h) = coeff ν (h.coeff β) := by
  classical
  induction h using MvPolynomial.induction_on' with
  | monomial γ c =>
    rw [MvPolynomial.eval₂_monomial, genericPsi_prod_X_pow, coeff_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    have hval : ∀ i, (Finsupp.mapDomain Sum.inl γ : Fin e ⊕ τ →₀ ℕ) (Sum.inl i) = γ i :=
      fun i => Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _
    have hval' : ∀ t, (Finsupp.mapDomain Sum.inl γ : Fin e ⊕ τ →₀ ℕ) (Sum.inr t) = 0 := fun t => by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨i, hi⟩
      cases hi
    by_cases hγ : γ = β
    · subst hγ
      have hle : Finsupp.mapDomain Sum.inl γ ≤ Finsupp.sumElim γ ν := by
        intro s
        rcases s with i | t
        · rw [hval, Finsupp.sumElim_inl]
        · rw [hval', Finsupp.sumElim_inr]
          exact Nat.zero_le _
      have hsub : Finsupp.sumElim γ ν - Finsupp.mapDomain Sum.inl γ =
          Finsupp.embDomain Function.Embedding.inr ν := by
        ext s
        rcases s with i | t
        · rw [Finsupp.tsub_apply, hval, Finsupp.sumElim_inl, Nat.sub_self,
            Finsupp.embDomain_of_notMem_range]
          rintro ⟨t, ht⟩
          cases ht
        · rw [Finsupp.tsub_apply, hval', Finsupp.sumElim_inr, Nat.sub_zero,
            show (Sum.inr t : Fin e ⊕ τ) = Function.Embedding.inr t from rfl,
            Finsupp.embDomain_apply_self]
      rw [if_pos hle, if_pos rfl, hsub]
      exact MvPowerSeries.coeff_embDomain_rename _ _ _
    · rw [if_neg hγ, map_zero]
      split_ifs with hle
      · change coeff _ (MvPowerSeries.rename _ c) = 0
        refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
        rintro ⟨d', hd'⟩
        apply hγ
        ext i
        have h1 := DFunLike.congr_fun hd' (Sum.inl i)
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t, ht⟩; cases ht), Finsupp.tsub_apply, hval,
          Finsupp.sumElim_inl] at h1
        have h2 := hle (Sum.inl i)
        rw [hval, Finsupp.sumElim_inl] at h2
        omega
      · rfl
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, map_add, hp, hq, MvPolynomial.coeff_add_apply, map_add]

theorem genericPsi_degree_sumElim {e : ℕ} {τ : Type*} [Fintype τ] (β : Fin e →₀ ℕ) (ν : τ →₀ ℕ) :
    (Finsupp.sumElim β ν).degree = β.degree + ν.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp only [Finsupp.sumElim_inl, Finsupp.sumElim_inr]

end PowerSeriesSplit

end Descent

end LargeCharacteristic

end

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

section Theta

variable {Dr : Type*} [CommRing Dr] [IsLocalRing Dr] [IsNoetherianRing Dr] {e f : ℕ}

theorem genericPsi_theta_injective
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField Dr) →+* Dr) (hφ : IsProjection Dr φ)
    (I : Ideal Dr)
    (hI : I ≤ (Ideal.span (Set.range fun j : Fin e => φ (X (Sum.inl j)))).radical)
    (hsurj : Function.Surjective ((Ideal.Quotient.mk I).comp (φ.comp
      (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)).toRingHom))) :
    Function.Injective ((Ideal.Quotient.mk I).comp (φ.comp
      (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)).toRingHom)) := by
  set θ := (Ideal.Quotient.mk I).comp (φ.comp
      (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)).toRingHom) with hθ
  set s : Set Dr := Set.range fun j : Fin e => φ (X (Sum.inl j)) with hs
  have hdim : ringKrullDim Dr = ((e + f : ℕ) : WithBot ℕ∞) := by
    let _ := φ.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField Dr)) Dr := hφ.finite
    have : Algebra.IsIntegral (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField Dr)) Dr :=
      Algebra.IsIntegral.of_finite _ _
    have h1 := ringKrullDim_eq_of_isIntegral (A := MvPowerSeries (Fin e ⊕ Fin f) (ResidueField Dr))
      (B := Dr) hφ.injective
    rw [ringKrullDim_mvPowerSeries] at h1
    rw [← h1]
    simp
  have hsub : s ⊆ Ring.jacobson Dr := by
    rw [ringJacobson_eq_maximalIdeal]
    rintro _ ⟨j, rfl⟩
    have := hφ.isLocalHom
    exact map_nonunit φ _ ((genericPsi_mem_maximalIdeal_iff _).2 (MvPowerSeries.constantCoeff_X _))
  have henc : s.encard ≤ e := by
    calc s.encard ≤ (Set.univ : Set (Fin e)).encard := by
          rw [hs, ← Set.image_univ]; exact Set.encard_image_le _ _
      _ = e := by simp [Set.encard_univ]
  have h2 := ringKrullDim_le_ringKrullDim_quotient_add_encard s hsub
  have h3 : ringKrullDim (Dr ⧸ Ideal.span s) = ringKrullDim (Dr ⧸ (Ideal.span s).radical) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  have h4 : ringKrullDim (Dr ⧸ (Ideal.span s).radical) ≤ ringKrullDim (Dr ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hI) (Ideal.Quotient.factor_surjective hI)
  have hmain : ((e + f : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Dr ⧸ I) + e := by
    rw [← hdim]
    refine le_trans h2 ?_
    rw [h3]
    gcongr
    exact_mod_cast henc
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  have hlift : ∀ a ∈ Ideal.span {r}, θ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hr, mul_zero]
  have h5 : ringKrullDim (Dr ⧸ I) ≤
      ringKrullDim (MvPowerSeries (Fin f) (ResidueField Dr) ⧸ Ideal.span {r}) := by
    refine ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ θ hlift) ?_
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have h6 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hr0)
  rw [ringKrullDim_mvPowerSeries, Fintype.card_fin] at h6
  have h7 : ((e + f : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Fin f) (ResidueField Dr) ⧸ Ideal.span {r}) + e :=
    le_trans hmain (by gcongr)
  generalize ringKrullDim (MvPowerSeries (Fin f) (ResidueField Dr) ⧸ Ideal.span {r}) = x at h6 h7
  induction x using WithBot.recBotCoe with
  | bot => simp at h7
  | coe x =>
    induction x using ENat.recTopCoe with
    | top =>
      have h6' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((f : ℕ∞) : WithBot ℕ∞) := by
        have h8 : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
          rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
        rw [← h8]
        exact_mod_cast h6
      exact absurd (WithBot.coe_le_coe.1 h6') (by simp)
    | coe n =>
      have h6' : n + 1 ≤ f := by exact_mod_cast h6
      have h7' : e + f ≤ n + e := by exact_mod_cast h7
      omega

end Theta

end Descent

end LargeCharacteristic

end

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

theorem genericPsi_weightedMonomialIdeal_le {O : Type*} [CommRing O] {e : ℕ} (Y : Fin e → O)
    (w : Fin e → ℝ) {a : ℝ} (ha : 0 < a) :
    weightedMonomialIdeal Y w a ≤ Ideal.span (Set.range Y) := by
  rw [weightedMonomialIdeal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  have hex : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ j, (b j : ℝ) * w j = 0 := Finset.sum_eq_zero (fun j _ => by rw [h j]; simp)
    linarith
  obtain ⟨j, hj⟩ := hex
  rw [SetLike.mem_coe, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self j)) _ (Nat.pos_of_ne_zero hj))

namespace GenericData

universe u

variable {B : Type u} [CommRing B] [IsNoetherianRing B] (D : GenericData B)

theorem genericPsi_x_pow_mem (i : Fin D.m) : D.x i ^ D.μ ∈ Ideal.span (Set.range D.Y) := by
  have h : D.x i ^ D.μ = -∑ l ∈ Finset.Icc 1 D.μ, D.c i l * D.x i ^ (D.μ - l) :=
    eq_neg_of_add_eq_zero_left (D.relation i)
  rw [h]
  refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hl
  exact genericPsi_weightedMonomialIdeal_le _ _ (Nat.cast_pos.2 (by omega)) (D.c_mem i l h1 h2)

variable (z : Ideal B) [z.IsPrime] {f : ℕ}

theorem genericPsi_PD_le_radical
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j))) :
    D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z))) ≤
      (Ideal.span (Set.range fun j : Fin D.e => φ (X (Sum.inl j)))).radical := by
  set ιB := (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
    (algebraMap B (Localization.AtPrime z)) with hιB
  have hYJ : Ideal.map ιB (Ideal.span (Set.range D.Y)) ≤
      Ideal.span (Set.range fun j : Fin D.e => φ (X (Sum.inl j))) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨j, hY j⟩
  rw [GenericData.P, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨D.μ, ?_⟩
    rw [← map_pow]
    exact hYJ (Ideal.mem_map_of_mem _ (D.genericPsi_x_pow_mem i))
  · exact Ideal.le_radical (hYJ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)))

theorem genericPsi_theta_surjective
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i)))) :
    Function.Surjective ((Ideal.Quotient.mk (D.P.map
      ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z))))).comp (φ.comp
      (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f)).toRingHom)) := by
  set PD := D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
    (algebraMap B (Localization.AtPrime z))) with hPD
  intro w
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨F, rfl⟩ := hsurj y
  set G := MvPolynomial.constantCoeff F with hG
  refine ⟨MvPowerSeries.killCompl Function.Embedding.inr G, ?_⟩
  have h1 : (Ideal.Quotient.mk PD).comp (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))) =
      (Ideal.Quotient.mk PD).comp (φ.comp MvPolynomial.constantCoeff) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
        MvPolynomial.constantCoeff_X, map_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  have h2 := DFunLike.congr_fun h1 F
  have h3 : φ (G - MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f)
      (MvPowerSeries.killCompl Function.Embedding.inr G)) ∈ PD := by
    have hm := Ideal.mem_map_of_mem φ (genericPsi_sub_rename_mem_span G)
    refine (?_ : Ideal.map φ _ ≤ PD) hm
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, hY j]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  simp only [RingHom.coe_comp, Function.comp_apply] at h2 ⊢
  rw [h2]
  apply Ideal.Quotient.eq.2
  have h4 : φ ((MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f)).toRingHom
      (MvPowerSeries.killCompl Function.Embedding.inr G)) - φ G =
      -φ (G - MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f)
        (MvPowerSeries.killCompl Function.Embedding.inr G)) := by
    rw [map_sub]
    simp
  rw [h4]
  exact PD.neg_mem h3

end GenericData

end Descent

end LargeCharacteristic

end

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

theorem genericPsi_mem_pow_iff {V Dr : Type*} [CommRing V] [IsLocalRing V] [CommRing Dr]
    [IsLocalRing Dr] (PD : Ideal Dr) (hPD : PD ≤ maximalIdeal Dr) (θ : V →+* Dr ⧸ PD)
    (hθ : Function.Bijective θ) (j : ℕ) (v : V) :
    v ∈ maximalIdeal V ^ j ↔ θ v ∈ (maximalIdeal Dr ^ j).map (Ideal.Quotient.mk PD) := by
  have hloc : IsLocalHom (Ideal.Quotient.mk PD) := isLocalHom_of_le_jacobson_bot PD (by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact hPD)
  let θe := RingEquiv.ofBijective θ hθ
  have hm : (maximalIdeal V).map θe = (maximalIdeal Dr).map (Ideal.Quotient.mk PD) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro w hw
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (θe w)
      rw [Ideal.mem_comap, ← hy]
      refine Ideal.mem_map_of_mem _ ?_
      rw [mem_maximalIdeal, mem_nonunits_iff] at hw ⊢
      intro hu
      apply hw
      have h1 : IsUnit (θe w) := hy ▸ hu.map (Ideal.Quotient.mk PD)
      simpa using h1.map θe.symm
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap]
      have hw : θe (θe.symm (Ideal.Quotient.mk PD y)) = Ideal.Quotient.mk PD y := θe.apply_symm_apply _
      rw [← hw]
      refine Ideal.mem_map_of_mem _ ?_
      rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      intro hu
      apply hy
      have h1 : IsUnit (Ideal.Quotient.mk PD y) := by
        rw [← hw]
        exact hu.map θe
      exact (isUnit_map_iff (Ideal.Quotient.mk PD) y).1 h1
  rw [Ideal.map_pow, ← hm, ← Ideal.map_pow]
  constructor
  · intro h
    exact Ideal.mem_map_of_mem θe h
  · intro h
    rw [← Ideal.comap_symm, Ideal.mem_comap] at h
    have h2 : θe.symm (θ v) = v := θe.symm_apply_apply v
    rwa [h2] at h

theorem genericPsi_mem_sup_of_map {O Dr : Type*} [CommRing O] [IsLocalRing O] [CommRing Dr]
    [IsLocalRing Dr] {ι : O →+* Dr} (hι : LocalInvariant.IsLocalCompletion ι) (J : Ideal O) (j : ℕ)
    (x : O) (hx : ι x ∈ J.map ι ⊔ maximalIdeal Dr ^ j) : x ∈ J ⊔ maximalIdeal O ^ j := by
  have key : ∀ y ∈ J.map ι, ∃ a ∈ J, y - ι a ∈ maximalIdeal Dr ^ j := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨a, ha, by rw [sub_self]; exact Ideal.zero_mem _⟩
    | zero => exact ⟨0, J.zero_mem, by rw [map_zero, sub_self]; exact Ideal.zero_mem _⟩
    | add y1 y2 _ _ h1 h2 =>
      obtain ⟨a1, ha1, h1⟩ := h1
      obtain ⟨a2, ha2, h2⟩ := h2
      refine ⟨a1 + a2, J.add_mem ha1 ha2, ?_⟩
      have : y1 + y2 - ι (a1 + a2) = (y1 - ι a1) + (y2 - ι a2) := by rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ h1 h2
    | smul d y _ h =>
      obtain ⟨a, ha, h⟩ := h
      obtain ⟨o, ho⟩ := hι.surjective_mod_pow j (Ideal.Quotient.mk _ d)
      have ho' : ι o - d ∈ maximalIdeal Dr ^ j := Ideal.Quotient.eq.1 ho
      refine ⟨o * a, J.mul_mem_left _ ha, ?_⟩
      have : d • y - ι (o * a) = d * (y - ι a) - (ι o - d) * ι a := by
        rw [smul_eq_mul, map_mul]; ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ ho')
  obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a, ha, hya⟩ := key y hy
  have h1 : ι (x - a) ∈ maximalIdeal Dr ^ j := by
    have : ι (x - a) = (y - ι a) + w := by rw [map_sub, ← hyw]; ring
    rw [this]
    exact Ideal.add_mem _ hya hw
  have h2 : x - a ∈ maximalIdeal O ^ j := by
    rw [← hι.comap_pow j]
    exact h1
  have : x = a + (x - a) := by ring
  rw [this]
  exact Submodule.add_mem_sup ha h2

namespace GenericData

universe u

variable {B : Type u} [CommRing B] [IsNoetherianRing B] (D : GenericData B)
  (z : Ideal B) [z.IsPrime] {f : ℕ}

def genericPsi_PD : Ideal (Completion (Localization.AtPrime z)) :=
  D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
    (algebraMap B (Localization.AtPrime z)))

def genericPsi_theta
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z)) :
    MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z) ⧸ D.genericPsi_PD z :=
  (Ideal.Quotient.mk (D.genericPsi_PD z)).comp (φ.comp
    (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f)).toRingHom)

theorem genericPsi_PD_le (hz : D.P ≤ z) :
    D.genericPsi_PD z ≤ maximalIdeal (Completion (Localization.AtPrime z)) := by
  have hι := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime z)
  have := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι
  rw [genericPsi_PD, Ideal.map_le_iff_le_comap]
  intro b hb
  rw [Ideal.mem_comap, RingHom.comp_apply]
  refine map_nonunit _ _ ?_
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime z) z b).2 (hz hb)

theorem genericPsi_theta_bijective {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra k B]
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i)))) :
    Function.Bijective (D.genericPsi_theta z φ) := by
  have hpB : ((p : ℕ) : B) = 0 := by
    rw [← map_natCast (algebraMap k B), CharP.cast_eq_zero, map_zero]
  have hpO : ((p : ℕ) : Localization.AtPrime z) = 0 := by
    rw [← map_natCast (algebraMap B (Localization.AtPrime z)), hpB, map_zero]
  have : CharP (Localization.AtPrime z) p := PBasisRegular.charP_of_cast_eq_zero hpO
  have : IsNoetherianRing (Completion (Localization.AtPrime z)) :=
    completion_isNoetherianRing (Localization.AtPrime z) p
  have hs := D.genericPsi_theta_surjective z φ hY hsurj
  exact ⟨genericPsi_theta_injective φ hφ _ (D.genericPsi_PD_le_radical z φ hY) hs, hs⟩

theorem genericPsi_theta_alpha
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))))
    (hα : ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) b) ∈
      D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z))))
    (b : B) :
    D.genericPsi_theta z φ (α (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk (D.genericPsi_PD z)
        (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b)) := by
  apply Ideal.Quotient.eq.2
  have h := hα b
  rw [genericPsi_liftU_eq_rename] at h
  exact h

end GenericData

end Descent

end LargeCharacteristic

end

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

namespace GenericData

universe u

variable {B : Type u} [CommRing B] [IsNoetherianRing B] (D : GenericData B)
  (z : Ideal B) [z.IsPrime] {f : ℕ}
  (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
  (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))))

theorem genericPsi_alpha_isUnit (hθ : Function.Bijective (D.genericPsi_theta z φ))
    (hR0 : ∀ b : B, D.genericPsi_theta z φ (α (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk (D.genericPsi_PD z)
        (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b)))
    (a : D.A) (ha : a ∉ z.map (Ideal.Quotient.mk D.P)) : IsUnit (α a) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hb : b ∉ z := fun h => ha (Ideal.mem_map_of_mem _ h)
  have hu : IsUnit (D.genericPsi_theta z φ (α (Ideal.Quotient.mk D.P b))) := by
    rw [hR0 b]
    exact (((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime z) z b).2 hb).map _).map _
  have h2 := hu.map (RingEquiv.ofBijective _ hθ).symm
  have h3 : (RingEquiv.ofBijective _ hθ).symm (D.genericPsi_theta z φ (α (Ideal.Quotient.mk D.P b))) =
      α (Ideal.Quotient.mk D.P b) := (RingEquiv.ofBijective _ hθ).symm_apply_apply _
  rwa [h3] at h2

theorem genericPsi_alpha_mem_maximalIdeal (hz : D.P ≤ z)
    (hθ : Function.Bijective (D.genericPsi_theta z φ))
    (hR0 : ∀ b : B, D.genericPsi_theta z φ (α (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk (D.genericPsi_PD z)
        (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b)))
    (a : D.A) (ha : a ∈ z.map (Ideal.Quotient.mk D.P)) :
    α a ∈ maximalIdeal (MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z)))) := by
  obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
  have hι := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime z)
  have := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι
  have h := (genericPsi_mem_pow_iff (D.genericPsi_PD z) (D.genericPsi_PD_le z hz) _ hθ 1
    (α (Ideal.Quotient.mk D.P b))).2
  rw [pow_one] at h
  have hm : D.genericPsi_theta z φ (α (Ideal.Quotient.mk D.P b)) ∈
      (maximalIdeal (Completion (Localization.AtPrime z))).map (Ideal.Quotient.mk (D.genericPsi_PD z)) := by
    rw [hR0 b]
    refine Ideal.mem_map_of_mem _ (map_nonunit _ _ ?_)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime z) z b).2 hb
  have h' := h hm
  rwa [pow_one] at h'

theorem genericPsi_alpha_pow_mem (hz : D.P ≤ z)
    (hθ : Function.Bijective (D.genericPsi_theta z φ))
    (hR0 : ∀ b : B, D.genericPsi_theta z φ (α (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk (D.genericPsi_PD z)
        (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b)))
    (c : D.A) (j : ℕ)
    (hc : α c ∈ maximalIdeal (MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z)))) ^ j) :
    ∃ t : D.A, t ∉ z.map (Ideal.Quotient.mk D.P) ∧ t * c ∈ (z.map (Ideal.Quotient.mk D.P)) ^ j := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h1 := (genericPsi_mem_pow_iff _ (D.genericPsi_PD_le z hz) _ hθ j _).1 hc
  rw [hR0 b, Ideal.mem_quotient_iff_mem_sup, genericPsi_PD] at h1
  have hι := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime z)
  have h2 : algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
      (algebraMap B (Localization.AtPrime z) b) ∈
      (D.P.map (algebraMap B (Localization.AtPrime z))).map
        (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))) ⊔
      maximalIdeal (Completion (Localization.AtPrime z)) ^ j := by
    rw [sup_comm, Ideal.map_map]
    exact h1
  have h3 := genericPsi_mem_sup_of_map hι _ j _ h2
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, ← Ideal.map_sup] at h3
  obtain ⟨⟨x1, x2⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (M := z.primeCompl)
    (S := Localization.AtPrime z)).1 h3
  rw [← map_mul] at hx
  obtain ⟨c, hc'⟩ := (IsLocalization.eq_iff_exists (M := z.primeCompl)
    (S := Localization.AtPrime z)).1 hx
  refine ⟨Ideal.Quotient.mk D.P (c * x2), ?_, ?_⟩
  · rw [Ideal.mem_quotient_iff_mem hz]
    intro h
    rcases (inferInstance : z.IsPrime).mem_or_mem h with h' | h'
    · exact c.2 h'
    · exact x2.2 h'
  · rw [← map_mul, show (c : B) * x2 * b = c * (b * x2) by ring, hc', ← Ideal.map_pow,
      Ideal.mem_quotient_iff_mem_sup, sup_comm]
    exact Ideal.mul_mem_left _ _ x1.2

theorem genericPsi_alpha_approx (hz : D.P ≤ z)
    (hθ : Function.Bijective (D.genericPsi_theta z φ))
    (hR0 : ∀ b : B, D.genericPsi_theta z φ (α (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk (D.genericPsi_PD z)
        (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b)))
    (g : MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z)))) (j : ℕ) :
    ∃ a t : D.A, t ∉ z.map (Ideal.Quotient.mk D.P) ∧
      α a - α t * g ∈ maximalIdeal (MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z)))) ^ j := by
  have hι := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime z)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (D.genericPsi_theta z φ g)
  obtain ⟨o, ho⟩ := hι.surjective_mod_pow j (Ideal.Quotient.mk _ y)
  have ho' : algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) o - y ∈
      maximalIdeal (Completion (Localization.AtPrime z)) ^ j := Ideal.Quotient.eq.1 ho
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective z.primeCompl o
  refine ⟨Ideal.Quotient.mk D.P b, Ideal.Quotient.mk D.P s, ?_, ?_⟩
  · rw [Ideal.mem_quotient_iff_mem hz]
    exact s.2
  · apply (genericPsi_mem_pow_iff _ (D.genericPsi_PD_le z hz) _ hθ j _).2
    rw [map_sub, map_mul, hR0 b, hR0 s, ← hy, ← map_mul, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    have hspec : algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (IsLocalization.mk' (Localization.AtPrime z) b s) *
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) s) =
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b) := by
      rw [← map_mul, IsLocalization.mk'_spec]
    rw [← hspec]
    have : algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (IsLocalization.mk' (Localization.AtPrime z) b s) *
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) s) -
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) s) * y =
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) s) *
        (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (IsLocalization.mk' (Localization.AtPrime z) b s) - y) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ ho'

end GenericData

end Descent

end LargeCharacteristic

end

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

section PolynomialCompletion

variable {A : Type*} [CommRing A] (𝔷 : Ideal A) [𝔷.IsPrime] {κ : Type*} [Field κ] {f : ℕ}
  (α : A →+* MvPowerSeries (Fin f) κ)

def genericPsi_psi0 (e : ℕ) : MvPolynomial (Fin e) A →+* MvPowerSeries (Fin e ⊕ Fin f) κ :=
  MvPolynomial.eval₂Hom ((MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)).toRingHom.comp α)
    fun j => X (Sum.inl j)

theorem genericPsi_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (i : ℕ) :
    I ^ i ≤ J ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

theorem genericPsi_psi0_constantCoeff (e : ℕ) (r : MvPolynomial (Fin e) A) :
    constantCoeff (genericPsi_psi0 α e r) = constantCoeff (α (MvPolynomial.constantCoeff r)) := by
  have h : (constantCoeff : MvPowerSeries (Fin e ⊕ Fin f) κ →+* κ).comp (genericPsi_psi0 α e) =
      ((constantCoeff : MvPowerSeries (Fin f) κ →+* κ).comp α).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [genericPsi_psi0, MvPowerSeries.constantCoeff_rename]
    · intro j
      simp [genericPsi_psi0]
  exact DFunLike.congr_fun h r

theorem genericPsi_primeSpan_mem_iff {e : ℕ} (𝔭 : Ideal (MvPolynomial (Fin e) A))
    (h𝔭 : 𝔭 = Ideal.span ((MvPolynomial.C '' (𝔷 : Set A)) ∪ Set.range MvPolynomial.X))
    (r : MvPolynomial (Fin e) A) : r ∈ 𝔭 ↔ MvPolynomial.constantCoeff r ∈ 𝔷 := by
  constructor
  · intro hr
    have hle : 𝔭 ≤ 𝔷.comap MvPolynomial.constantCoeff := by
      rw [h𝔭, Ideal.span_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
      · simpa using ha
      · simp
    exact hle hr
  · intro hr
    have h1 : r - MvPolynomial.C (MvPolynomial.constantCoeff r) ∈
        Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin e)) : Set (MvPolynomial (Fin e) A)) := by
      rw [MvPolynomial.mem_ideal_span_X_image]
      intro m hm
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl,
          ← MvPolynomial.constantCoeff_eq, sub_self] at hm
        exact hm rfl
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
      exact ⟨i, Set.mem_univ _, hi⟩
    have h2 : r = MvPolynomial.C (MvPolynomial.constantCoeff r) +
        (r - MvPolynomial.C (MvPolynomial.constantCoeff r)) := by ring
    rw [h2, h𝔭]
    refine Ideal.add_mem _ (Ideal.subset_span (Or.inl ⟨_, hr, rfl⟩)) ?_
    refine (Ideal.span_mono ?_) h1
    rw [Set.image_univ]
    exact Set.subset_union_right

theorem genericPsi_psi0_isUnit {e : ℕ} (hU : ∀ a, a ∉ 𝔷 → IsUnit (α a))
    (𝔭 : Ideal (MvPolynomial (Fin e) A))
    (h𝔭 : 𝔭 = Ideal.span ((MvPolynomial.C '' (𝔷 : Set A)) ∪ Set.range MvPolynomial.X))
    (r : MvPolynomial (Fin e) A) (hr : r ∉ 𝔭) : IsUnit (genericPsi_psi0 α e r) := by
  rw [genericPsi_primeSpan_mem_iff 𝔷 𝔭 h𝔭] at hr
  rw [MvPowerSeries.isUnit_iff_constantCoeff, genericPsi_psi0_constantCoeff]
  exact (MvPowerSeries.isUnit_iff_constantCoeff.1 (hU _ hr))

theorem genericPsi_psi0_mem_pow {e : ℕ}
    (hR2 : ∀ (c : A) (j : ℕ), α c ∈ maximalIdeal (MvPowerSeries (Fin f) κ) ^ j →
      ∃ t : A, t ∉ 𝔷 ∧ t * c ∈ 𝔷 ^ j)
    (𝔭 : Ideal (MvPolynomial (Fin e) A))
    (h𝔭 : 𝔭 = Ideal.span ((MvPolynomial.C '' (𝔷 : Set A)) ∪ Set.range MvPolynomial.X))
    (r : MvPolynomial (Fin e) A) (k : ℕ)
    (hr : genericPsi_psi0 α e r ∈ maximalIdeal (MvPowerSeries (Fin e ⊕ Fin f) κ) ^ k) :
    ∃ t, t ∉ 𝔭 ∧ t * r ∈ 𝔭 ^ k := by
  classical
  have hcoef : ∀ (β : Fin e →₀ ℕ) (ν : Fin f →₀ ℕ),
      coeff (Finsupp.sumElim β ν) (genericPsi_psi0 α e r) = coeff ν (α (r.coeff β)) := by
    intro β ν
    have h : genericPsi_psi0 α e r = MvPolynomial.eval₂
        (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)).toRingHom
        (fun j => (X (Sum.inl j) : MvPowerSeries (Fin e ⊕ Fin f) κ)) (MvPolynomial.map α r) := by
      rw [MvPolynomial.eval₂_map]
      rfl
    rw [h, genericPsi_coeff_eval₂, MvPolynomial.coeff_map]
  have hord := genericPsi_le_order_of_mem_pow hr
  have hβ : ∀ β : Fin e →₀ ℕ, β.degree < k →
      α (r.coeff β) ∈ maximalIdeal (MvPowerSeries (Fin f) κ) ^ (k - β.degree) := by
    intro β hb
    apply genericPsi_mem_pow_of_le_order
    refine MvPowerSeries.nat_le_order fun ν hν => ?_
    rw [← hcoef]
    apply MvPowerSeries.coeff_of_lt_order
    refine lt_of_lt_of_le ?_ hord
    rw [genericPsi_degree_sumElim]
    exact_mod_cast (by omega : β.degree + ν.degree < k)
  have hT : ∀ β : Fin e →₀ ℕ, ∃ t : A, t ∉ 𝔷 ∧
      (β.degree < k → t * r.coeff β ∈ 𝔷 ^ (k - β.degree)) := by
    intro β
    by_cases hb : β.degree < k
    · obtain ⟨t, ht, htc⟩ := hR2 _ _ (hβ β hb)
      exact ⟨t, ht, fun _ => htc⟩
    · exact ⟨1, fun h => (inferInstance : 𝔷.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h),
        fun h => absurd h hb⟩
  choose t ht htc using hT
  have hTz : ∏ β ∈ r.support, t β ∉ 𝔷 := by
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨β, -, hβ'⟩
    exact ht β hβ'
  have hmem : ∀ a, a ∈ 𝔷 → MvPolynomial.C a ∈ 𝔭 := fun a ha => by
    rw [h𝔭]
    exact Ideal.subset_span (Or.inl ⟨a, ha, rfl⟩)
  have hX : ∀ j, (MvPolynomial.X j : MvPolynomial (Fin e) A) ∈ 𝔭 := fun j => by
    rw [h𝔭]
    exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  refine ⟨MvPolynomial.C (∏ β ∈ r.support, t β), fun h => hTz ?_, ?_⟩
  · have := (genericPsi_primeSpan_mem_iff 𝔷 𝔭 h𝔭 _).1 h
    simpa using this
  have hmono : ∀ β : Fin e →₀ ℕ, MvPolynomial.monomial β (1 : A) ∈ 𝔭 ^ β.degree := by
    intro β
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (hX j) _
  have hCpow : ∀ (a : A) (i : ℕ), a ∈ 𝔷 ^ i → MvPolynomial.C a ∈ 𝔭 ^ i := by
    intro a i ha
    have hle : Ideal.map MvPolynomial.C (𝔷 ^ i) ≤ 𝔭 ^ i := by
      rw [Ideal.map_pow]
      exact genericPsi_pow_mono (Ideal.map_le_iff_le_comap.2 fun a ha => hmem a ha) i
    exact hle (Ideal.mem_map_of_mem _ ha)
  rw [show MvPolynomial.C (∏ β ∈ r.support, t β) * r = ∑ β ∈ r.support,
      MvPolynomial.C (∏ γ ∈ r.support, t γ) * MvPolynomial.monomial β (r.coeff β) by
    rw [← Finset.mul_sum, ← MvPolynomial.as_sum]]
  refine Ideal.sum_mem _ fun β hβs => ?_
  rw [MvPolynomial.C_mul_monomial]
  have hsplit : MvPolynomial.monomial β ((∏ γ ∈ r.support, t γ) * r.coeff β) =
      MvPolynomial.C ((∏ γ ∈ r.support, t γ) * r.coeff β) * MvPolynomial.monomial β 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hsplit]
  by_cases hb : β.degree < k
  · have h1 : (∏ γ ∈ r.support, t γ) * r.coeff β ∈ 𝔷 ^ (k - β.degree) := by
      rw [← Finset.mul_prod_erase _ _ hβs, mul_comm (t β), mul_assoc]
      exact Ideal.mul_mem_left _ _ (htc β hb)
    have h2 := Ideal.mul_mem_mul (hCpow _ _ h1) (hmono β)
    rwa [← pow_add, Nat.sub_add_cancel hb.le] at h2
  · push Not at hb
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hb (hmono β))

end PolynomialCompletion

end Descent

end LargeCharacteristic

end

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

section PolynomialCompletionMain

variable {A : Type*} [CommRing A] (𝔷 : Ideal A) [𝔷.IsPrime] {κ : Type*} [Field κ] {f : ℕ}
  (α : A →+* MvPowerSeries (Fin f) κ)

theorem genericPsi_exists_isLocalCompletion {e : ℕ}
    (hU : ∀ a, a ∉ 𝔷 → IsUnit (α a))
    (hM : ∀ a, a ∈ 𝔷 → α a ∈ maximalIdeal (MvPowerSeries (Fin f) κ))
    (hR2 : ∀ (c : A) (j : ℕ), α c ∈ maximalIdeal (MvPowerSeries (Fin f) κ) ^ j →
      ∃ t : A, t ∉ 𝔷 ∧ t * c ∈ 𝔷 ^ j)
    (hR3 : ∀ (g : MvPowerSeries (Fin f) κ) (j : ℕ), ∃ a t : A, t ∉ 𝔷 ∧
      α a - α t * g ∈ maximalIdeal (MvPowerSeries (Fin f) κ) ^ j)
    (𝔭 : Ideal (MvPolynomial (Fin e) A)) [𝔭.IsPrime]
    (h𝔭 : 𝔭 = Ideal.span ((MvPolynomial.C '' (𝔷 : Set A)) ∪ Set.range MvPolynomial.X)) :
    ∃ ψ : Localization.AtPrime 𝔭 →+* MvPowerSeries (Fin e ⊕ Fin f) κ,
      LocalInvariant.IsLocalCompletion ψ ∧
      ψ.comp (algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime 𝔭)) = genericPsi_psi0 α e := by
  classical
  have hunit : ∀ y : 𝔭.primeCompl, IsUnit (genericPsi_psi0 α e y) :=
    fun y => genericPsi_psi0_isUnit 𝔷 α hU 𝔭 h𝔭 y y.2
  let ψ : Localization.AtPrime 𝔭 →+* MvPowerSeries (Fin e ⊕ Fin f) κ :=
    IsLocalization.lift (M := 𝔭.primeCompl) (S := Localization.AtPrime 𝔭) hunit
  have hψc : ψ.comp (algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime 𝔭)) =
      genericPsi_psi0 α e :=
    IsLocalization.lift_comp (M := 𝔭.primeCompl) (S := Localization.AtPrime 𝔭) hunit
  have hψa : ∀ r, ψ (algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime 𝔭) r) =
      genericPsi_psi0 α e r := fun r => DFunLike.congr_fun hψc r
  have hψmk : ∀ (r : MvPolynomial (Fin e) A) (s : 𝔭.primeCompl),
      ψ (IsLocalization.mk' (Localization.AtPrime 𝔭) r s) * genericPsi_psi0 α e s =
        genericPsi_psi0 α e r := by
    intro r s
    have h := congrArg ψ (IsLocalization.mk'_spec (M := 𝔭.primeCompl) (Localization.AtPrime 𝔭) r s)
    rwa [map_mul, hψa, hψa] at h
  have hmS : maximalIdeal (Localization.AtPrime 𝔭) =
      𝔭.map (algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime 𝔭)) :=
    Localization.AtPrime.map_eq_maximalIdeal.symm
  have hS5 : (maximalIdeal (Localization.AtPrime 𝔭)).map ψ ≤
      maximalIdeal (MvPowerSeries (Fin e ⊕ Fin f) κ) := by
    rw [hmS, Ideal.map_map, hψc, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, genericPsi_mem_maximalIdeal_iff, genericPsi_psi0_constantCoeff]
    exact (genericPsi_mem_maximalIdeal_iff _).1 (hM _ ((genericPsi_primeSpan_mem_iff 𝔷 𝔭 h𝔭 r).1 hr))
  have hS9 : ∀ (g : MvPowerSeries (Fin f) κ) (j : ℕ), g ∈ maximalIdeal (MvPowerSeries (Fin f) κ) ^ j →
      MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) g ∈
        maximalIdeal (MvPowerSeries (Fin e ⊕ Fin f) κ) ^ j := by
    intro g j hg
    have hle : (maximalIdeal (MvPowerSeries (Fin f) κ)).map
        (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)) ≤
        maximalIdeal (MvPowerSeries (Fin e ⊕ Fin f) κ) := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, genericPsi_mem_maximalIdeal_iff, MvPowerSeries.constantCoeff_rename]
      exact (genericPsi_mem_maximalIdeal_iff _).1 hx
    have h1 := Ideal.mem_map_of_mem
      (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)) hg
    rw [Ideal.map_pow] at h1
    exact genericPsi_pow_mono hle j h1
  have hC : ∀ b : A, genericPsi_psi0 α e (MvPolynomial.C b) =
      MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) (α b) := fun b => by
    simp [genericPsi_psi0]
  have hL : ∀ (k : ℕ) (g : MvPowerSeries (Fin f) κ), ∃ x,
      MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) g - ψ x ∈
        maximalIdeal (MvPowerSeries (Fin e ⊕ Fin f) κ) ^ k := by
    intro k g
    obtain ⟨a, t, ht, hat⟩ := hR3 g k
    have hCt : (MvPolynomial.C t : MvPolynomial (Fin e) A) ∈ 𝔭.primeCompl := fun h =>
      ht (by simpa using (genericPsi_primeSpan_mem_iff 𝔷 𝔭 h𝔭 _).1 h)
    refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔭) (MvPolynomial.C a) ⟨_, hCt⟩, ?_⟩
    have hspec := hψmk (MvPolynomial.C a) ⟨_, hCt⟩
    simp only at hspec
    rw [hC, hC] at hspec
    have hu : IsUnit (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) (α t)) :=
      (hU t ht).map _
    refine (Ideal.mul_unit_mem_iff_mem _ hu).1 ?_
    have h1 : (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) g -
        ψ (IsLocalization.mk' (Localization.AtPrime 𝔭) (MvPolynomial.C a) ⟨_, hCt⟩)) *
        MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) (α t) =
        -MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f) (α a - α t * g) := by
      rw [sub_mul, hspec, map_sub, map_mul]
      ring
    rw [h1]
    exact neg_mem (hS9 _ _ hat)
  have hXi : ∀ i : Fin e, ψ (algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime 𝔭)
      (MvPolynomial.X i)) = X (Sum.inl i) := fun i => by
    rw [hψa]
    simp [genericPsi_psi0]
  have hii : ∀ k j, j ≤ k → ∀ G : MvPowerSeries (Fin e ⊕ Fin f) κ, ∃ x,
      G - ψ x ∈ maximalIdeal (MvPowerSeries (Fin e ⊕ Fin f) κ) ^ j := by
    intro k j
    induction j with
    | zero => exact fun _ G => ⟨0, by simp⟩
    | succ j ih =>
      intro hj G
      have hx := fun i => ih (by omega) (genericPsi_peelY i G)
      choose x hx using hx
      obtain ⟨x0, hx0⟩ := hL k (MvPowerSeries.killCompl Function.Embedding.inr G)
      refine ⟨x0 + ∑ i, algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime 𝔭)
        (MvPolynomial.X i) * x i, ?_⟩
      have hdec := genericPsi_eq_rename_killCompl_add G
      have h1 : G - ψ (x0 + ∑ i, algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime 𝔭)
          (MvPolynomial.X i) * x i) =
          (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin e ⊕ Fin f)
            (MvPowerSeries.killCompl Function.Embedding.inr G) - ψ x0) +
          ∑ i, X (Sum.inl i) * (genericPsi_peelY i G - ψ (x i)) := by
        rw [map_add, map_sum]
        simp only [map_mul, hXi, mul_sub, Finset.sum_sub_distrib]
        nth_rewrite 1 [hdec]
        ring
      rw [h1]
      refine Ideal.add_mem _ (Ideal.pow_le_pow_right hj hx0) (Ideal.sum_mem _ fun i _ => ?_)
      rw [pow_succ']
      exact Ideal.mul_mem_mul ((genericPsi_mem_maximalIdeal_iff _).2 (MvPowerSeries.constantCoeff_X _))
        (hx i)
  refine ⟨ψ, ⟨genericPsi_isAdicComplete, fun k => ?_, fun k => ?_⟩, hψc⟩
  · apply le_antisymm
    · intro x hx
      rw [Ideal.mem_comap] at hx
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl x
      change ψ (IsLocalization.mk' (Localization.AtPrime 𝔭) r s) ∈ _ at hx
      change IsLocalization.mk' (Localization.AtPrime 𝔭) r s ∈ _
      have hr : genericPsi_psi0 α e r ∈ maximalIdeal (MvPowerSeries (Fin e ⊕ Fin f) κ) ^ k := by
        rw [← hψmk r s]
        exact Ideal.mul_mem_right _ _ hx
      obtain ⟨t, ht, htr⟩ := genericPsi_psi0_mem_pow 𝔷 α hR2 𝔭 h𝔭 r k hr
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      refine Ideal.mul_mem_right _ _ ?_
      have hu : IsUnit (algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime 𝔭) t) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭 t).2 ht
      refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
      rw [← map_mul, hmS, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ htr
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact genericPsi_pow_mono hS5 k
  · intro w
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨x, hx⟩ := hii k k le_rfl G
    refine ⟨x, Ideal.Quotient.eq.2 ?_⟩
    rw [← neg_sub]
    exact neg_mem hx

end PolynomialCompletionMain

namespace GenericData

universe u

variable {B : Type u} [CommRing B] [IsNoetherianRing B] (D : GenericData B)

theorem genericPsi_isLocalCompletion (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra k B] (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) {f : ℕ}
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))))
    (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))))
    (hα : ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) b) ∈
      D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z))))
    [(D.primeR z).IsPrime] :
    ∃ ψ : Localization.AtPrime (D.primeR z) →+*
        MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))),
      LocalInvariant.IsLocalCompletion ψ ∧
      ψ.comp (algebraMap D.polyRing (Localization.AtPrime (D.primeR z))) =
        MvPolynomial.eval₂Hom ((genericInitialLiftU _ D.e f).toRingHom.comp α)
          fun j => (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin D.e ⊕ Fin f) _) := by
  have hθ := D.genericPsi_theta_bijective z (k := k) (p := p) φ hφ hY hsurj
  have hR0 := D.genericPsi_theta_alpha z φ α hα
  have : (z.map (Ideal.Quotient.mk D.P)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hz
  obtain ⟨ψ, hψ, hψc⟩ := genericPsi_exists_isLocalCompletion (z.map (Ideal.Quotient.mk D.P)) α
    (D.genericPsi_alpha_isUnit z φ α hθ hR0) (D.genericPsi_alpha_mem_maximalIdeal z φ α hz hθ hR0)
    (D.genericPsi_alpha_pow_mem z φ α hz hθ hR0) (D.genericPsi_alpha_approx z φ α hz hθ hR0)
    (D.primeR z) rfl
  refine ⟨ψ, hψ, ?_⟩
  have hL : (genericInitialLiftU (ResidueField (Completion (Localization.AtPrime z))) D.e f).toRingHom =
      (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f)).toRingHom :=
    RingHom.ext fun g => genericPsi_liftU_eq_rename D.e f g
  rw [hψc, hL]
  rfl

end GenericData

end Descent

end LargeCharacteristic

end
