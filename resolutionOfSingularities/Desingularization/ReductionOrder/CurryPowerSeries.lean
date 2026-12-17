import Mathlib

namespace Desingularization.NilpotentDerivations.TaylorFlow
open MvPowerSeries

section
variable {τ : Type*} {R : Type*} [CommRing R]

def HasOrderGE (d : ℕ) (f : MvPowerSeries τ R) : Prop := ∀ K : τ →₀ ℕ, K.degree < d → coeff K f = 0

lemma HasOrderGE.sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries τ R}
    (h : ∀ i ∈ s, HasOrderGE d (f i)) : HasOrderGE d (∑ i ∈ s, f i) := fun K hK => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi K hK

lemma HasOrderGE.mul {a b : ℕ} {f g : MvPowerSeries τ R} (hf : HasOrderGE a f) (hg : HasOrderGE b g) :
    HasOrderGE (a + b) (f * g) := fun K hK => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma HasOrderGE.mul_left {b : ℕ} (f : MvPowerSeries τ R) {g : MvPowerSeries τ R} (hg : HasOrderGE b g) :
    HasOrderGE b (f * g) := by
  simpa using (show HasOrderGE 0 f from fun K hK => absurd hK (Nat.not_lt_zero _)).mul hg

lemma HasOrderGE.pow {d : ℕ} {f : MvPowerSeries τ R} (hf : HasOrderGE d f) : ∀ k : ℕ, HasOrderGE (d * k) (f ^ k)
  | 0 => fun K hK => absurd hK (by simp)
  | k + 1 => by
    rw [pow_succ, mul_add, mul_one]
    exact (hf.pow k).mul hf

lemma hasOrderGE_one_iff {f : MvPowerSeries τ R} : HasOrderGE 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by simp)
  · intro h K hK
    have hK0 : K = 0 := by
      have h0 : K.degree = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff K).1 h0
    subst hK0
    rw [coeff_zero_eq_constantCoeff_apply, h]

lemma eq_zero_of_hasOrderGE {f : MvPowerSeries τ R} (h : ∀ K : τ →₀ ℕ, ∃ d, K.degree < d ∧ HasOrderGE d f) :
    f = 0 := by
  ext K
  obtain ⟨d, hd, hf⟩ := h K
  rw [hf K hd, map_zero]

lemma charP_mvPowerSeries (p : ℕ) [CharP R p] : CharP (MvPowerSeries τ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R))
    (fun a b h => by simpa using congrArg constantCoeff h) p

theorem ringHom_ext_of_pBasis {D : Type*} [CommRing D] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (u : ι → D)
    (hdec : ∀ x : D, ∃ a : (ι → Fin p) → D, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (F G : D →+* MvPowerSeries τ R) (hu : ∀ m, F (u m) = G (u m))
    (hc : ∀ x, constantCoeff (F x) = constantCoeff (G x)) : F = G := by
  have := charP_mvPowerSeries (τ := τ) (R := R) p
  have key : ∀ N x, HasOrderGE (p ^ N) (F x - G x) := by
    intro N
    induction N with
    | zero =>
      intro x
      rw [pow_zero, hasOrderGE_one_iff, map_sub, hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hdec x
      rw [ha]
      have hsum : F (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - G (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) =
          ∑ I, (∏ m, F (u m) ^ (I m : ℕ)) * (F (a I) - G (a I)) ^ p := by
        simp only [map_sum, map_mul, map_prod, map_pow, hu]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [sub_pow_char, mul_sub]
      rw [hsum, pow_succ]
      exact HasOrderGE.sum _ fun I _ => HasOrderGE.mul_left _ ((ih (a I)).pow p)
  ext x K
  have h := eq_zero_of_hasOrderGE (f := F x - G x) fun K =>
    ⟨p ^ K.degree, Nat.lt_pow_self hp.out.one_lt, key _ x⟩
  rw [sub_eq_zero] at h
  rw [h]

end

section
variable {σ τ : Type*} {R : Type*} [CommRing R]

noncomputable abbrev sumExponentEquiv : (σ ⊕ τ →₀ ℕ) ≃ (σ →₀ ℕ) × (τ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

lemma sumExponentEquiv_add (U V : σ ⊕ τ →₀ ℕ) : sumExponentEquiv (U + V) = sumExponentEquiv U + sumExponentEquiv V := by
  ext x <;> simp

lemma sumExponentEquiv_symm_add (a b : (σ →₀ ℕ) × (τ →₀ ℕ)) :
    (sumExponentEquiv (σ := σ) (τ := τ)).symm (a + b) = sumExponentEquiv.symm a + sumExponentEquiv.symm b := by
  apply (sumExponentEquiv (σ := σ) (τ := τ)).injective
  rw [sumExponentEquiv_add]
  simp only [Equiv.apply_symm_apply]

lemma sum_antidiagonal_sumExponentEquiv_symm [DecidableEq σ] [DecidableEq τ] {F G : MvPowerSeries (σ ⊕ τ) R} (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (sumExponentEquiv.symm (J, I)), coeff x.1 F * coeff x.2 G =
      ∑ y ∈ Finset.HasAntidiagonal.antidiagonal I, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal J,
        coeff (sumExponentEquiv.symm (z.1, y.1)) F * coeff (sumExponentEquiv.symm (z.2, y.2)) G := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun yz => (sumExponentEquiv.symm (yz.2.1, yz.1.1), sumExponentEquiv.symm (yz.2.2, yz.1.2)))
    (fun x => (((sumExponentEquiv x.1).2, (sumExponentEquiv x.2).2), ((sumExponentEquiv x.1).1, (sumExponentEquiv x.2).1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_product, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← sumExponentEquiv_symm_add, Prod.mk_add_mk, h.1, h.2]
  · rintro ⟨x1, x2⟩ h
    simp only [Finset.mem_product, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    have h' := congrArg sumExponentEquiv h
    rw [sumExponentEquiv_add, Equiv.apply_symm_apply] at h'
    exact ⟨by simpa using congrArg Prod.snd h', by simpa using congrArg Prod.fst h'⟩
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ _
    simp
  · rintro ⟨x1, x2⟩ _
    simp
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ _
    rfl

noncomputable def curryRingEquiv : MvPowerSeries (σ ⊕ τ) R ≃+* MvPowerSeries τ (MvPowerSeries σ R) where
  toFun F := fun I J => coeff (sumExponentEquiv.symm (J, I)) F
  invFun G := fun U => coeff (sumExponentEquiv U).1 (coeff (sumExponentEquiv U).2 G)
  left_inv F := by
    ext U
    show coeff (sumExponentEquiv.symm ((sumExponentEquiv U).1, (sumExponentEquiv U).2)) F = coeff U F
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv G := by
    ext I J
    show coeff (sumExponentEquiv (sumExponentEquiv.symm (J, I))).1 (coeff (sumExponentEquiv (sumExponentEquiv.symm (J, I))).2 G) = coeff J (coeff I G)
    rw [Equiv.apply_symm_apply]
  map_add' F G := by
    ext I J
    show coeff (sumExponentEquiv.symm (J, I)) (F + G) = coeff (sumExponentEquiv.symm (J, I)) F + coeff (sumExponentEquiv.symm (J, I)) G
    rw [map_add]
  map_mul' F G := by
    classical
    ext I J
    have key : ∀ A B : MvPowerSeries τ (MvPowerSeries σ R),
        (∀ I J, coeff J (coeff I A) = coeff (sumExponentEquiv.symm (J, I)) F) →
        (∀ I J, coeff J (coeff I B) = coeff (sumExponentEquiv.symm (J, I)) G) →
        coeff (sumExponentEquiv.symm (J, I)) (F * G) = coeff J (coeff I (A * B)) := by
      intro A B hA hB
      rw [coeff_mul, coeff_mul, map_sum]
      simp_rw [coeff_mul, hA, hB]
      exact sum_antidiagonal_sumExponentEquiv_symm I J
    exact key _ _ (fun _ _ => rfl) (fun _ _ => rfl)

lemma coeff_coeff_curryRingEquiv (F : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    coeff J (coeff I (curryRingEquiv F)) = coeff (sumExponentEquiv.symm (J, I)) F := rfl

lemma coeff_curryRingEquiv_symm (G : MvPowerSeries τ (MvPowerSeries σ R)) (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    coeff (sumExponentEquiv.symm (J, I)) (curryRingEquiv.symm G) = coeff J (coeff I G) := by
  rw [← coeff_coeff_curryRingEquiv, RingEquiv.apply_symm_apply]

end

end Desingularization.NilpotentDerivations.TaylorFlow
