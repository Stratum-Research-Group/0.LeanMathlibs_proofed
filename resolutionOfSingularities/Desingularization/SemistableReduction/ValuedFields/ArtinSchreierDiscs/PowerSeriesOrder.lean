import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
open MvPowerSeries

section
variable {τ : Type*} {R : Type*} [CommRing R]

def order (d : ℕ) (f : MvPowerSeries τ R) : Prop := ∀ K : τ →₀ ℕ, K.degree < d → coeff K f = 0

lemma order.sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries τ R}
    (h : ∀ i ∈ s, order d (f i)) : order d (∑ i ∈ s, f i) := fun K hK => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi K hK

lemma order.mul {a b : ℕ} {f g : MvPowerSeries τ R} (hf : order a f) (hg : order b g) :
    order (a + b) (f * g) := fun K hK => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma order.mul_left {b : ℕ} (f : MvPowerSeries τ R) {g : MvPowerSeries τ R} (hg : order b g) :
    order b (f * g) := by
  simpa using (show order 0 f from fun K hK => absurd hK (Nat.not_lt_zero _)).mul hg

lemma order.pow {d : ℕ} {f : MvPowerSeries τ R} (hf : order d f) : ∀ k : ℕ, order (d * k) (f ^ k)
  | 0 => fun K hK => absurd hK (by simp)
  | k + 1 => by rw [pow_succ, mul_add, mul_one]; exact (hf.pow k).mul hf

lemma order_eq_one_iff {f : MvPowerSeries τ R} : order 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h K hK
    have : K = 0 := by
      have h0 : K.degree = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff K).1 h0
    subst this; rw [coeff_zero_eq_constantCoeff_apply, h]

lemma eq_zero_of_order {f : MvPowerSeries τ R} (h : ∀ K : τ →₀ ℕ, ∃ d, K.degree < d ∧ order d f) :
    f = 0 := by
  ext K; obtain ⟨d, hd, hf⟩ := h K; rw [hf K hd, map_zero]

lemma charP_powerSeries (p : ℕ) [CharP R p] : CharP (MvPowerSeries τ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R))
    (fun a b h => by simpa using congrArg constantCoeff h) p

theorem eq_of_pBasis {D : Type*} [CommRing D] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (u : ι → D)
    (hdec : ∀ x : D, ∃ a : (ι → Fin p) → D, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (F G : D →+* MvPowerSeries τ R) (hu : ∀ m, F (u m) = G (u m))
    (hc : ∀ x, constantCoeff (F x) = constantCoeff (G x)) : F = G := by
  have := charP_powerSeries (τ := τ) (R := R) p
  have key : ∀ N x, order (p ^ N) (F x - G x) := by
    intro N
    induction N with
    | zero => intro x; rw [pow_zero, order_eq_one_iff, map_sub, hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hdec x
      rw [ha]
      have : F (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - G (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) =
          ∑ I, (∏ m, F (u m) ^ (I m : ℕ)) * (F (a I) - G (a I)) ^ p := by
        simp only [map_sum, map_mul, map_prod, map_pow, hu]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [sub_pow_char, mul_sub]
      rw [this, pow_succ]
      exact order.sum _ fun I _ => order.mul_left _ ((ih (a I)).pow p)
  ext x K
  have h := eq_zero_of_order (f := F x - G x) fun K =>
    ⟨p ^ K.degree, Nat.lt_pow_self hp.out.one_lt, key _ x⟩
  rw [sub_eq_zero] at h; rw [h]

end

section
variable {σ τ : Type*} {R : Type*} [CommRing R]

noncomputable abbrev sumEquiv : (σ ⊕ τ →₀ ℕ) ≃ (σ →₀ ℕ) × (τ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

lemma sumEquiv_add (U V : σ ⊕ τ →₀ ℕ) : sumEquiv (U + V) = sumEquiv U + sumEquiv V := by
  ext x <;> simp

lemma sumEquiv_symm_add (a b : (σ →₀ ℕ) × (τ →₀ ℕ)) :
    (sumEquiv (σ := σ) (τ := τ)).symm (a + b) = sumEquiv.symm a + sumEquiv.symm b := by
  apply (sumEquiv (σ := σ) (τ := τ)).injective; rw [sumEquiv_add]; simp only [Equiv.apply_symm_apply]

lemma exists_order_bound [DecidableEq σ] [DecidableEq τ] {F G : MvPowerSeries (σ ⊕ τ) R} (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (sumEquiv.symm (J, I)), coeff x.1 F * coeff x.2 G =
      ∑ y ∈ Finset.HasAntidiagonal.antidiagonal I, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal J,
        coeff (sumEquiv.symm (z.1, y.1)) F * coeff (sumEquiv.symm (z.2, y.2)) G := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun yz => (sumEquiv.symm (yz.2.1, yz.1.1), sumEquiv.symm (yz.2.2, yz.1.2)))
    (fun x => (((sumEquiv x.1).2, (sumEquiv x.2).2), ((sumEquiv x.1).1, (sumEquiv x.2).1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_product, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← sumEquiv_symm_add, Prod.mk_add_mk, h.1, h.2]
  · rintro ⟨x1, x2⟩ h
    simp only [Finset.mem_product, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    have h' := congrArg sumEquiv h
    rw [sumEquiv_add, Equiv.apply_symm_apply] at h'
    exact ⟨by simpa using congrArg Prod.snd h', by simpa using congrArg Prod.fst h'⟩
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ _; simp
  · rintro ⟨x1, x2⟩ _; simp
  · rintro ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩ _; rfl

noncomputable def curryEquiv : MvPowerSeries (σ ⊕ τ) R ≃+* MvPowerSeries τ (MvPowerSeries σ R) where
  toFun F := fun I J => coeff (sumEquiv.symm (J, I)) F
  invFun G := fun U => coeff (sumEquiv U).1 (coeff (sumEquiv U).2 G)
  left_inv F := by
    ext U
    show coeff (sumEquiv.symm ((sumEquiv U).1, (sumEquiv U).2)) F = coeff U F
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv G := by
    ext I J
    show coeff (sumEquiv (sumEquiv.symm (J, I))).1 (coeff (sumEquiv (sumEquiv.symm (J, I))).2 G) = coeff J (coeff I G)
    rw [Equiv.apply_symm_apply]
  map_add' F G := by
    ext I J
    show coeff (sumEquiv.symm (J, I)) (F + G) = coeff (sumEquiv.symm (J, I)) F + coeff (sumEquiv.symm (J, I)) G
    rw [map_add]
  map_mul' F G := by
    classical
    ext I J
    have key : ∀ A B : MvPowerSeries τ (MvPowerSeries σ R),
        (∀ I J, coeff J (coeff I A) = coeff (sumEquiv.symm (J, I)) F) →
        (∀ I J, coeff J (coeff I B) = coeff (sumEquiv.symm (J, I)) G) →
        coeff (sumEquiv.symm (J, I)) (F * G) = coeff J (coeff I (A * B)) := by
      intro A B hA hB
      rw [coeff_mul, coeff_mul, map_sum]
      simp_rw [coeff_mul, hA, hB]
      exact exists_order_bound I J
    exact key _ _ (fun _ _ => rfl) (fun _ _ => rfl)

lemma coeff_curryEquiv (F : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    coeff J (coeff I (curryEquiv F)) = coeff (sumEquiv.symm (J, I)) F := rfl

lemma coeff_curryEquiv_symm (G : MvPowerSeries τ (MvPowerSeries σ R)) (I : τ →₀ ℕ) (J : σ →₀ ℕ) :
    coeff (sumEquiv.symm (J, I)) (curryEquiv.symm G) = coeff J (coeff I G) := by
  rw [← coeff_curryEquiv, RingEquiv.apply_symm_apply]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
