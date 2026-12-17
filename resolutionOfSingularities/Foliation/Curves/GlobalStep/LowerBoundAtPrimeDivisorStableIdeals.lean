import Foliation.Curves.GlobalStep.UpperBoundAtDivisorialCore

namespace Foliation.Curves.GlobalStep
universe u

section CoreR2
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem derivOrder_lower_bound_at_primeDivisor_of_stable_ideals [CharZero k] (hFG : (⊤ : IntermediateField k L).FG) (n : ℕ) (bb : Fin (n + 1) → L)
    (hbb : IsTranscendenceBasis k bb) (μ : AddValuation L (WithTop ℤ))
    (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0) (s : L) (hs : μ s = 1) (y : Fin n → L)
    (hy : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0)
    (δ : Derivation k L L) (A' : Subalgebra k L) (hμA : ∀ x ∈ A', 0 ≤ μ x) (hδA : ∀ x ∈ A', δ x ∈ A')
    (t u : L) (ht : t ∈ A') (hu : u ∈ A') (hδt : δ t = t * u) (T : ℤ) (hT : μ t = T)
    (fπ v : L) (hfπA : fπ ∈ A') (hfπ0 : fπ ≠ 0) (hv : v ∈ A') (hδfπ : δ fπ = fπ * v) (hfπpos : 0 < μ fπ)
    (I1 I2 : Set L) (hI1 : ∀ x ∈ I1, t * δ x ∈ I1) (hI2 : ∀ x ∈ I2, t * δ x ∈ I2)
    (e e' : L) (he : e ∈ I1) (he' : e' ∈ I2) (he0 : e ≠ 0) (he0' : e' ≠ 0)
    (hemin : ∀ x ∈ I1, μ e ≤ μ x) (hemin' : ∀ x ∈ I2, μ e' ≤ μ x)
    (Av Apv : ℤ) (hAv : μ e = Av) (hApv : μ e' = Apv) (N M : ℕ) (hN : 0 < N) (hHn : 0 ≤ Apv - M * Av)
    (hB1 : Apv - M * Av < N * T → ∀ x ∈ I1, μ e < μ (t * δ x))
    (hB2 : Apv - M * Av < N * T → ∀ x ∈ I2, μ e' < μ (t * δ x))
    (hBq : 0 ≤ μ (t ^ N * e ^ M / e') → RatioAlgebraHasCentre A' I1 I2 e e' (t ^ N * e ^ M / e') fπ μ)
    (hBqi : 0 ≤ μ ((t ^ N * e ^ M / e')⁻¹) → RatioAlgebraHasCentre A' I1 I2 e e' (t ^ N * e ^ M / e')⁻¹ fπ μ)
    (hV3 : Apv - M * Av < N * T → (∀ g : L, g ≠ 0 → μ g < μ (δ g) + T) →
      ∀ g : L, g ≠ 0 → N • μ g ≤ N • μ (δ g) + ((Apv - M * Av : ℤ) : WithTop ℤ)) :
    ∀ g : L, g ≠ 0 → N • μ g ≤ N • μ (δ g) + ((min (N * T) (Apv - M * Av) : ℤ) : WithTop ℤ) := by
  set Hn := Apv - M * Av with hHndef
  set θ : Derivation k L L := t • δ with hθdef
  have hθ : ∀ x, θ x = t * δ x := fun x => rfl
  have ht0 : t ≠ 0 := by intro h; rw [h, AddValuation.map_zero] at hT; exact WithTop.top_ne_coe hT
  set r := t ^ N * e ^ M / e' with hrdef
  have hr0 : r ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ he0)) he0'
  have hθA : ∀ x ∈ A', θ x ∈ A' := fun x hx => by rw [hθ]; exact Subalgebra.mul_mem _ ht (hδA x hx)
  have hθ1 : ∀ x ∈ I1, θ x ∈ I1 := fun x hx => by rw [hθ]; exact hI1 x hx
  have hθ2 : ∀ x ∈ I2, θ x ∈ I2 := fun x hx => by rw [hθ]; exact hI2 x hx
  set q := (N : L) * (θ t / t) + (M : L) * (θ e / e) - θ e' / e' with hqdef
  have hθr : θ r = r * q := logDeriv_pow_mul_pow_div θ ht0 he0 he0' N M
  have hθri : θ r⁻¹ = r⁻¹ * (-q) := by rw [derivation_inv_eq_mul_neg_logDeriv θ hr0, hθr]; field_simp
  have htt : θ t / t = t * u := by rw [hθ, hδt]; field_simp
  have hq_mem : ∀ ρ : L, q ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ) := by
    intro ρ
    have mA : ∀ x ∈ A', x ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ) :=
      fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hx)))
    have m1 : θ e / e ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ) :=
      Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨θ e, hθ1 e he, rfl⟩)))
    have m2 : θ e' / e' ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ) :=
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨θ e', hθ2 e' he', rfl⟩))
    rw [hqdef, htt]
    refine Subalgebra.sub_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N)
      (mA _ (Subalgebra.mul_mem _ ht hu))) (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ M) m1)) m2
  have lem3 : ∀ ρ : L, ρ ≠ 0 → θ ρ = ρ * (θ ρ / ρ) → θ ρ / ρ ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ) →
      RatioAlgebraHasCentre A' I1 I2 e e' ρ fπ μ → ∀ g : L, g ≠ 0 → μ g ≤ μ (θ g) := by
    intro ρ hρ0 hρ hρq hgood g hg
    obtain ⟨hfg, hfrac, A'', P, hA'', hP, hPh, hfP, hnorm⟩ := hgood
    have hder := derivation_preserves_ratioAlgebra θ (A' : Set L) I1 I2 he0 he0' he he' hθA hθ1 hθ2 hρ hρq
    have hfB : fπ ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ) :=
      Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hfπA)))
    have htv : t * v ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ) :=
      Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Subalgebra.mul_mem _ ht hv))))
    exact derivationOrderNonnegAtHeightOnePrimes k L _ hfg hfrac fπ hfB hfπ0 θ hder ⟨t * v, htv, by rw [hθ, hδfπ]; ring⟩ A'' hA'' P hP hPh
      hfP μ hnorm g hg
  have step4 : ∀ g : L, g ≠ 0 → μ g ≤ μ (θ g) := by
    by_cases hr : 0 ≤ μ r
    · exact lem3 r hr0 (by field_simp) (by rw [hθr]; field_simp; exact hq_mem r) (hBq hr)
    · have hri : 0 ≤ μ r⁻¹ := by
        rw [AddValuation.map_inv]; push Not at hr
        obtain ⟨c, hc⟩ := exists_int_valuation_eq' μ hr0; rw [hc] at hr ⊢
        have : c < 0 := WithTop.coe_lt_coe.1 hr
        rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]; exact WithTop.coe_le_coe.2 (by omega)
      refine lem3 r⁻¹ (inv_ne_zero hr0) (by field_simp) ?_ (hBqi hri)
      rw [hθri, mul_div_cancel_left₀ _ (inv_ne_zero hr0)]
      exact Subalgebra.neg_mem _ (hq_mem r⁻¹)
  have hθv : ∀ g, μ (θ g) = T + μ (δ g) := fun g => by rw [hθ, AddValuation.map_mul, hT]
  intro g hg
  by_cases hle : N * T ≤ Hn
  · rw [min_eq_left hle]
    have h4 := step4 g hg
    rw [hθv] at h4
    calc N • μ g ≤ N • ((T : WithTop ℤ) + μ (δ g)) := nsmul_le_nsmul_right h4 N
      _ = N • μ (δ g) + ((N * T : ℤ) : WithTop ℤ) := by rw [nsmul_add, withTopInt_nsmul_coe'', add_comm]
  · push Not at hle
    rw [min_eq_right hle.le]
    have hT0 : 0 < T := by
      by_contra h; push Not at h
      have : (N : ℤ) * T ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      omega
    have hstrict : ∀ g : L, g ≠ 0 → μ g < μ (δ g) + T := by
      by_contra hcon
      push Not at hcon
      obtain ⟨g0, hg0, hle0⟩ := hcon
      have heq : μ (θ g0) = μ g0 := by
        refine le_antisymm ?_ (step4 g0 hg0)
        rw [hθv, add_comm]; exact hle0
      have hμr : μ r = ((N * T + M * Av - Apv : ℤ) : WithTop ℤ) := by
        rw [hrdef, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow,
          AddValuation.map_pow, AddValuation.map_inv, hT, hAv, hApv, withTopInt_nsmul_coe'', withTopInt_nsmul_coe'',
          ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_add, sub_eq_add_neg]
      have hrpos : 0 < μ r := by rw [hμr]; exact WithTop.coe_lt_coe.2 (by omega)
      obtain ⟨hfg, hfrac, A'', P, hA'', hP, hPh, hfP, hnorm⟩ := hBq hrpos.le
      have hOμ := exists_integral_fraction_of_valuation_nonneg μ _ A'' hA'' P hP hnorm
      have hAm : ∀ x ∈ (A' : Set L), 0 ≤ μ x ∧ 0 < μ (θ x) := by
        intro x hx
        refine ⟨hμA x hx, ?_⟩
        rw [hθv]
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 hT0) (le_add_of_nonneg_right (hμA _ (hδA x hx)))
      have h1m : ∀ x ∈ I1, μ e ≤ μ x ∧ μ e < μ (θ x) := fun x hx => ⟨hemin x hx, by rw [hθ]; exact hB1 hle x hx⟩
      have h2m : ∀ x ∈ I2, μ e' ≤ μ x ∧ μ e' < μ (θ x) := fun x hx => ⟨hemin' x hx, by rw [hθ]; exact hB2 hle x hx⟩
      have hqv : 0 ≤ μ q := by
        rw [hqdef, htt]
        have hte : 0 ≤ μ (θ e / e) := valuation_div_nonneg_of_le μ he0 (h1m e he).2.le
        have hte' : 0 ≤ μ (θ e' / e') := valuation_div_nonneg_of_le μ he0' (h2m e' he').2.le
        refine le_trans (le_min (le_trans (le_min ?_ ?_) (AddValuation.map_add μ _ _)) ?_) (AddValuation.map_sub μ _ _)
        · rw [AddValuation.map_mul]
          exact add_nonneg (valuation_natCast_nonneg μ hk N) (hμA _ (Subalgebra.mul_mem _ ht hu))
        · rw [AddValuation.map_mul]; exact add_nonneg (valuation_natCast_nonneg μ hk M) hte
        · exact hte'
      have hB := derivation_ratioAlgebra_into_maxIdeal μ hk θ (A' : Set L) I1 I2 he0 he0' he he' hAm h1m h2m hrpos hθr hqv
      have hθfπ : 0 < μ (θ fπ / fπ) := by
        rw [hθ, hδfπ, show t * (fπ * v) / fπ = t * v by field_simp, AddValuation.map_mul, hT]
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 hT0) (le_add_of_nonneg_right (hμA v hv))
      exact not_exists_valuation_derivation_eq hFG n bb hbb μ hk s hs y hy θ _ step4 hOμ hB fπ hfπ0 hfπpos hθfπ ⟨g0, hg0, heq⟩
    exact hV3 hle hstrict g hg

end CoreR2

end Foliation.Curves.GlobalStep
