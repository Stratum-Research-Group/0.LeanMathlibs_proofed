import Foliation.Curves.GlobalStep.ValuationRingResidueAndDerivations
import Foliation.Curves.GlobalStep.RatioAlgebraAndDerivation
import Foliation.Curves.GlobalStep.PhiNonnegOnNormalisation

namespace Foliation.Curves.GlobalStep
universe u

section Core
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem tDerivation_pow_mul (δ : Derivation k L L) {t u : L} (hδt : δ t = t * u) (j : ℕ) (w : L) :
    t * δ (t ^ j * w) = ((j : L) * u * t) * (t ^ j * w) + t ^ (j + 1) * δ w := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rcases j with _ | j
  · simp
  · rw [Derivation.leibniz_pow, hδt]; simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring

def tauBracketGenerators (δ : Derivation k L L) (t : L) {r : ℕ} (f : Fin r → L) : Set L :=
  {x | ∃ (j : ℕ) (i : Fin r), x = t ^ j * (⇑δ)^[j] (f i)}

theorem mem_tauBracketGenerators (δ : Derivation k L L) (t : L) {r : ℕ} (f : Fin r → L) (j : ℕ) (i : Fin r) :
    t ^ j * (⇑δ)^[j] (f i) ∈ tauBracketGenerators δ t f := by
  unfold tauBracketGenerators; exact ⟨j, i, rfl⟩

theorem tauBracketGenerators_subset (δ : Derivation k L L) (A' : Subalgebra k L) (hδA : ∀ x ∈ A', δ x ∈ A') {t : L} (ht : t ∈ A')
    {r : ℕ} (f : Fin r → L) (hf : ∀ i, f i ∈ A') : tauBracketGenerators δ t f ⊆ A' := by
  intro x hx
  unfold tauBracketGenerators at hx
  obtain ⟨j, i, rfl⟩ := hx
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht j) ?_
  induction j with
  | zero => exact hf i
  | succ j ih => rw [Function.iterate_succ_apply']; exact hδA _ ih

theorem span_tauBracketGenerators_tDerivation_stable (δ : Derivation k L L) (A' : Subalgebra k L) (hδA : ∀ x ∈ A', δ x ∈ A') {t u : L} (ht : t ∈ A')
    (hu : u ∈ A') (hδt : δ t = t * u) {r : ℕ} (f : Fin r → L) :
    ∀ x ∈ Submodule.span A' (tauBracketGenerators δ t f), t * δ x ∈ Submodule.span A' (tauBracketGenerators δ t f) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem g hg =>
    unfold tauBracketGenerators at hg
    obtain ⟨j, i, rfl⟩ := hg
    rw [tDerivation_pow_mul δ hδt j]
    have hm := mem_tauBracketGenerators δ t f (j + 1) i
    rw [Function.iterate_succ_apply'] at hm
    refine Submodule.add_mem _ ?_ (Submodule.subset_span hm)
    have hc : ((j : L) * u * t) ∈ A' :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ j) hu) ht
    exact Submodule.smul_mem _ (⟨_, hc⟩ : A') (Submodule.subset_span (mem_tauBracketGenerators δ t f j i))
  | zero => rw [map_zero, mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [δ.map_add, mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x hxm hx =>
    have hsm : (a • x : L) = (a : L) * x := rfl
    rw [hsm, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [show t * ((a : L) * δ x) = (a : L) * (t * δ x) by ring]
      exact Submodule.smul_mem _ a hx
    · rw [show t * (x * δ (a : L)) = (t * δ (a : L)) * x by ring]
      exact Submodule.smul_mem _ (⟨_, Subalgebra.mul_mem _ ht (hδA _ a.2)⟩ : A') hxm

def RatioAlgebraHasCentre (A' : Subalgebra k L) (I1 I2 : Set L) (e e' r fπ : L) (μ : AddValuation L (WithTop ℤ)) : Prop :=
  (Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' r)).FG ∧
  (∀ x : L, ∃ a ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' r),
    ∃ b ∈ Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' r), b ≠ 0 ∧ x = a / b) ∧
  ∃ (A'' : Subalgebra k L) (P : Ideal A''),
    (A'' : Set L) = {x | IsIntegral (Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' r)) x} ∧
    P.IsPrime ∧ P.height = 1 ∧ (∀ a : A'', (a : L) = fπ → a ∈ P) ∧
    Statement.ProjectiveCoordinates.IsNormalizedValuationOf μ (Statement.ProjectiveCoordinates.localizationSet k A'' P)

end Core

section CoreR
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem valuation_natCast_nonneg (μ : AddValuation L (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0) [CharZero k]
    (n : ℕ) : 0 ≤ μ (n : L) := by
  have : (n : L) = algebraMap k L (n : k) := by simp
  rw [this]
  by_cases h : (n : k) = 0
  · rw [h, map_zero, AddValuation.map_zero]; exact le_top
  · rw [hk _ h]

theorem exists_integral_fraction_of_valuation_nonneg (μ : AddValuation L (WithTop ℤ)) (B A'' : Subalgebra k L)
    (hA'' : (A'' : Set L) = {x | IsIntegral B x}) (P : Ideal A'') (hP : P.IsPrime)
    (hn : Statement.ProjectiveCoordinates.IsNormalizedValuationOf μ (Statement.ProjectiveCoordinates.localizationSet k A'' P)) :
    ∀ x : L, 0 ≤ μ x → ∃ a b : L, IsIntegral B a ∧ IsIntegral B b ∧ 0 ≤ μ a ∧ μ b = 0 ∧ x = a / b := by
  have hloc : ∀ z, z ∈ Statement.ProjectiveCoordinates.localizationSet k A'' P ↔ 0 ≤ μ z := fun z => by rw [← hn.1]; rfl
  have hint : ∀ a : A'', IsIntegral B (a : L) := fun a => by
    have := a.2; rw [← SetLike.mem_coe, hA''] at this; exact this
  intro x hx
  obtain ⟨a, b, hbP, rfl⟩ := (hloc x).2 hx
  have hb0 : (b : L) ≠ 0 := by
    intro h; apply hbP; have : b = 0 := Subtype.ext h; rw [this]; exact P.zero_mem
  have h1P : (1 : A'') ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
  have hbv : 0 ≤ μ (b : L) := (hloc _).1 ⟨b, 1, h1P, by simp⟩
  have hbi : 0 ≤ μ ((b : L)⁻¹) := (hloc _).1 ⟨1, b, hbP, by simp⟩
  have hav : 0 ≤ μ (a : L) := (hloc _).1 ⟨a, 1, h1P, by simp⟩
  refine ⟨a, b, hint a, hint b, hav, ?_, rfl⟩
  obtain ⟨c, hc⟩ := exists_int_valuation_eq' μ hb0
  rw [AddValuation.map_inv, hc] at hbi; rw [hc] at hbv ⊢
  have h1 : (0 : ℤ) ≤ c := WithTop.coe_le_coe.1 hbv
  have h2 : (0 : ℤ) ≤ -c := by
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at hbi; exact WithTop.coe_le_coe.1 hbi
  have : c = 0 := by omega
  rw [this]; rfl

theorem withTopInt_nsmul_coe'' (N : ℕ) (a : ℤ) : N • (a : WithTop ℤ) = ((N * a : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_nsmul, nsmul_eq_mul]

theorem derivOrder_lower_bound_at_primeDivisor [CharZero k] (hFG : (⊤ : IntermediateField k L).FG) (n : ℕ) (bb : Fin (n + 1) → L)
    (hbb : IsTranscendenceBasis k bb) (μ : AddValuation L (WithTop ℤ))
    (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0) (s : L) (hs : μ s = 1) (y : Fin n → L)
    (hy : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0)
    (δ : Derivation k L L) (A' : Subalgebra k L) (hμA : ∀ x ∈ A', 0 ≤ μ x) (hδA : ∀ x ∈ A', δ x ∈ A')
    (t u : L) (ht : t ∈ A') (hu : u ∈ A') (hδt : δ t = t * u) (T : ℤ) (hT : μ t = T)
    (fπ v : L) (hfπA : fπ ∈ A') (hfπ0 : fπ ≠ 0) (hv : v ∈ A') (hδfπ : δ fπ = fπ * v) (hfπpos : 0 < μ fπ)
    {r₁ r₂ : ℕ} (f : Fin r₁ → L) (f' : Fin r₂ → L) (hf : ∀ i, f i ∈ A') (hf' : ∀ i, f' i ∈ A')
    (e e' : L) (he : e ∈ Submodule.span A' (tauBracketGenerators δ t f)) (he' : e' ∈ Submodule.span A' (tauBracketGenerators δ t f'))
    (he0 : e ≠ 0) (he0' : e' ≠ 0)
    (hemin : ∀ x ∈ Submodule.span A' (tauBracketGenerators δ t f), μ e ≤ μ x)
    (hemin' : ∀ x ∈ Submodule.span A' (tauBracketGenerators δ t f'), μ e' ≤ μ x)
    (Av Apv : ℤ) (hAv : μ e = Av) (hApv : μ e' = Apv) (N M : ℕ) (hN : 0 < N) (hHn : 0 ≤ Apv - M * Av)
    (h610 : ∀ (i : Fin r₁) (j : ℕ),
      ((N * Av - (Apv - M * Av) : ℤ) : WithTop ℤ) ≤ N • μ (t ^ j * (⇑δ)^[j + 1] (f i)))
    (h610' : ∀ (i : Fin r₂) (j : ℕ),
      ((N * Apv - (Apv - M * Av) : ℤ) : WithTop ℤ) ≤ N • μ (t ^ j * (⇑δ)^[j + 1] (f' i)))
    (hBq : 0 ≤ μ (t ^ N * e ^ M / e') →
      RatioAlgebraHasCentre A' (Submodule.span A' (tauBracketGenerators δ t f)) (Submodule.span A' (tauBracketGenerators δ t f')) e e' (t ^ N * e ^ M / e') fπ μ)
    (hBqi : 0 ≤ μ ((t ^ N * e ^ M / e')⁻¹) →
      RatioAlgebraHasCentre A' (Submodule.span A' (tauBracketGenerators δ t f)) (Submodule.span A' (tauBracketGenerators δ t f')) e e' (t ^ N * e ^ M / e')⁻¹ fπ μ)
    (hV3 : Apv - M * Av < N * T → (∀ g : L, g ≠ 0 → μ g < μ (δ g) + T) →
      ∀ g : L, g ≠ 0 → N • μ g ≤ N • μ (δ g) + ((Apv - M * Av : ℤ) : WithTop ℤ)) :
    ∀ g : L, g ≠ 0 → N • μ g ≤ N • μ (δ g) + ((min (N * T) (Apv - M * Av) : ℤ) : WithTop ℤ) := by
  set Hn := Apv - M * Av with hHndef
  set I1 : Set L := (Submodule.span A' (tauBracketGenerators δ t f) : Set L)
  set I2 : Set L := (Submodule.span A' (tauBracketGenerators δ t f') : Set L)
  set θ : Derivation k L L := t • δ with hθdef
  have hθ : ∀ x, θ x = t * δ x := fun x => rfl
  have ht0 : t ≠ 0 := by intro h; rw [h, AddValuation.map_zero] at hT; exact WithTop.top_ne_coe hT
  set r := t ^ N * e ^ M / e' with hrdef
  have hr0 : r ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ he0)) he0'

  have hθA : ∀ x ∈ A', θ x ∈ A' := fun x hx => by rw [hθ]; exact Subalgebra.mul_mem _ ht (hδA x hx)
  have hθ1 : ∀ x ∈ I1, θ x ∈ I1 := fun x hx => by rw [hθ]; exact span_tauBracketGenerators_tDerivation_stable δ A' hδA ht hu hδt f x hx
  have hθ2 : ∀ x ∈ I2, θ x ∈ I2 := fun x hx => by rw [hθ]; exact span_tauBracketGenerators_tDerivation_stable δ A' hδA ht hu hδt f' x hx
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
      have hb1 : ∀ (Bv : ℤ) {r' : ℕ} (f0 : Fin r' → L), (∀ i, f0 i ∈ A') →
          (∀ x ∈ Submodule.span A' (tauBracketGenerators δ t f0), (Bv : WithTop ℤ) ≤ μ x) →
          (∀ (i : Fin r') (j : ℕ), ((N * Bv - Hn : ℤ) : WithTop ℤ) ≤ N • μ (t ^ j * (⇑δ)^[j + 1] (f0 i))) →
          ∀ x ∈ Submodule.span A' (tauBracketGenerators δ t f0), (Bv : WithTop ℤ) < μ (θ x) := by
        intro Bv r' f0 hf0 hmin h6 x hx
        have hG : ∀ g ∈ tauBracketGenerators δ t f0, ∃ c ∈ A', ∃ w : L, t * δ g = c * t * g + t * w ∧
            ((N * Bv - Hn : ℤ) : WithTop ℤ) ≤ N • μ w := by
          intro g hg
          unfold tauBracketGenerators at hg
          obtain ⟨j, i, rfl⟩ := hg
          refine ⟨(j : L) * u, Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ j) hu,
            t ^ j * (⇑δ)^[j + 1] (f0 i), ?_, h6 i j⟩
          rw [tDerivation_pow_mul δ hδt j, Function.iterate_succ_apply']; ring
        have hb := tDerivation_bound_on_span_of_generators μ δ A' hμA hδA t T hT N hN Bv Hn hHn (tauBracketGenerators δ t f0) hG hmin x hx
        rw [hθ]
        by_contra hcon; push Not at hcon
        have h2 := le_trans hb (nsmul_le_nsmul_right hcon N)
        rw [withTopInt_nsmul_coe'', WithTop.coe_le_coe] at h2
        have : (N : ℤ) * T - Hn > 0 := by omega
        nlinarith
      have h1m : ∀ x ∈ I1, μ e ≤ μ x ∧ μ e < μ (θ x) := fun x hx =>
        ⟨hemin x hx, by rw [hAv]; exact hb1 Av f hf (fun x hx => hAv ▸ hemin x hx) h610 x hx⟩
      have h2m : ∀ x ∈ I2, μ e' ≤ μ x ∧ μ e' < μ (θ x) := fun x hx =>
        ⟨hemin' x hx, by rw [hApv]; exact hb1 Apv f' hf' (fun x hx => hApv ▸ hemin' x hx) h610' x hx⟩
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

end CoreR

end Foliation.Curves.GlobalStep
