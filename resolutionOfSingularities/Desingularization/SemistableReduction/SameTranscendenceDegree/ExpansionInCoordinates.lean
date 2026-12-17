import Desingularization.SemistableReduction.SameTranscendenceDegree.ValueOutsideGroupPrinciples
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.CoordinateExpansion
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem mvPolynomial_aeval_mem {ι : Type} {S : Subalgebra k Ω} {t : ι → Ω} (ht : ∀ i, t i ∈ S)
    (P : MvPolynomial ι k) : MvPolynomial.aeval t P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (ht i)

theorem memIdealSpan_aeval_sub {ι κ : Type} [Fintype κ] {R : Subalgebra k Ω} {z : κ → Ω} {t t' : ι → Ω}
    (ht : ∀ i, t i ∈ R) (ht' : ∀ i, t' i ∈ R) (h : ∀ i, MemIdealSpan R z (t i - t' i))
    (P : MvPolynomial ι k) :
    MemIdealSpan R z (MvPolynomial.aeval t P - MvPolynomial.aeval t' P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using MemIdealSpan.zero
  | add p q hp hq =>
    have := hp.add hq
    rwa [show MvPolynomial.aeval t p - MvPolynomial.aeval t' p +
      (MvPolynomial.aeval t q - MvPolynomial.aeval t' q) =
      MvPolynomial.aeval t (p + q) - MvPolynomial.aeval t' (p + q) by
        simp only [map_add]; ring] at this
  | mul_X p i hp =>
    have e : MvPolynomial.aeval t (p * MvPolynomial.X i) - MvPolynomial.aeval t' (p * MvPolynomial.X i) =
        t i * (MvPolynomial.aeval t p - MvPolynomial.aeval t' p) +
          MvPolynomial.aeval t' p * (t i - t' i) := by
      simp only [map_mul, MvPolynomial.aeval_X]; ring
    rw [e]
    exact (MemIdealSpan.mul_left (ht i) hp).add (MemIdealSpan.mul_left (mvPolynomial_aeval_mem ht' p) (h i))

theorem memIdealSpan_eval_specializeCoeffs_sub {ι κ : Type} [Fintype κ] {R : Subalgebra k Ω} {z : κ → Ω} {t t' : ι → Ω}
    (ht : ∀ i, t i ∈ R) (ht' : ∀ i, t' i ∈ R) (h : ∀ i, MemIdealSpan R z (t i - t' i))
    (Q : (MvPolynomial ι k)[X]) {b : Ω} (hb : b ∈ R) :
    MemIdealSpan R z ((specializeCoeffs Q t).eval b - (specializeCoeffs Q t').eval b) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have := hp.add hq
    rwa [show (specializeCoeffs p t).eval b - (specializeCoeffs p t').eval b + ((specializeCoeffs q t).eval b - (specializeCoeffs q t').eval b) =
      (specializeCoeffs (p + q) t).eval b - (specializeCoeffs (p + q) t').eval b by
        simp only [specializeCoeffs, Polynomial.map_add, eval_add]; ring] at this
  | monomial n a =>
    have e : (specializeCoeffs (monomial n a) t).eval b - (specializeCoeffs (monomial n a) t').eval b =
        b ^ n * (MvPolynomial.aeval t a - MvPolynomial.aeval t' a) := by
      simp only [specializeCoeffs, map_monomial, eval_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
    rw [e]
    exact MemIdealSpan.mul_left (pow_mem hb n) (memIdealSpan_aeval_sub ht ht' h a)

theorem eval_mem_of_coeff_mem {B : Subalgebra k Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ B) {x : Ω}
    (hx : x ∈ B) : P.eval x ∈ B := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem exists_eval_eq_add_mul_derivative {B : Subalgebra k Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ B) {a b : Ω}
    (ha : a ∈ B) (hb : b ∈ B) :
    ∃ H ∈ B, P.eval a = P.eval b + (a - b) * ((derivative P).eval b + (a - b) * H) := by
  have hc : ∀ n, (taylor b P).coeff n ∈ B := by
    intro n
    rw [taylor_coeff]
    refine eval_mem_of_coeff_mem (fun i => ?_) hb
    rw [hasseDeriv_coeff]
    exact mul_mem (_root_.natCast_mem _ _) (hP _)
  have hd : a - b ∈ B := sub_mem ha hb
  have h1 : ∀ Q : Polynomial Ω, Q.eval (a - b) = Q.divX.eval (a - b) * (a - b) + Q.coeff 0 := by
    intro Q
    conv_lhs => rw [← divX_mul_X_add Q]
    simp
  refine ⟨(taylor b P).divX.divX.eval (a - b), eval_mem_of_coeff_mem (fun i => ?_) hd, ?_⟩
  · rw [coeff_divX, coeff_divX]; exact hc _
  · have e0 : P.eval a = (taylor b P).eval (a - b) := by rw [taylor_eval, sub_add_cancel]
    rw [e0, h1, h1 (taylor b P).divX, coeff_divX, taylor_coeff_zero]
    simp only [zero_add, taylor_coeff_one]
    ring

variable {l : IntermediateField k Ω}

abbrev adjoinTwoRootsAndCoords (S : MonomialChart w l) (θ θ₁ : Ω) : Subalgebra k Ω :=
  Algebra.adjoin k (insert θ (insert θ₁ (Set.range S.coordinates)))

abbrev adjoinRootOfSpecialization (S : MonomialChart w l) (θ₁ : Ω) : Subalgebra k Ω :=
  Algebra.adjoin k (insert θ₁ (Set.range (coordsWithX S 0)))

theorem coordsWithX_mem_localRing (S : MonomialChart w l) (i : S.CoordinateIndex) : coordsWithX S 0 i ∈ S.R := by
  rcases i with i | i | i
  · exact zero_mem _
  · exact (S.y_mem i).1
  · exact S.W_mem i

theorem memIdealSpan_coordinates_sub_coordsWithX (S : MonomialChart w l) (i : S.CoordinateIndex) : MemIdealSpan S.R S.x (S.coordinates i - coordsWithX S 0 i) := by
  rcases i with i | i | i
  · show MemIdealSpan S.R S.x (S.x i - 0)
    rw [sub_zero]; exact MemIdealSpan.self i
  · show MemIdealSpan S.R S.x (S.y i - S.y i)
    rw [sub_self]; exact MemIdealSpan.zero
  · show MemIdealSpan S.R S.x (S.W i - S.W i)
    rw [sub_self]; exact MemIdealSpan.zero

theorem memIdealSpan_eval_specializeCoeffs_sub_coordsWithX (S : MonomialChart w l) (Q : (MvPolynomial S.CoordinateIndex k)[X]) {b : Ω} (hb : b ∈ S.R) :
    MemIdealSpan S.R S.x ((specializeCoeffs Q S.coordinates).eval b - (specializeCoeffs Q (coordsWithX S 0)).eval b) :=
  memIdealSpan_eval_specializeCoeffs_sub S.coordinates_mem (coordsWithX_mem_localRing S) (memIdealSpan_coordinates_sub_coordsWithX S) Q hb

theorem mem_localRing_of_isStandardEtale {S : MonomialChart w l} {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} (hS : S.IsStandardEtale θ G) :
    θ ∈ S.R := by
  rw [hS.2.2.2.2]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem valuation_coeff_specializeCoeffs_le_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {ι : Type} {t : ι → Ω} (ht : ∀ i, w (t i) ≤ 1)
    (Q : (MvPolynomial ι k)[X]) (i : ℕ) : w ((specializeCoeffs Q t).coeff i) ≤ 1 := by
  have := mvPolynomial_aeval_mem (S := IntegerSubalgebra.integerSubalgebra hw) (t := t) ht (Q.coeff i)
  rw [specializeCoeffs, coeff_map]; exact this

theorem valuation_eval_le_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {P : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1) {x : Ω}
    (hx : w x ≤ 1) : w (P.eval x) ≤ 1 :=
  eval_mem_of_coeff_mem (B := IntegerSubalgebra.integerSubalgebra hw) hP hx

theorem mem_henselization_top (a : Ω) : a ∈ Desingularization.henselization w (⊤ : IntermediateField k Ω) :=
  ⟨isSeparable_algebraMap (F := (⊤ : IntermediateField k Ω)) (K := Ω) ⟨a, trivial⟩,
    fun ε hε => ⟨a, trivial, by simpa using hε⟩⟩

theorem valuation_mul_lt_one {a b : Ω} (ha : w a < 1) (hb : w b ≤ 1) : w (a * b) < 1 := by
  rw [map_mul]
  calc w a * w b ≤ w a * 1 := mul_le_mul_right hb _
    _ < 1 := by rwa [mul_one]

theorem valuation_eq_one_of_valuation_sub_lt_one {a b : Ω} (ha : w a = 1) (h : w (a - b) < 1) : w b = 1 := by
  have e2 := Valuation.map_sub_eq_of_lt_left w (x := a) (y := a - b) (by rw [ha]; exact h)
  rwa [sub_sub_cancel, ha] at e2

theorem exists_simple_root_specializeCoeffs_near (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hH : ImmediateExtensions.NewtonHenselPolynomial k Ω w) {S : MonomialChart w l} {θ : Ω}
    {G : (MvPolynomial S.CoordinateIndex k)[X]} (hS : S.IsStandardEtale θ G) :
    ∃ θ₁ : Ω, (specializeCoeffs G (coordsWithX S 0)).eval θ₁ = 0 ∧ w (θ - θ₁) < 1 ∧
      w ((derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁) = 1 := by
  have hθ := mem_localRing_of_isStandardEtale hS
  have hθ1 : w θ ≤ 1 := S.valuation_le_one hθ
  have ht0 : ∀ i, w (coordsWithX S 0 i) ≤ 1 := fun i => S.valuation_le_one (coordsWithX_mem_localRing S i)
  have hSle : ∀ f ∈ S.R, w f ≤ 1 := fun f hf => S.valuation_le_one hf
  have hx : ∀ i, w (S.x i) < 1 := fun i => (S.x_mem i).2
  have h1 : w ((specializeCoeffs G (coordsWithX S 0)).eval θ) < 1 := by
    have := (memIdealSpan_eval_specializeCoeffs_sub_coordsWithX S G hθ).valuation_lt_one hSle hx
    have e : (specializeCoeffs G S.coordinates).eval θ = 0 := hS.2.2.1
    rwa [e, zero_sub, Valuation.map_neg] at this
  have hdd : ∀ (Q : (MvPolynomial S.CoordinateIndex k)[X]) (t : S.CoordinateIndex → Ω),
      derivative (specializeCoeffs Q t) = specializeCoeffs (derivative Q) t := fun _ _ => derivative_map _ _
  have h2 : w ((derivative (specializeCoeffs G (coordsWithX S 0))).eval θ) = 1 := by
    have h := (memIdealSpan_eval_specializeCoeffs_sub_coordsWithX S (derivative G) hθ).valuation_lt_one hSle hx
    have e : w ((specializeCoeffs (derivative G) S.coordinates).eval θ) = 1 := by
      rw [← hdd]; exact hS.2.2.2.1
    rw [hdd]; exact valuation_eq_one_of_valuation_sub_lt_one e h
  obtain ⟨θ₁, -, hr, hd, -⟩ := hH.1 ⊤ (specializeCoeffs G (coordsWithX S 0)) θ
    (fun i => ⟨mem_henselization_top _, valuation_coeff_specializeCoeffs_le_one hw ht0 G i⟩) (mem_henselization_top θ) hθ1
    (by rw [h2, one_pow]; exact h1)
  rw [h2] at hd
  have hθ₁ : w θ₁ ≤ 1 := by
    have : θ₁ = (θ₁ - θ) + θ := by ring
    rw [this]; exact (w.map_add _ _).trans (max_le hd.le hθ1)
  refine ⟨θ₁, hr, by rwa [Valuation.map_sub_swap], ?_⟩
  have hc : ∀ i, (derivative (specializeCoeffs G (coordsWithX S 0))).coeff i ∈ IntegerSubalgebra.integerSubalgebra (w := w) hw := by
    intro i; rw [hdd]; exact valuation_coeff_specializeCoeffs_le_one hw ht0 _ i
  obtain ⟨H, hH1, e⟩ := exists_eval_eq_add_mul_derivative (B := IntegerSubalgebra.integerSubalgebra (w := w) hw) hc
    (a := θ₁) (b := θ) hθ₁ hθ1
  have hc2 : ∀ i, w ((derivative (derivative (specializeCoeffs G (coordsWithX S 0)))).coeff i) ≤ 1 := by
    intro i; rw [hdd, hdd]; exact valuation_coeff_specializeCoeffs_le_one hw ht0 _ i
  have hin : w ((derivative (derivative (specializeCoeffs G (coordsWithX S 0)))).eval θ + (θ₁ - θ) * H) ≤ 1 :=
    (w.map_add _ _).trans (max_le (valuation_eval_le_one hw hc2 hθ1) (valuation_mul_lt_one hd hH1).le)
  rw [e, Valuation.map_add_eq_of_lt_left w (by rw [h2]; exact valuation_mul_lt_one hd hin), h2]

theorem localRing_le_centerSubalgebra {S : MonomialChart w l} {θ θ₁ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} (hS : S.IsStandardEtale θ G) :
    S.R ≤ localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁) := by
  rw [hS.2.2.2.2]
  exact localizationAtCenterSubalgebra_mono (Algebra.adjoin_mono (Set.insert_subset_insert (Set.subset_insert _ _)))

theorem valuation_le_one_of_mem_adjoinTwoRootsAndCoords (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {S : MonomialChart w l} {θ θ₁ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]}
    (hS : S.IsStandardEtale θ G) (h1 : w (θ - θ₁) < 1) : ∀ f ∈ adjoinTwoRootsAndCoords S θ θ₁, w f ≤ 1 := by
  have hθ1 : w θ ≤ 1 := S.valuation_le_one (mem_localRing_of_isStandardEtale hS)
  have hθ₁1 : w θ₁ ≤ 1 := by
    have : θ₁ = θ - (θ - θ₁) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le hθ1 h1.le)
  refine IntegerSubalgebra.valuation_le_one_of_mem_adjoin hw ?_
  rintro z (rfl | rfl | ⟨i, rfl⟩)
  · exact hθ1
  · exact hθ₁1
  · exact S.valuation_le_one (S.coordinates_mem i)

theorem memIdealSpan_sub_of_root_specializeCoeffs (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {S : MonomialChart w l} {θ θ₁ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]}
    (hS : S.IsStandardEtale θ G) (h0 : (specializeCoeffs G (coordsWithX S 0)).eval θ₁ = 0) (h1 : w (θ - θ₁) < 1)
    (h2 : w ((derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁) = 1) :
    MemIdealSpan (localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) S.x (θ - θ₁) := by
  have hθR := mem_localRing_of_isStandardEtale hS
  have hθB : θ ∈ adjoinTwoRootsAndCoords S θ θ₁ := Algebra.subset_adjoin (Or.inl rfl)
  have hθ₁B : θ₁ ∈ adjoinTwoRootsAndCoords S θ θ₁ := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have htB : ∀ i, S.coordinates i ∈ adjoinTwoRootsAndCoords S θ θ₁ := fun i => Algebra.subset_adjoin (Or.inr (Or.inr ⟨i, rfl⟩))
  have hBle := valuation_le_one_of_mem_adjoinTwoRootsAndCoords hw hS h1
  have ht0 : ∀ i, coordsWithX S 0 i ∈ adjoinTwoRootsAndCoords S θ θ₁ := by
    rintro (i | i | i)
    · exact zero_mem _
    · exact htB (Sum.inr (Sum.inl i))
    · exact htB (Sum.inr (Sum.inr i))
  have hc : ∀ i, (specializeCoeffs G (coordsWithX S 0)).coeff i ∈ adjoinTwoRootsAndCoords S θ θ₁ := by
    intro i; rw [specializeCoeffs, coeff_map]; exact mvPolynomial_aeval_mem ht0 _
  obtain ⟨H, hH, e⟩ := exists_eval_eq_add_mul_derivative hc hθB hθ₁B
  rw [h0, zero_add] at e
  have hdc : ∀ i, (derivative (specializeCoeffs G (coordsWithX S 0))).coeff i ∈ adjoinTwoRootsAndCoords S θ θ₁ := by
    intro i; rw [coeff_derivative]
    exact mul_mem (hc _) (add_mem (_root_.natCast_mem _ _) (one_mem _))
  have hE : (derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁ + (θ - θ₁) * H ∈ adjoinTwoRootsAndCoords S θ θ₁ :=
    add_mem (eval_mem_of_coeff_mem hdc hθ₁B) (mul_mem (sub_mem hθB hθ₁B) hH)
  have hE1 : w ((derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁ + (θ - θ₁) * H) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [h2]; exact valuation_mul_lt_one h1 (hBle H hH)), h2]
  have hE0 : (derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁ + (θ - θ₁) * H ≠ 0 := by
    intro h; rw [h] at hE1; simp at hE1
  have hSR := localRing_le_centerSubalgebra (θ₁ := θ₁) hS
  have hd := MemIdealSpan.mono hSR (memIdealSpan_eval_specializeCoeffs_sub_coordsWithX S G hθR)
  have e0 : (specializeCoeffs G S.coordinates).eval θ = 0 := hS.2.2.1
  rw [e0] at hd
  have hd' := (MemIdealSpan.zero (R := localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) (z := S.x)).sub hd
  rw [show (0 : Ω) - (0 - (specializeCoeffs G (coordsWithX S 0)).eval θ) = (specializeCoeffs G (coordsWithX S 0)).eval θ by ring, e] at hd'
  have := MemIdealSpan.mul_left (inv_mem_localizationAtCenterSubalgebra (le_localizationAtCenterSubalgebra _ hE) hE1) hd'
  have e3 : ∀ a b : Ω, b ≠ 0 → b⁻¹ * (a * b) = a := fun a b hb => by field_simp
  rwa [e3 _ _ hE0] at this

theorem adjoinRootOfSpecialization_le_adjoinTwoRootsAndCoords (S : MonomialChart w l) (θ θ₁ : Ω) : adjoinRootOfSpecialization S θ₁ ≤ adjoinTwoRootsAndCoords S θ θ₁ := by
  refine Algebra.adjoin_le ?_
  rintro z (rfl | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  · rcases i with i | i | i
    · exact zero_mem _
    · exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨Sum.inr (Sum.inl i), rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨Sum.inr (Sum.inr i), rfl⟩))

theorem exists_sub_memIdealSpan_of_mem_adjoinTwoRootsAndCoords {S : MonomialChart w l} {θ θ₁ : Ω} (hSR : S.R ≤ localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁))
    (hk : MemIdealSpan (localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) S.x (θ - θ₁)) {f : Ω}
    (hf : f ∈ adjoinTwoRootsAndCoords S θ θ₁) : ∃ f₀ ∈ adjoinRootOfSpecialization S θ₁, MemIdealSpan (localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) S.x (f - f₀) := by
  have hle : adjoinTwoRootsAndCoords S θ θ₁ ≤ localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁) := le_localizationAtCenterSubalgebra _
  have hθ₁ : θ₁ ∈ adjoinRootOfSpecialization S θ₁ := Algebra.subset_adjoin (Or.inl rfl)
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨θ₁, hθ₁, hk⟩
    · exact ⟨z, hθ₁, by rw [sub_self]; exact MemIdealSpan.zero⟩
    · exact ⟨coordsWithX S 0 i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), MemIdealSpan.mono hSR (memIdealSpan_coordinates_sub_coordsWithX S i)⟩
  | algebraMap c => exact ⟨_, (adjoinRootOfSpecialization S θ₁).algebraMap_mem c, by rw [sub_self]; exact MemIdealSpan.zero⟩
  | add f g _ _ hf hg =>
    obtain ⟨f₀, hf₀, hf⟩ := hf
    obtain ⟨g₀, hg₀, hg⟩ := hg
    refine ⟨f₀ + g₀, add_mem hf₀ hg₀, ?_⟩
    have := hf.add hg
    rwa [show f - f₀ + (g - g₀) = f + g - (f₀ + g₀) by ring] at this
  | mul f g hfm _ hf hg =>
    obtain ⟨f₀, hf₀, hf⟩ := hf
    obtain ⟨g₀, hg₀, hg⟩ := hg
    refine ⟨f₀ * g₀, mul_mem hf₀ hg₀, ?_⟩
    have := (MemIdealSpan.mul_left (hle hfm) hg).add (MemIdealSpan.mul_left (hle (adjoinRootOfSpecialization_le_adjoinTwoRootsAndCoords S θ θ₁ hg₀)) hf)
    rwa [show f * (g - g₀) + g₀ * (f - f₀) = f * g - f₀ * g₀ by ring] at this

theorem exists_sub_memIdealSpan_of_mem_centerSubalgebra {S : MonomialChart w l} {θ θ₁ : Ω} (hB : ∀ f ∈ adjoinTwoRootsAndCoords S θ θ₁, w f ≤ 1)
    (hSR : S.R ≤ localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) (hk : MemIdealSpan (localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) S.x (θ - θ₁)) {f : Ω}
    (hf : f ∈ localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) :
    ∃ f₀ ∈ localizationAtCenterSubalgebra w (adjoinRootOfSpecialization S θ₁), MemIdealSpan (localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) S.x (f - f₀) := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨g₀, hg₀, hgm⟩ := exists_sub_memIdealSpan_of_mem_adjoinTwoRootsAndCoords hSR hk hg
  obtain ⟨h₀, hh₀, hhm⟩ := exists_sub_memIdealSpan_of_mem_adjoinTwoRootsAndCoords hSR hk hh
  have hlt : w (h - h₀) < 1 := hhm.valuation_lt_one (valuation_le_one_of_mem_localizationAtCenterSubalgebra hB) fun i => (S.x_mem i).2
  have hh₀1 : w h₀ = 1 := valuation_eq_one_of_valuation_sub_lt_one hh1 hlt
  have h0 : h ≠ 0 := by rintro rfl; simp at hh1
  have h₀0 : h₀ ≠ 0 := by rintro rfl; simp at hh₀1
  have hle := le_localizationAtCenterSubalgebra (w := w) (adjoinTwoRootsAndCoords S θ θ₁)
  have hle0 := adjoinRootOfSpecialization_le_adjoinTwoRootsAndCoords S θ θ₁
  refine ⟨g₀ / h₀, ⟨g₀, hg₀, h₀, hh₀, hh₀1, rfl⟩, ?_⟩
  have hinv : (h * h₀)⁻¹ ∈ localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁) :=
    inv_mem_localizationAtCenterSubalgebra (hle (mul_mem hh (hle0 hh₀))) (by rw [map_mul, hh1, hh₀1, one_mul])
  have := MemIdealSpan.mul_left hinv ((MemIdealSpan.mul_left (hle (hle0 hh₀)) hgm).sub
    (MemIdealSpan.mul_left (hle (hle0 hg₀)) hhm))
  rwa [show (h * h₀)⁻¹ * (h₀ * (g - g₀) - g₀ * (h - h₀)) = g / h - g₀ / h₀ by
    field_simp; ring] at this

theorem exists_eq_add_mul_add_pow_mul {S : MonomialChart w l} {θ θ₁ μ : Ω} {D : Subalgebra k Ω} (hB : ∀ f ∈ adjoinTwoRootsAndCoords S θ θ₁, w f ≤ 1)
    (hSR : S.R ≤ localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) (hk : MemIdealSpan (localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁)) S.x (θ - θ₁)) (hμ : μ ∈ D)
    {z : Fin S.r → Ω} (hz : ∀ i, z i ∈ D) (hxz : ∀ i, S.x i = μ * z i) (N : ℕ) :
    ∀ f ∈ localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁), ∃ f₀ ∈ localizationAtCenterSubalgebra w (adjoinRootOfSpecialization S θ₁), ∃ P ∈ localizationAtCenterSubalgebra w (adjoinRootOfSpecialization S θ₁) ⊔ D,
      ∃ r ∈ localizationAtCenterSubalgebra w (D ⊔ adjoinTwoRootsAndCoords S θ θ₁), f = f₀ + μ * P + μ ^ N * r := by
  have hR1 : localizationAtCenterSubalgebra w (adjoinTwoRootsAndCoords S θ θ₁) ≤ localizationAtCenterSubalgebra w (D ⊔ adjoinTwoRootsAndCoords S θ θ₁) := localizationAtCenterSubalgebra_mono le_sup_right
  have hDp : D ≤ localizationAtCenterSubalgebra w (D ⊔ adjoinTwoRootsAndCoords S θ θ₁) := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hS0 : localizationAtCenterSubalgebra w (adjoinRootOfSpecialization S θ₁) ≤ localizationAtCenterSubalgebra w (adjoinRootOfSpecialization S θ₁) ⊔ D := le_sup_left
  have hDs : D ≤ localizationAtCenterSubalgebra w (adjoinRootOfSpecialization S θ₁) ⊔ D := le_sup_right
  induction N with
  | zero =>
    intro f hf
    exact ⟨0, zero_mem _, 0, zero_mem _, f, hR1 hf, by simp⟩
  | succ N ih =>
    intro f hf
    obtain ⟨f₀, hf₀, a, ha, e⟩ := exists_sub_memIdealSpan_of_mem_centerSubalgebra hB hSR hk hf
    choose b hb P hP s hs es using fun i => ih (a i) (ha i)
    refine ⟨f₀, hf₀, ∑ i, z i * (b i + μ * P i),
      sum_mem fun i _ => mul_mem (hDs (hz i)) (add_mem (hS0 (hb i)) (mul_mem (hDs hμ) (hP i))),
      ∑ i, z i * s i, sum_mem fun i _ => mul_mem (hDp (hz i)) (hs i), ?_⟩
    have e' : f = f₀ + ∑ i, a i * S.x i := by rw [← e]; ring
    rw [e', add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxz i, es i]
    ring

end Desingularization.SemistableReduction.GoodCharts.CoordinateExpansion

namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.CoordinateExpansion

theorem expansionInCoordinates_of_isTrivialOnBase {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hH : ImmediateExtensions.NewtonHenselPolynomial k Ω w) : ExpansionInCoordinates k Ω w := by
  intro l S θ G hS
  obtain ⟨θ₁, h0, h1, h2⟩ := exists_simple_root_specializeCoeffs_near hw hH hS
  refine ⟨θ₁, h0, h1, h2, fun μ D _ hμ hxz => ?_⟩
  have hSR := localRing_le_centerSubalgebra (θ₁ := θ₁) hS
  have hk := memIdealSpan_sub_of_root_specializeCoeffs hw hS h0 h1 h2
  have hB := valuation_le_one_of_mem_adjoinTwoRootsAndCoords hw hS h1
  choose z hz hxz using hxz
  refine ⟨?_, fun f hf N => exists_eq_add_mul_add_pow_mul hB hSR hk hμ hz hxz N f (hSR hf)⟩
  obtain ⟨a, ha, e⟩ := hk
  refine ⟨∑ i, a i * z i, sum_mem fun i _ => mul_mem (localizationAtCenterSubalgebra_mono le_sup_right (ha i))
    (le_sup_left.trans (le_localizationAtCenterSubalgebra _) (hz i)), ?_⟩
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hxz i]; ring

end Desingularization.SemistableReduction.GoodCharts
