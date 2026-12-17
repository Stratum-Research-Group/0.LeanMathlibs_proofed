import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.SeriesFamilies.PointsOfLocalization
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.ValuationCenters

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm MvPolynomial

noncomputable abbrev FunctionField (k : Type u) [Field k] (V : Type) : Type u := FractionRing (MvPolynomial V k)

noncomputable abbrev coord (k : Type u) [Field k] {V : Type} (v : V) : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V := algebraMap (MvPolynomial V k) (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) (X v)

variable {k : Type u} [Field k] {V : Type} {κ : Type u} [Field κ] [Algebra k κ]

def Represents (φ : MvPolynomial V k →ₐ[k] HahnRing κ) (f : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) (w : HahnRing κ) : Prop :=
  ∃ P Q : MvPolynomial V k, φ Q ≠ 0 ∧ f * algebraMap _ (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) Q = algebraMap _ _ P ∧ w * φ Q = φ P

theorem inj : Function.Injective (algebraMap (MvPolynomial V k) (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) := by
  exact IsFractionRing.injective _ _

theorem represents_unique {φ : MvPolynomial V k →ₐ[k] HahnRing κ} {f : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} {w w' : HahnRing κ} (h : Represents φ f w)
    (h' : Represents φ f w') : w = w' := by
  obtain ⟨P, Q, hQ, hf, hw⟩ := h
  obtain ⟨P', Q', hQ', hf', hw'⟩ := h'
  have hPQ : P * Q' = P' * Q := by
    apply inj
    rw [map_mul, map_mul, ← hf, ← hf']
    ring
  have key := congrArg φ hPQ
  rw [map_mul, map_mul, ← hw, ← hw'] at key
  have h0 : (w - w') * (φ Q * φ Q') = 0 := by linear_combination key
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 (mul_ne_zero hQ hQ')

theorem represents_mul {φ : MvPolynomial V k →ₐ[k] HahnRing κ} {f g : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} {w u : HahnRing κ} (h : Represents φ f w)
    (h' : Represents φ g u) : Represents φ (f * g) (w * u) := by
  obtain ⟨P, Q, hQ, hf, hw⟩ := h
  obtain ⟨P', Q', hQ', hf', hw'⟩ := h'
  refine ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_, ?_⟩
  · simp only [map_mul]
    rw [← hf, ← hf']
    ring
  · simp only [map_mul]
    rw [← hw, ← hw']
    ring

theorem represents_add {φ : MvPolynomial V k →ₐ[k] HahnRing κ} {f g : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} {w u : HahnRing κ} (h : Represents φ f w)
    (h' : Represents φ g u) : Represents φ (f + g) (w + u) := by
  obtain ⟨P, Q, hQ, hf, hw⟩ := h
  obtain ⟨P', Q', hQ', hf', hw'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_, ?_⟩
  · simp only [map_add, map_mul]
    rw [← hf, ← hf']
    ring
  · simp only [map_add, map_mul]
    rw [← hw, ← hw']
    ring

private theorem algebraMap_C_eq (c : k) :
    algebraMap (MvPolynomial V k) (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) (C c) = algebraMap k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem represents_algebraMap (φ : MvPolynomial V k →ₐ[k] HahnRing κ) (c : k) :
    Represents φ (algebraMap k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) c) (algebraMap k (HahnRing κ) c) := by
  refine ⟨C c, 1, by rw [map_one]; exact one_ne_zero, ?_, ?_⟩
  · rw [map_one, mul_one, algebraMap_C_eq]
  · rw [map_one, mul_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem represents_one (φ : MvPolynomial V k →ₐ[k] HahnRing κ) : Represents φ (1 : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) 1 := by
  exact ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp, by simp⟩

theorem ne_zero_of_represents {φ : MvPolynomial V k →ₐ[k] HahnRing κ} {f : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} {w : HahnRing κ} (h : Represents φ f w) (hw : w ≠ 0) :
    f ≠ 0 := by
  rintro rfl
  obtain ⟨P, Q, hQ, hf, hwP⟩ := h
  rw [zero_mul] at hf
  have hP : P = 0 := by
    apply inj
    rw [← hf, map_zero]
  rw [hP, map_zero] at hwP
  exact hw ((mul_eq_zero.1 hwP).resolve_right hQ)

theorem represents_inv {φ : MvPolynomial V k →ₐ[k] HahnRing κ} {f : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} {w u : HahnRing κ} (h : Represents φ f w) (hu : w * u = 1) :
    Represents φ f⁻¹ u := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hu
  have hf0 : f ≠ 0 := ne_zero_of_represents h hw0
  obtain ⟨P, Q, hQ, hf, hwP⟩ := h
  refine ⟨Q, P, ?_, ?_, ?_⟩
  · rw [← hwP]
    exact mul_ne_zero hw0 hQ
  · rw [← hf, ← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
  · rw [← hwP, ← mul_assoc, mul_comm u w, hu, one_mul]

noncomputable def polynomialMap (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (hA : ∀ v, coord k v ∈ A) : MvPolynomial V k →ₐ[k] A :=
  aeval fun v => ⟨_, hA v⟩

theorem polynomialMap_coe (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (hA : ∀ v, coord k v ∈ A) (P : MvPolynomial V k) :
    ((polynomialMap A hA P : A) : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) = algebraMap _ _ P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomialMap, algebraMap_C_eq]
  | add p q hp hq => simp only [map_add, AddMemClass.coe_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, MulMemClass.coe_mul, hp]
    simp [polynomialMap, coord]

theorem isUnitIn_mul {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)} {x y : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  exact ⟨R.mul_mem hx1 hy1, mul_ne_zero hx2 hy2, by rw [mul_inv]; exact R.mul_mem hx3 hy3⟩

theorem isUnitIn_pow {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)} {x : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨h1, h2, h3⟩ := hx
  exact ⟨R.pow_mem h1 n, pow_ne_zero n h2, by rw [← inv_pow]; exact R.pow_mem h3 n⟩

private theorem algebraMap_X (v : V) :
    algebraMap (MvPolynomial V k) (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) (X v) = coord k v := rfl

private theorem coord_ne_zero (v : V) : coord k v ≠ 0 := by
  intro h0
  exact MvPolynomial.X_ne_zero v (inj (by rw [map_zero]; exact h0))

theorem exists_mul_coord_pow_eq_algebraMap (vT : V) {x : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V}
    (hx : x ∈ Algebra.adjoin k (Set.range (fun v : V => coord k v) ∪ {(coord k vT)⁻¹})) :
    ∃ (P : MvPolynomial V k) (n : ℕ), x * coord k vT ^ n = algebraMap _ (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) P := by
  have ht : coord k vT ≠ 0 := coord_ne_zero vT
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨v, rfl⟩ | hx
    · exact ⟨X v, 0, by rw [pow_zero, mul_one, algebraMap_X]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ ht, map_one]⟩
  | algebraMap c => exact ⟨C c, 0, by rw [pow_zero, mul_one, algebraMap_C_eq]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, n, hP⟩ := hx
    obtain ⟨P', m, hP'⟩ := hy
    refine ⟨P * X vT ^ m + P' * X vT ^ n, n + m, ?_⟩
    simp only [map_add, map_mul, map_pow, algebraMap_X]
    rw [← hP, ← hP']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨P, n, hP⟩ := hx
    obtain ⟨P', m, hP'⟩ := hy
    refine ⟨P * P', n + m, ?_⟩
    rw [map_mul, ← hP, ← hP']
    ring

private theorem exists_eq_div_of_mem_localizationAt {K : Type u} [Field K] [Algebra k K] (S : Subalgebra k K)
    (p : Ideal S) (hp : p.IsPrime) {r : K}
    (hr : r ∈ _root_.Desingularization.LogRegularModels.localizationAt S p) :
    ∃ c b : S, b ∉ p ∧ r = (c : K) / (b : K) := by
  have hne : ∀ b : S, b ∉ p → (b : K) ≠ 0 := fun b hb h0 =>
    hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
  have h1 : (1 : S) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  change r ∈ Algebra.adjoin k ((S : Set K) ∪ {x | ∃ b : S, b ∉ p ∧ x = (b : K)⁻¹}) at hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap c => exact ⟨algebraMap k S c, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, b, hb, rfl⟩ := hx
    obtain ⟨c', b', hb', rfl⟩ := hy
    refine ⟨c * b' + c' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    rw [div_add_div _ _ (hne b hb) (hne b' hb')]
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c, b, hb, rfl⟩ := hx
    obtain ⟨c', b', hb', rfl⟩ := hy
    refine ⟨c * c', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    rw [div_mul_div_comm]
    push_cast
    ring

theorem represents_of_mem (W : _root_.Desingularization.LogRegularModels.Model k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (hA : ∀ v, coord k v ∈ A) (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ W)
    (vT : V) (hT : ∀ R ∈ W, (coord k vT)⁻¹ ∈ R → ∃ (B : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)),
      B = Algebra.adjoin k (Set.range (fun v : V => coord k v) ∪ {(coord k vT)⁻¹}) ∧ R ∈ _root_.Desingularization.LogRegularModels.spec B)
    (y : A →ₐ[k] HahnRing κ) (hyT : y ⟨_, hA vT⟩ ≠ 0) (a : A) : Represents (y.comp (polynomialMap A hA)) a (y a) := by
  obtain ⟨p, hp_def⟩ : ∃ p : Ideal A, p = RingHom.ker y.toRingHom := ⟨_, rfl⟩
  have hmem : ∀ b : A, b ∈ p ↔ y b = 0 := by
    intro b
    rw [hp_def]
    exact RingHom.mem_ker
  have hp : p.IsPrime := by
    rw [hp_def]
    exact RingHom.ker_isPrime _
  have ht0 : coord k vT ≠ 0 := coord_ne_zero vT
  have hRA : _root_.Desingularization.LogRegularModels.localizationAt A p ∈
      _root_.Desingularization.LogRegularModels.spec A := ⟨p, hp, rfl⟩
  have hAR : ∀ b : A, (b : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    fun b => Algebra.subset_adjoin (Or.inl b.2)
  have htR : (coord k vT)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    Algebra.subset_adjoin (Or.inr ⟨⟨_, hA vT⟩, fun h => hyT ((hmem _).1 h), rfl⟩)
  obtain ⟨B, hB, hRB⟩ := hT _ (hAX hRA) htR
  obtain ⟨q, hq, hRq⟩ := hRB
  have haB : (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ _root_.Desingularization.LogRegularModels.localizationAt B q := by
    rw [← hRq]
    exact hAR a
  obtain ⟨c, s, hs, has⟩ := exists_eq_div_of_mem_localizationAt B q hq haB
  have hs0 : (s : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem)
  have hsinv : (s : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
    rw [hRq]
    exact Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)
  obtain ⟨Pc, n, hPc⟩ := exists_mul_coord_pow_eq_algebraMap vT (x := (c : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (by rw [← hB]; exact c.2)
  obtain ⟨Ps, m, hPs⟩ := exists_mul_coord_pow_eq_algebraMap vT (x := (s : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (by rw [← hB]; exact s.2)
  obtain ⟨Q, hQdef⟩ : ∃ Q : MvPolynomial V k, Q = Ps * X vT ^ n := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial V k, P = Pc * X vT ^ m := ⟨_, rfl⟩
  have hQ' : algebraMap _ (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) Q = s * coord k vT ^ m * coord k vT ^ n := by
    rw [hQdef, map_mul, map_pow, ← hPs, algebraMap_X]
  have hP' : algebraMap _ (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) P = c * coord k vT ^ n * coord k vT ^ m := by
    rw [hPdef, map_mul, map_pow, ← hPc, algebraMap_X]
  have key : (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) * algebraMap _ (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) Q = algebraMap _ _ P := by
    rw [hQ', hP', has, div_mul_eq_mul_div, div_eq_iff hs0]
    ring
  have hz : y (polynomialMap A hA Q) ≠ 0 := by
    intro hz0
    have hzne : ((polynomialMap A hA Q : A) : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ≠ 0 := by
      rw [polynomialMap_coe, hQ']
      exact mul_ne_zero (mul_ne_zero hs0 (pow_ne_zero _ ht0)) (pow_ne_zero _ ht0)
    have hzinv : ((polynomialMap A hA Q : A) : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)⁻¹ ∈
        _root_.Desingularization.LogRegularModels.localizationAt A p := by
      rw [polynomialMap_coe, hQ', mul_inv, mul_inv, ← inv_pow, ← inv_pow]
      exact mul_mem (mul_mem hsinv (pow_mem htR _)) (pow_mem htR _)
    obtain ⟨c', b', hb', hcb⟩ := exists_eq_div_of_mem_localizationAt A p hp hzinv
    have hb'0 : (b' : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ≠ 0 := fun h0 => hb' (by rw [show b' = 0 from Subtype.ext h0]; exact p.zero_mem)
    have hb'eq : (b' : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) = (polynomialMap A hA Q : A) * c' := by
      rw [eq_div_iff hb'0] at hcb
      rw [← hcb, ← mul_assoc, mul_inv_cancel₀ hzne, one_mul]
    have hb'A : b' = polynomialMap A hA Q * c' := Subtype.ext hb'eq
    exact hb' ((hmem b').2 (by rw [hb'A, map_mul, hz0, zero_mul]))
  refine ⟨P, Q, ?_, key, ?_⟩
  · rw [AlgHom.comp_apply]
    exact hz
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [MulMemClass.coe_mul, polynomialMap_coe, polynomialMap_coe]
    exact key

end Desingularization.FunctorialResolution.JetTubes.ValuationCenters
