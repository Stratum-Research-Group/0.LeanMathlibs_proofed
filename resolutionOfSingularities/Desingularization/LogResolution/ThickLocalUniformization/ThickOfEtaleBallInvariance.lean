import Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemmaDefs
import Desingularization.LogResolution.ThickLocalUniformization.ThickComap
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusEvaluation
import Desingularization.LogResolution.ThickLocalUniformization.CompleteAlgClosedAmbient
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem coeff_single_one_mul {σ : Type} {K : Type u} [Field K] (j : σ) (F G : MvPowerSeries σ K) :
    coeff (Finsupp.single j 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single j 1) G + constantCoeff G * coeff (Finsupp.single j 1) F := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [mul_comm]

theorem map_frobeniusEval_eq_sum_pderiv {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] {D : ℕ} (t : Fin D → K) (δ : K → K)
    (h : IsDerivationOn (⊤ : Subring K) δ) (g : MvPolynomial (Fin D) K) :
    δ (FrobeniusComponents.frobeniusEval p t g) = ∑ l, δ (t l) * FrobeniusComponents.frobeniusEval p t (MvPolynomial.pderiv l g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
    have e : FrobeniusComponents.frobeniusEval p t (MvPolynomial.C c) = c ^ (n + 1) := by simp [FrobeniusComponents.frobeniusEval, frobenius_def, ← hn]
    rw [e, FrobeniusComponents.apply_pow_succ_of_isDerivationOn h trivial, ← hn]
    simp
  | add f g hf hg =>
    rw [map_add, h.1 _ trivial _ trivial, hf, hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [map_add, map_add, mul_add]
  | mul_X f i hf =>
    have e : FrobeniusComponents.frobeniusEval p t (MvPolynomial.X i) = t i := by simp [FrobeniusComponents.frobeniusEval]
    rw [map_mul, h.2 _ trivial _ trivial, hf, e]
    have : ∀ l, δ (t l) * FrobeniusComponents.frobeniusEval p t (MvPolynomial.pderiv l (f * MvPolynomial.X i)) =
        (if l = i then FrobeniusComponents.frobeniusEval p t f * δ (t i) else 0) + t i * (δ (t l) * FrobeniusComponents.frobeniusEval p t (MvPolynomial.pderiv l f)) := fun l => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, e, MvPolynomial.pderiv_X]
      by_cases hl : l = i
      · subst hl; simp; ring
      · simp [hl, Pi.single_apply, Ne.symm hl]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]

theorem isThickOfInvariantUnderEtaleBall (k : Type u) [Field k] : IsThickOfInvariantUnderEtaleBall k := by
  classical
  intro K _ _ Ω _ _ _ η P L hP hL ⟨n, q, x, ε, r, hr, ⟨hmv, _, hdeg, htr, hx⟩, hfix⟩
  obtain ⟨hp1, t, ht⟩ := hdeg
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hp1
  have hΩ : ringExpChar Ω = ringExpChar K := (Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω).trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).symm
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.IsThick
  rw [hΩ]
  generalize ringExpChar K = p at *
  haveI : Fact p.Prime := ⟨hp⟩
  let E : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let v : Valuation K ℝ≥0 := (normValuation Ω).comap (P : K →+* Ω)
  have hv : ∀ f, (v f : ℝ) = η.v f := fun f => hP.2 f
  let δ : Fin (Fintype.card (Fin n)) → K → K := fun j f => coeff (Finsupp.single (E j) 1) (q f)
  have hδ : ∀ j, IsDerivationOn (⊤ : Subring K) (δ j) :=
    fun j => ⟨fun a _ b _ => by simp only [δ, map_add], fun a _ b _ => by
      simp only [δ, map_mul, coeff_single_one_mul, hmv a, hmv b]⟩
  have hdet : (Matrix.of fun j i => δ j ((RingHom.id K) (t i))).det ≠ 0 := by
    choose G hG using fun i => FrobeniusComponents.frobeniusEval_surjective (p := p) ht (x (E i))
    let B : Matrix _ _ K := Matrix.of fun l i => FrobeniusComponents.frobeniusEval p t (MvPolynomial.pderiv l (G i))
    have hM : (Matrix.of fun j i => δ j ((RingHom.id K) (t i))) * B =
        Matrix.diagonal fun i => if ε (E i) then x (E i) else 1 := by
      ext j i
      rw [Matrix.mul_apply]
      have := map_frobeniusEval_eq_sum_pderiv t (δ j) (hδ j) (G i)
      rw [hG] at this
      refine this.symm.trans ?_
      simp only [δ, htr (E i), Matrix.diagonal_apply]
      have h0 : (Finsupp.single (E j) 1 : Fin n →₀ ℕ) ≠ 0 := by simp
      have h1 : (Finsupp.single (E j) 1 = Finsupp.single (E i) 1) ↔ j = i := by
        rw [Finsupp.single_left_inj one_ne_zero, E.injective.eq_iff]
      by_cases hji : j = i
      · subst hji
        cases ε (E j) <;> simp [coeff_C_mul, coeff_one, coeff_C, h0, coeff_X, mul_add]
      · cases ε (E i) <;> simp [coeff_C_mul, coeff_one, coeff_C, h0, coeff_X, h1, hji, mul_add]
    intro h0
    have := congrArg Matrix.det hM
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_diagonal] at this
    refine Finset.prod_ne_zero_iff.2 (fun i _ => ?_) this.symm
    split_ifs with h
    exacts [hx _ h, one_ne_zero]
  have hT := thickComapOfBoundedDerivations.{u, u} p K K v _ t ht ⊤ (fun f => ⟨f, trivial, 1, trivial, one_ne_zero, (div_one f).symm⟩)
    (fun _ => trivial) (RingHom.id K) ⊤ (fun _ _ => trivial) δ (NNReal.mk r⁻¹ (inv_pos.2 hr).le) hδ (fun j f _ => by
      have h := (hfix f (by rw [hP.1]; trivial)).2 (Finsupp.single (E j) 1)
      have e : radiusPow (fun _ : Fin n => r) (Finsupp.single (E j) 1) = r := by simp [radiusPow]
      rw [e] at h
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hv, hv]
      change _ ≤ r⁻¹ * _
      rw [inv_mul_eq_div, le_div_iff₀ hr]
      exact h) hdet
  let φ : K →+* overPrimeSubfield L := (P : K →+* Ω).codRestrict (overPrimeSubfield L).toSubfield fun f => (hL _).2 ⟨f, rfl⟩
  have hφ : Function.Bijective φ := ⟨φ.injective, fun z => by
    obtain ⟨f, hf⟩ := (hL z).1 z.2
    exact ⟨f, Subtype.ext hf⟩⟩
  exact ValuationTransport.isThick_map p (RingEquiv.ofBijective φ hφ) (fun _ => rfl) hT

end Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma
