import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ReesPieces
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.WeightedCentres
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGenerationOverPerfectFields
namespace Desingularization.FunctorialResolution.FiberPointConstruction.PolygonReesData.PolynomialReesDomains
universe u

open Polynomial
open scoped nonZeroDivisors

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

private lemma algebraMap_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), MvPolynomial.algebraMap_eq]
  refine IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ?_)
  exact fun h => ha (MvPolynomial.C_injective _ _ (h.trans MvPolynomial.C_0.symm))

private noncomputable def unitElement (a c : A) (d : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * ∏ _E : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d))

private lemma unitElement_mem {𝔞 𝔠 : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {a c : A} (ha : a ∈ 𝔞) (hc : c ∈ 𝔠) :
    unitElement (r := r) a c d ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d :=
  Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal hc)
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.prod_mem_prod_submodule _ _ _ fun _ _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal (Ideal.pow_mem_pow ha _)))

private lemma monomialVariable_mul_unitElement_mem {𝔞 𝔠 : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {a c : A} (ha : a ∈ 𝔞) (hc : c ∈ 𝔠)
    (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * unitElement (r := r) a c d ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d := by
  classical
  let x : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := fun E =>
    if E = D then algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D else algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d))
  have e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * unitElement (r := r) a c d = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * ∏ E, x E := by
    unfold unitElement
    rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ D),
      ← Finset.mul_prod_erase Finset.univ (fun _ => algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d))) (Finset.mem_univ D)]
    have : ∏ E ∈ Finset.univ.erase D, x E = ∏ E ∈ Finset.univ.erase D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d)) :=
      Finset.prod_congr rfl fun E hE => if_neg (Finset.ne_of_mem_erase hE)
    rw [this]
    simp only [x, if_pos rfl]
    ring
  rw [e]
  refine Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal hc) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.prod_mem_prod_submodule _ _ _ fun E _ => ?_)
  by_cases hE : E = D
  · simp only [x, if_pos hE]
    subst hE
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mul_variable_mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal (Ideal.pow_mem_pow ha _))
  · simp only [x, if_neg hE]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal (Ideal.pow_mem_pow ha _))

private lemma unitElement_ne_zero {a c : A} (ha : a ≠ 0) (hc : c ≠ 0) (d : ℕ) : unitElement (r := r) a c d ≠ 0 :=
  mul_ne_zero (algebraMap_ne_zero hc) (Finset.prod_ne_zero_iff.2 fun _ _ => algebraMap_ne_zero (pow_ne_zero _ ha))

private lemma exists_pow_mul_mem_pow {𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} {e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (he : e ∈ 𝔈) (hμ : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * e ∈ 𝔈)
    (f : MvPolynomial (Fin r) A) :
    ∃ N : ℕ, ∀ n, N ≤ n → e ^ n * algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f ∈ 𝔈 ^ n := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun n _ => ?_⟩
    have h : e ^ n * algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.C a) = a • e ^ n := by
      rw [Algebra.smul_def, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), mul_comm]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ he n)
  | add p q hp hq =>
    refine hp.elim fun Np hNp => hq.elim fun Nq hNq => ⟨max Np Nq, fun n hn => ?_⟩
    rw [map_add, mul_add]
    exact add_mem (hNp n (le_of_max_le_left hn)) (hNq n (le_of_max_le_right hn))
  | mul_X p D hp =>
    refine hp.elim fun Np hNp => ⟨Np + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : e ^ (m + 1) * algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (p * MvPolynomial.X D) =
        (e ^ m * algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * e) := by
      rw [map_mul, pow_succ]; unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable; ring
    rw [h, pow_succ]
    exact Submodule.mul_mem_mul (hNp m (by omega)) (hμ D)

end

section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDatum_polynomialRees_of_domain {k : Type u} [Field k] [PerfectField k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {r : ℕ} {𝔞 𝔟 IS : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)}
    (hQ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q 𝔞 𝔟 IS 𝔡 d) (ha : ∃ x ∈ 𝔞, x ∈ A⁰) (hb : ∃ x ∈ 𝔟, x ∈ A⁰) (hs : ∃ x ∈ IS, x ∈ A⁰) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ 1 * IS ^ 1) 𝔞 𝔡 d) IS := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hFG := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.fg_of_perfectField k A (𝔟 ^ 1 * IS ^ 1) 𝔞 IS 𝔡 d Q hQ
  refine ha.elim fun a ha => hb.elim fun b hb => hs.elim fun s hs => ?_
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha.2
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb.2
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs.2
  have hbs : b * s ∈ 𝔟 ^ 1 * IS ^ 1 := by rw [pow_one, pow_one]; exact Ideal.mul_mem_mul hb.1 hs.1
  have heM := unitElement_mem (r := r) (𝔡 := 𝔡) (d := d) ha.1 hbs
  have hμ := monomialVariable_mul_unitElement_mem (r := r) (𝔡 := 𝔡) (d := d) ha.1 hbs
  have hne := unitElement_ne_zero (r := r) ha0 (mul_ne_zero hb0 hs0) d
  refine ⟨inferInstance, inferInstance, hQ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg _ _ _ _, ⟨_, heM, hne.isUnit⟩,
    ⟨s, hs.1, (algebraMap_ne_zero hs0).isUnit⟩, hFG.1, hFG.2, fun y => ?_⟩
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin r) A) y
  refine (exists_pow_mul_mem_pow heM hμ f).elim fun Nf hf => (exists_pow_mul_mem_pow heM hμ g).elim fun Ng hg' => ?_
  have hg0 : algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) g ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hg
  refine ⟨max Nf Ng, _, _, hf _ (le_max_left _ _), hg' _ (le_max_right _ _),
    (mul_ne_zero (pow_ne_zero _ hne) hg0).isUnit, ?_⟩
  field_simp

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.isDimensionDecomposition_singleton (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {D : ℕ} (hD : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Q D) : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q {D} (fun _ => 1) := by
  refine ⟨fun _ _ => ⟨Q.one_mem_piece, IsIdempotentElem.one⟩, fun a ha b hb hne => ?_, by simp, fun a ha Qe hR => ?_⟩
  · rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hne
  · rw [Finset.mem_singleton] at ha
    subst ha
    refine (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.hasRelativeDimension_iff k Qe a).mpr fun n n' y₁ y₂ hy₁ hy₂ => ?_
    have e₁ : y₁ ∈ algebraMap K (Localization.Away (1 : K)) '' (Q.piece (n + 1, 0) : Set K) := by
      rw [← hR.2]; exact hy₁
    have e₂ : y₂ ∈ algebraMap K (Localization.Away (1 : K)) '' (Q.piece (0, n' + 1) : Set K) := by
      rw [← hR.2]; exact hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := e₁
    obtain ⟨x₂, hx₂, rfl⟩ := e₂
    exact (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.smoothOfDimension_restriction_iff k Q Q.one_mem_piece IsIdempotentElem.one Qe hR hx₁ hx₂ hy₁ hy₂).mp
      ((_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.hasRelativeDimension_iff k Q a).mp hD _ _ _ _ _ _)

end

end Desingularization.FunctorialResolution.FiberPointConstruction.PolygonReesData.PolynomialReesDomains
