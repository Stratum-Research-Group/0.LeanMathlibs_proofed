import Foliation.AllRanks.Local.Slicing.EnlargementTransferHypotheses
import Foliation.AllRanks.Local.Slicing.FreeStronglyGoodTransferIndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Polynomial

section DerK

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem derivation_aeval_sub_derivative_mul_mem {N : Subalgebra k E} (J : Submodule N E) (D : Derivation k E E) {A : Type*} [CommRing A]
    [Algebra A E] (hAJ : ∀ a : A, D (algebraMap A E a) ∈ J) {z : E} (hz : z ∈ N) (P : Polynomial A) :
    D (aeval z P) - aeval z (derivative P) * D z ∈ J := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : D (aeval z (p + q)) - aeval z (derivative (p + q)) * D z =
        (D (aeval z p) - aeval z (derivative p) * D z) + (D (aeval z q) - aeval z (derivative q) * D z) := by
      simp only [_root_.map_add, derivative_add]; ring
    rw [e]; exact J.add_mem hp hq
  | monomial n a =>
    have e : D (aeval z (monomial n a)) - aeval z (derivative (monomial n a)) * D z =
        z ^ n * D (algebraMap A E a) := by
      simp only [aeval_monomial, derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, _root_.map_mul, _root_.map_natCast]
        push_cast
        ring
    rw [e]
    exact J.smul_mem (⟨z ^ n, N.pow_mem hz n⟩ : N) (hAJ a)

theorem derivation_eq_zero_of_eq_zero_on_algebraic_base (K : IntermediateField k E) (halg : Algebra.IsAlgebraic K E) (θ : Derivation k E E)
    (hθ : ∀ a ∈ K, θ a = 0) : θ = 0 := by
  apply Derivation.ext
  intro z
  have hint : IsIntegral K z := (halg.isAlgebraic z).isIntegral
  have h1 := derivation_aeval_sub_derivative_mul_mem (N := ⊤) (⊥ : Submodule (⊤ : Subalgebra k E) E) θ (A := K)
    (fun a => by rw [Submodule.mem_bot]; exact hθ _ a.2) (Algebra.mem_top (x := z)) (minpoly K z)
  rw [Submodule.mem_bot, minpoly.aeval, _root_.map_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h1
  rcases h1 with h | h
  · exact absurd h ((minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval K z))
  · simpa using h

theorem derivation_mem_subfield_of_isIntegral (K : IntermediateField k E) (L : Subfield E) (hKL : ∀ a ∈ K, a ∈ L)
    (θ : Derivation k E E) (hθ : ∀ a ∈ K, θ a ∈ L) {z : E} (hzL : z ∈ L) (hint : IsIntegral K z) : θ z ∈ L := by
  let N : Subalgebra k E :=
    { carrier := L
      mul_mem' := L.mul_mem
      one_mem' := L.one_mem
      add_mem' := L.add_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => hKL _ (K.algebraMap_mem c) }
  let J : Submodule N E :=
    { carrier := L
      add_mem' := L.add_mem
      zero_mem' := L.zero_mem
      smul_mem' := fun c _ hz => L.mul_mem c.2 hz }
  have h1 := derivation_aeval_sub_derivative_mul_mem (N := N) J θ (A := K) (fun a => hθ _ a.2) hzL (minpoly K z)
  rw [minpoly.aeval, _root_.map_zero, zero_sub] at h1
  have h2 : aeval z (derivative (minpoly K z)) * θ z ∈ L := by
    have := L.neg_mem h1
    simpa using this
  have hd : aeval z (derivative (minpoly K z)) ∈ L := by
    rw [aeval_eq_sum_range]
    refine L.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact L.mul_mem (hKL _ (derivative (minpoly K z) |>.coeff i).2) (L.pow_mem hzL i)
  have hd0 := (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval K z)
  have := L.mul_mem (L.inv_mem hd) h2
  rwa [← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at this

theorem lie_mem_extendedFoliation_of_isAlgebraic (K : IntermediateField k E) (halg : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K))
    (hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) :
    ∀ θ ∈ extendedFoliation K F, ∀ η ∈ extendedFoliation K F, ⁅θ, η⁆ ∈ extendedFoliation K F := by
  set G := {θ : Derivation k E E | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)}
  have hgen : ∀ θ ∈ G, ∀ η ∈ G, ⁅θ, η⁆ ∈ G := by
    rintro θ ⟨D, hD, hθ⟩ η ⟨D', hD', hη⟩
    refine ⟨⁅D, D'⁆, hinv D hD D' hD', fun a => ?_⟩
    rw [Derivation.commutator_apply, Derivation.commutator_apply, hη a, hθ a]
    rw [show θ ((D' a : K) : E) = ((D (D' a) : K) : E) from hθ (D' a),
      show η ((D a : K) : E) = ((D' (D a) : K) : E) from hη (D a)]
    rfl
  have hsmul_l : ∀ (e : E) (θ η : Derivation k E E), ⁅e • θ, η⁆ = e • ⁅θ, η⁆ - (η e) • θ := by
    intro e θ η
    apply Derivation.ext; intro z
    simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.coe_sub,
      Pi.sub_apply, Derivation.leibniz]
    ring
  have hsmul_r : ∀ (e : E) (θ η : Derivation k E E), ⁅θ, e • η⁆ = e • ⁅θ, η⁆ + (θ e) • η := by
    intro e θ η
    apply Derivation.ext; intro z
    simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.coe_add,
      Pi.add_apply, Derivation.leibniz]
    ring

  have h1 : ∀ η ∈ G, ∀ θ ∈ extendedFoliation K F, ⁅θ, η⁆ ∈ extendedFoliation K F := by
    intro η hη θ hθ
    induction hθ using Submodule.span_induction with
    | mem θ hθ => exact Submodule.subset_span (hgen θ hθ η hη)
    | zero => simp
    | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
    | smul e a ha' ha =>
      rw [hsmul_l]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ ha')
  intro θ hθ η hη
  induction hη using Submodule.span_induction with
  | mem η hη => exact h1 η hη θ hθ
  | zero => simp
  | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
  | smul e a ha' ha =>
    rw [hsmul_r]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ ha')

end DerK

section CdcHens

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem chartDerivationCriterion_of_isHenselizationAtOrigin (hac : IsAlgClosed E) {κ : IntermediateField k E} {S : Subalgebra k E} {W : Type} [Fintype W]
    {y : W → S} (hS : IsHenselizationAtOrigin κ S y) {d : ℕ} (tt : Fin d → E)
    (hF : IntermediateField.adjoin k (Set.range tt) ≤ κ)
    (hKalg : ∀ c ∈ κ, IsIntegral (IntermediateField.adjoin k (Set.range tt)) c)
    (J : AddSubgroup E) (hJ : ∀ r ∈ S, ∀ z ∈ J, r * z ∈ J) (Dr : Derivation k E E)
    (htt : ∀ j, Dr (tt j) ∈ J) (hy : ∀ v, Dr ((y v : S) : E) ∈ J) : ∀ z ∈ S, Dr z ∈ J := by
  haveI : IsLocalRing S := isLocalRing_of_isHenselizationAtOrigin hS
  obtain ⟨V, hSV, hSdom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating S
  have hEq := eq_hensLocalPolyAtOrigin hS V hac hSV hSdom htriv
  let J' : Submodule (hensLocalPolyAtOrigin V hac htriv (valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hS V hSV hSdom) (valuation_var_lt_one_of_isHenselizationAtOrigin hS V hSV hSdom) (algebraicIndependent_vars_of_isHenselizationAtOrigin hS)) E :=
    { carrier := J
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun c z hz => hJ c (hEq.ge c.2) z hz }
  have key := chartDerivationCriterion_hensLocalPolyAtOrigin (V := V) (hac := hac) (htriv := htriv) (hK1 := valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hS V hSV hSdom)
    (hx := valuation_var_lt_one_of_isHenselizationAtOrigin hS V hSV hSdom) (hind := algebraicIndependent_vars_of_isHenselizationAtOrigin hS) tt hF hKalg J' Dr htt hy
  intro z hz
  exact key z (hEq.le hz)

end CdcHens

end Foliation.AllRanks.Local.Slicing
