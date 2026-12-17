import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.EffectiveCartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.ReesCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.IntegralClosureIdeal
open AlgebraicGeometry CategoryTheory Polynomial

universe u

section

section
variable {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.constant_mem_reesAlgebra (I : Ideal R) (c : R) : C c ∈ reesAlgebra I := by
  rw [mem_reesAlgebra_iff]
  intro i
  rw [coeff_C]
  split_ifs with h
  · subst h; simp
  · exact Submodule.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.monomial_mem_reesAlgebra (I : Ideal R) (c : R) (i : ℕ) (hc : c ∈ I ^ i) : C c * X ^ i ∈ reesAlgebra I := by
  rw [mem_reesAlgebra_iff]
  intro k
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; exact hc
  · exact Submodule.zero_mem _

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.integralClosureIdeal (I : Ideal R) : Ideal R where
  carrier := {x | IsIntegral (reesAlgebra I) (C x * X)}
  zero_mem' := by
    show IsIntegral _ (C 0 * X)
    rw [map_zero, zero_mul]; exact isIntegral_zero
  add_mem' := by
    intro a b ha hb
    show IsIntegral _ (C (a + b) * X)
    rw [map_add, add_mul]; exact ha.add hb
  smul_mem' := by
    intro c x hx
    show IsIntegral _ (C (c * x) * X)
    have h1 : IsIntegral (reesAlgebra I) (C c) :=
      isIntegral_algebraMap (R := reesAlgebra I) (A := R[X]) (x := ⟨C c, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.constant_mem_reesAlgebra I c⟩)
    rw [map_mul, mul_assoc]; exact h1.mul hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.mem_integralClosureIdeal_of_isIntegralOverIdeal {I : Ideal R} {x : R} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal I x) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.integralClosureIdeal I := by
  obtain ⟨n, c, -, hc, he⟩ := h
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.isIntegral_rees_of_integral_equation I x n c (fun i => ?_) he
  exact isIntegral_algebraMap (R := reesAlgebra I) (A := R[X])
    (x := ⟨C (c (i + 1)) * X ^ (i + 1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.monomial_mem_reesAlgebra I _ _ (hc (i + 1))⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_of_mem_integralClosureIdeal {I : Ideal R} {x : R} (h : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.integralClosureIdeal I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal I x := by
  obtain ⟨n, c, hc, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.exists_integral_equation_of_isIntegral_rees I x h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 : (1 : R) = 0 := by simpa using he
    have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact ⟨1, fun _ => 0, le_rfl, fun i => by rw [Subsingleton.elim (0 : R) 0]; exact Submodule.zero_mem _, Subsingleton.elim _ _⟩
  · exact ⟨n, c, hn, hc, he⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_map {S : Type*} [CommRing S] (ψ : R →+* S) {I : Ideal R} {x : R} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal I x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal (I.map ψ) (ψ x) := by
  obtain ⟨n, c, hn, hc, he⟩ := h
  refine ⟨n, fun i => ψ (c i), hn, fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hc i)
  · have := congrArg ψ he
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_map_of_forall {S : Type*} [CommRing S] (ψ : R →+* S) {I J : Ideal R}
    (h : ∀ x ∈ J, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal I x) : ∀ y ∈ J.map ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal (I.map ψ) y := by
  have hle : J.map ψ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.integralClosureIdeal (I.map ψ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.mem_integralClosureIdeal_of_isIntegralOverIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_map ψ (h x hx))
  exact fun y hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_of_mem_integralClosureIdeal (hle hy)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isLocallyPrincipalNonZeroDivisor_of_integral_over_pow {W : Scheme.{u}} (K L : W.IdealSheafData) (n : ℕ) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor K)
    (hL : L ≤ K ^ n)
    (hint : ∀ x : W, ∃ O : W.Opens, x ∈ O ∧ ∀ U' : W.affineOpens, U'.1 ≤ O →
      ∀ y ∈ K.ideal U' ^ n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal (L.ideal U') y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L := by
  intro x
  obtain ⟨U1, f, hx, hf, hK1⟩ := hK x
  obtain ⟨O, hxO, hO⟩ := hint x
  obtain ⟨s, hsle, hxs⟩ := U1.2.exists_basicOpen_le (V := U1.1 ⊓ O) ⟨x, hx, hxO⟩ hx
  let U' : W.affineOpens := W.affineBasicOpen s
  have hU'1 : U' ≤ U1 := W.affineBasicOpen_le s
  let ρ := (W.presheaf.map (homOfLE (show U'.1 ≤ U1.1 from hU'1)).op).hom
  have hKU' : K.ideal U' = Ideal.span {ρ f} := by
    rw [← K.map_ideal hU'1, hK1, Ideal.map_span, Set.image_singleton]
    rfl
  have hρf : ρ f ∈ nonZeroDivisors Γ(W, U'.1) := by
    have := U1.2.isLocalization_basicOpen s
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(W, W.basicOpen s) hf
  have hle : L.ideal U' ≤ Ideal.span {(ρ f) ^ n} := by
    have := Scheme.IdealSheafData.le_def.mp hL U'
    rwa [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hKU', Ideal.span_singleton_pow] at this
  have hint' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal (L.ideal U') ((ρ f) ^ n) :=
    hO U' (hsle.trans inf_le_right) _
      (by rw [hKU']; exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
  exact ⟨U', (ρ f) ^ n, hxs, pow_mem hρf n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.eq_span_of_integral_over_ideal _ _ (pow_mem hρf n) hle hint'⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.IntegralClosureIdeal
