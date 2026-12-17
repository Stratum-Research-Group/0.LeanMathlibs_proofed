import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LexLowestCoeff
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {K : Type u} [Field K] {σ : Type}

theorem exists_mul_pow_mem_not_mem [Finite σ] (O : Subring K) {D F : MvPowerSeries σ K} (hD : D ≠ 0)
    (hF : ¬ HasCoeffsIn (O : Set K) F) (h : ∀ n : ℕ, HasCoeffsIn (O : Set K) (D * F ^ n)) :
    ∃ c x : K, c ≠ 0 ∧ x ∉ O ∧ ∀ n : ℕ, c * x ^ n ∈ O := by
  classical
  letI : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
  have wf : WellFounded (fun a b : σ →₀ ℕ => toLex a < toLex b) :=
    InvImage.wf toLex (Finsupp.Lex.wellFoundedLT_of_finite (α := σ) (N := ℕ))
  let F' : MvPowerSeries σ K := fun d => if coeff d F ∈ O then 0 else coeff d F
  have hF'd : ∀ d, coeff d F' = if coeff d F ∈ O then 0 else coeff d F := fun d => rfl
  let G := F - F'
  have hG : G ∈ (coeffSubring O : Subring (MvPowerSeries σ K)) := fun d => by
    show coeff d (F - F') ∈ O
    rw [map_sub, hF'd]; split_ifs with h1
    · simpa using h1
    · simp [O.zero_mem]
  have hDF : ∀ n, D * F ^ n ∈ (coeffSubring O : Subring (MvPowerSeries σ K)) := h
  have hDF' : ∀ n, D * F' ^ n ∈ (coeffSubring O : Subring (MvPowerSeries σ K)) := by
    intro n
    have : F' = F + -G := by simp only [G]; ring
    rw [this, add_pow, Finset.mul_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [show D * (F ^ m * (-G) ^ (n - m) * (n.choose m : MvPowerSeries σ K)) =
      (D * F ^ m) * ((-G) ^ (n - m) * (n.choose m : MvPowerSeries σ K)) by ring]
    exact Subring.mul_mem _ (hDF m)
      (Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ hG) _) (natCast_mem _ _))
  obtain ⟨e, he, hmin⟩ := wf.has_min {d | coeff d F ∉ O} (by
    by_contra h0; apply hF; intro d; by_contra hd; exact h0 ⟨d, hd⟩)
  obtain ⟨a0, ha0⟩ := exists_coeff_ne_zero hD
  obtain ⟨a, ha, amin⟩ := wf.has_min {d | coeff d D ≠ 0} ⟨a0, ha0⟩
  have hM : ∀ x ∈ (⊤ : Subring K), ∀ y ∈ (⊥ : AddSubmonoid K), x * y ∈ (⊥ : AddSubmonoid K) := by
    intro x _ y hy; rw [AddSubmonoid.mem_bot] at hy ⊢; simp [hy]
  have htop : ∀ P : MvPowerSeries σ K, HasCoeffsIn ((⊤ : Subring K) : Set K) P :=
    fun P d => Subring.mem_top _
  have hF'low : ∀ e', toLex e' < toLex e → coeff e' F' ∈ (⊥ : AddSubmonoid K) := by
    intro e' he'
    rw [AddSubmonoid.mem_bot, hF'd, if_pos]
    by_contra hc; exact hmin e' hc he'
  have hDlow : ∀ a', toLex a' < toLex a → coeff a' D ∈ (⊥ : AddSubmonoid K) := by
    intro a' ha'
    rw [AddSubmonoid.mem_bot]; by_contra hc; exact amin a' hc ha'
  refine ⟨coeff a D, coeff e F, ha, he, fun n => ?_⟩
  obtain ⟨p1, p2⟩ := coeff_pow_lex_lowest ⊤ ⊥ hM (htop F') e hF'low n
  obtain ⟨-, m, hm, hmeq⟩ := coeff_mul_lex_lowest ⊤ ⊥ hM (htop D) (htop (F' ^ n)) a (n • e) hDlow p1
  obtain ⟨m', hm', hm'eq⟩ := p2
  rw [AddSubmonoid.mem_bot] at hm hm'
  have := hDF' n (a + n • e)
  rw [hmeq, hm'eq, hm, hm', hF'd, if_neg he] at this
  simpa using this

theorem mem_of_forall_mul_pow_mem {k : Type u} [Field k] [Algebra k K] {N : Subalgebra k K} (hN : IsNoetherianRing N)
    (hn : IsNormal N) {c x : K} (hc : c ≠ 0) (h : ∀ n : ℕ, c * x ^ n ∈ N) : x ∈ N := by
  haveI := hN
  apply hn
  let L : Submodule N K := Submodule.span N {c⁻¹}
  haveI : IsNoetherian N L := isNoetherian_of_fg_of_noetherian L (Submodule.fg_span_singleton _)
  have hle : Subalgebra.toSubmodule (Algebra.adjoin N {x}) ≤ L := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro y hy
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.1 hy
    refine Submodule.mem_span_singleton.2 ⟨⟨c * x ^ n, h n⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    field_simp
  exact IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) x (Algebra.subset_adjoin rfl)

theorem hasCoeffsIn_of_isNormal_of_mul_pow {k : Type u} [Field k] [Algebra k K] [Finite σ] {N : Subalgebra k K}
    {D F : MvPowerSeries σ K} (hN : IsNoetherianRing N) (hn : IsNormal N) (hD : D ≠ 0)
    (h : ∀ n : ℕ, HasCoeffsIn (N : Set K) (D * F ^ n)) : HasCoeffsIn (N : Set K) F := by
  by_contra hF
  obtain ⟨c, x, hc, hx, hcx⟩ := exists_mul_pow_mem_not_mem N.toSubring hD hF h
  exact hx (mem_of_forall_mul_pow_mem hN hn hc hcx)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
