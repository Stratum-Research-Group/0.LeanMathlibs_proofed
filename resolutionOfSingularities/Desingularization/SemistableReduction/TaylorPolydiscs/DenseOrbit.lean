import Desingularization.SemistableReduction.TaylorPolydiscs.CentralAdditiveGroupAction
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]

def HasDenseOrbit (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ) : Prop := ∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0

theorem le_of_algebraicIndependent_of_adjoin_eq_top {N : ℕ} (a : Fin N → A) (hgen : Algebra.adjoin κ (Set.range a) = ⊤) {m : ℕ}
    {x : Fin m → A} (hx : AlgebraicIndependent κ x) : m ≤ N := by
  have hsurj : Function.Surjective (MvPolynomial.aeval a : MvPolynomial (Fin N) κ →ₐ[κ] A) := by
    intro y
    have hy : y ∈ (MvPolynomial.aeval a : MvPolynomial (Fin N) κ →ₐ[κ] A).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hgen]; trivial
    exact hy
  have h1 := hx.lift_cardinalMk_le_trdeg
  have h2 := trdeg_le_of_surjective (MvPolynomial.aeval a) hsurj
  rw [MvPolynomial.trdeg_of_isDomain] at h2
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast] at h1 h2
  have h3 := h1.trans ((Cardinal.lift_le.{0}).2 h2)
  simp only [Cardinal.lift_natCast] at h3
  exact_mod_cast h3

theorem algebraMap_surjective_of_finite [IsAlgClosed κ] (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ) (hd : HasDenseOrbit Γ o)
    (hfin : (Γ : Set (A ≃ₐ[κ] A)).Finite) : Function.Surjective (algebraMap κ A) := by
  have : Finite Γ := hfin.to_subtype
  let L : A →ₗ[κ] (Γ → κ) := LinearMap.pi fun g => o.toLinearMap.comp (g.1 : A ≃ₐ[κ] A).toLinearMap
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine hd f fun g hg => ?_
    have hfg := congrFun hf ⟨g, hg⟩
    simpa [L] using hfg
  have : FiniteDimensional κ A := FiniteDimensional.of_injective L hL
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := κ) (K := A)).2

theorem hasDenseOrbit_of_finiteIndex {Γ Γ' : Subgroup (A ≃ₐ[κ] A)} (o : A →ₐ[κ] κ) (hd : HasDenseOrbit Γ o)
    (hle : Γ' ≤ Γ) [hfi : (Γ'.subgroupOf Γ).FiniteIndex] : HasDenseOrbit Γ' o := by
  classical
  intro f hf
  have : Finite (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  set F := ∏ c : Γ ⧸ Γ'.subgroupOf Γ, ((c.out : Γ) : A ≃ₐ[κ] A) f with hFdef
  have hF : F = 0 := by
    refine hd F fun g hg => ?_
    rw [hFdef, map_prod, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (⟨g, hg⟩ : Γ)⁻¹)) ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) (⟨g, hg⟩ : Γ)⁻¹
    rw [hh]
    have hmem : ((⟨g, hg⟩ : Γ) * ((⟨g, hg⟩ : Γ)⁻¹ * (h : Γ)) : Γ) ∈ Γ'.subgroupOf Γ := by
      rw [mul_inv_cancel_left]; exact h.2
    rw [Subgroup.mem_subgroupOf] at hmem
    have hz := hf _ hmem
    simpa [AlgEquiv.mul_apply] using hz
  rw [hFdef, Finset.prod_eq_zero_iff] at hF
  obtain ⟨c, -, hc⟩ := hF
  exact (map_eq_zero_iff _ (AlgEquiv.injective _)).1 hc

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants
