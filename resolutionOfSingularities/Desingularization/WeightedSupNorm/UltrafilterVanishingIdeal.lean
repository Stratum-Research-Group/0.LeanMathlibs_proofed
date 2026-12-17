import Mathlib

universe u
namespace Desingularization.PowerSeriesHomomorphisms.GaussNormExtension
open MvPolynomial

section
variable {κ : Type u} [Field κ] {Z : Type} {Γ' : Type u} (U : Ultrafilter Γ') (G : Γ' → Z → κ)

def ultrafilterVanishingIdeal : Ideal (MvPolynomial Z κ) where
  carrier := {f | ∀ᶠ g in (U : Filter Γ'), eval (G g) f = 0}
  add_mem' {f h} hf hh := by
    filter_upwards [hf, hh] with g h1 h2
    simp only [map_add, h1, h2, add_zero]
  zero_mem' := Filter.Eventually.of_forall fun g => by simp
  smul_mem' c f hf := by
    filter_upwards [hf] with g h1
    simp only [smul_eq_mul, map_mul, h1, mul_zero]

theorem mem_ultrafilterVanishingIdeal {f : MvPolynomial Z κ} : f ∈ ultrafilterVanishingIdeal U G ↔ ∀ᶠ g in (U : Filter Γ'), eval (G g) f = 0 :=
  Iff.rfl

instance instIsPrimeUltrafilterVanishingIdeal : (ultrafilterVanishingIdeal U G).IsPrime where
  ne_top' h := by
    have : (1 : MvPolynomial Z κ) ∈ ultrafilterVanishingIdeal U G := h ▸ Submodule.mem_top
    rw [mem_ultrafilterVanishingIdeal] at this
    obtain ⟨g, hg⟩ := this.exists
    simp at hg
  mem_or_mem' {f h} hfh := by
    have : ∀ᶠ g in (U : Filter Γ'), eval (G g) f = 0 ∨ eval (G g) h = 0 := by
      filter_upwards [hfh] with g hg
      rw [map_mul] at hg
      exact mul_eq_zero.mp hg
    exact (Ultrafilter.eventually_or).mp this

theorem aeval_mk_X_ne_zero (z0 : Z) (hz : ∀ F : Finset κ, ∀ᶠ g in (U : Filter Γ'), G g z0 ∉ F)
    (f : Polynomial κ) (hf : f ≠ 0) :
    Polynomial.aeval (Ideal.Quotient.mk (ultrafilterVanishingIdeal U G) (X z0)) f ≠ 0 := by
  classical
  intro h0
  have e0 : Polynomial.aeval (Ideal.Quotient.mk (ultrafilterVanishingIdeal U G) (X z0)) f =
      Ideal.Quotient.mk (ultrafilterVanishingIdeal U G) (Polynomial.aeval (X z0 : MvPolynomial Z κ) f) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk κ, Polynomial.aeval_algHom_apply]
  rw [e0] at h0
  have hmem : Polynomial.aeval (X z0 : MvPolynomial Z κ) f ∈ ultrafilterVanishingIdeal U G :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [mem_ultrafilterVanishingIdeal] at hmem
  obtain ⟨g, hg1, hg2⟩ := (hmem.and (hz f.roots.toFinset)).exists
  apply hg2
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
  have e1 : eval (G g) (Polynomial.aeval (X z0 : MvPolynomial Z κ) f) = Polynomial.eval (G g z0) f := by
    have : (MvPolynomial.aeval (G g)) (Polynomial.aeval (X z0 : MvPolynomial Z κ) f) =
        Polynomial.aeval (G g z0) f := by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rw [← Polynomial.coe_aeval_eq_eval, ← this]
    rfl
  rw [← e1]
  exact hg1
end

section
variable {κ L : Type u} [Field κ] [Field L] [Algebra κ L] {Z : Type} {ι : Type u}
  (eL : Module.Basis ι κ L)

noncomputable def coordPolynomial (H : MvPolynomial Z L) (b : ι) : MvPolynomial Z κ :=
  ∑ β ∈ H.support, monomial β (eL.repr (H.coeff β) b)

theorem coeff_coordPolynomial (H : MvPolynomial Z L) (b : ι) (β : Z →₀ ℕ) :
    (coordPolynomial eL H b).coeff β = eL.repr (H.coeff β) b := by
  classical
  simp only [coordPolynomial, coeff_sum, coeff_monomial]
  by_cases hβ : β ∈ H.support
  · rw [Finset.sum_eq_single β (fun b' _ hb => if_neg hb) (fun h => absurd hβ h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b' hb' => if_neg (fun h : b' = β => hβ (h ▸ hb'))),
      MvPolynomial.notMem_support_iff.mp hβ, map_zero, Finsupp.zero_apply]

open Classical in
noncomputable def coordSupport (H : MvPolynomial Z L) : Finset ι :=
  H.support.biUnion fun β => (eL.repr (H.coeff β)).support

theorem eq_sum_C_mul_map_coordPolynomial (H : MvPolynomial Z L) :
    H = ∑ b ∈ coordSupport eL H, C (eL b) * map (algebraMap κ L) (coordPolynomial eL H b) := by
  classical
  ext β
  simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_coordPolynomial]
  by_cases hβ : β ∈ H.support
  · conv_lhs => rw [← eL.linearCombination_repr (H.coeff β)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_subset (Finset.subset_biUnion_of_mem (fun β => (eL.repr (H.coeff β)).support) hβ)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Algebra.smul_def, mul_comm]
    · intro b _ hb
      rw [Finsupp.notMem_support_iff.mp hb, zero_smul]
  · rw [MvPolynomial.notMem_support_iff.mp hβ]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_zero, Finsupp.zero_apply, map_zero, mul_zero]

theorem eval₂_eq_sum_coordPolynomial (T : Type u) [CommRing T] (ψ : L →+* T) (v : Z → T) (H : MvPolynomial Z L) :
    eval₂ ψ v H = ∑ b ∈ coordSupport eL H, ψ (eL b) * eval₂ (ψ.comp (algebraMap κ L)) v (coordPolynomial eL H b) := by
  conv_lhs => rw [eq_sum_C_mul_map_coordPolynomial eL H]
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_map]

include eL in
theorem eval₂_eq_zero_of_eventually_eval_eq_zero {T : Type u} [CommRing T] {Γ' : Type u} (U : Ultrafilter Γ') (G : Γ' → Z → κ)
    (θ : (MvPolynomial Z κ ⧸ ultrafilterVanishingIdeal U G) →+* T) (ψ : L →+* T)
    (hθψ : ∀ c, θ (Ideal.Quotient.mk _ (C c)) = ψ (algebraMap κ L c))
    (H : MvPolynomial Z L) (hH : ∀ᶠ g in (U : Filter Γ'), eval (fun z => algebraMap κ L (G g z)) H = 0) :
    eval₂ ψ (fun z => θ (Ideal.Quotient.mk _ (X z))) H = 0 := by
  classical
  have hc : ∀ b ∈ coordSupport eL H, coordPolynomial eL H b ∈ ultrafilterVanishingIdeal U G := by
    intro b hb
    rw [mem_ultrafilterVanishingIdeal]
    filter_upwards [hH] with g hg
    have e := eval₂_eq_sum_coordPolynomial eL L (RingHom.id L) (fun z => algebraMap κ L (G g z)) H
    have hr : (eval₂Hom ((RingHom.id L).comp (algebraMap κ L)) (fun z => algebraMap κ L (G g z)) :
        MvPolynomial Z κ →+* L) = (algebraMap κ L).comp (eval (G g)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro z; simp
    have e2 : ∑ b ∈ coordSupport eL H, eval (G g) (coordPolynomial eL H b) • eL b = 0 := by
      rw [← hg]
      show _ = eval₂ (RingHom.id L) _ H
      rw [e]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := congrArg (fun φ => φ (coordPolynomial eL H b)) hr
      simp only [coe_eval₂Hom, RingHom.coe_comp, Function.comp_apply] at this
      rw [this, Algebra.smul_def, mul_comm, RingHom.id_apply]
    exact linearIndependent_iff'.mp eL.linearIndependent _ _ e2 b hb
  rw [eval₂_eq_sum_coordPolynomial eL T ψ _ H]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hring : (eval₂Hom (ψ.comp (algebraMap κ L)) (fun z => θ (Ideal.Quotient.mk _ (X z))) :
      MvPolynomial Z κ →+* T) = θ.comp (Ideal.Quotient.mk _) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [hθψ]
    · intro z; simp
  have := congrArg (fun φ => φ (coordPolynomial eL H b)) hring
  simp only [coe_eval₂Hom, RingHom.coe_comp, Function.comp_apply] at this
  rw [this, Ideal.Quotient.eq_zero_iff_mem.mpr (hc b hb), map_zero, mul_zero]
end

end Desingularization.PowerSeriesHomomorphisms.GaussNormExtension
