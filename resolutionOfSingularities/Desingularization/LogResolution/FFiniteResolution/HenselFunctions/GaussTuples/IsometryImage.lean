import Desingularization.LogResolution.ThickLocalUniformization.TwistTaylorSeries
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Henselization.HenselizationOverGround
open MvPolynomial
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω]

theorem map_tsum_of_isometry (g : Ω ≃+* Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) {D : Type*} (f : D → Ω) : g (∑' d, f d) = ∑' d, g (f d) := by
  have c1 : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  have c2 : Continuous g.symm :=
    (AddMonoidHomClass.isometry_of_norm g.symm fun z => by rw [← hg, RingEquiv.apply_symm_apply]).continuous
  exact Function.LeftInverse.map_tsum f c1 c2 g.symm_apply_apply

theorem ringEquiv_image_subset_of_isometry {κ L : Subfield Ω} (g : Ω ≃+* Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hκ : ∀ c ∈ κ, g c = c) (hL : ∀ x ∈ L, g x ∈ L) : g '' sharpClosure κ L ⊆ sharpClosure κ L := by
  classical
  rintro _ ⟨z, ⟨S, y, j, hy, rfl⟩, rfl⟩
  let gL : L →+* L := ((g : Ω →+* Ω).comp L.subtype).codRestrict L (fun x => hL x x.2)
  have hgL : L.subtype.comp gL = (g : Ω →+* Ω).comp L.subtype := by ext x; rfl
  have hc : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  let S' : PowerSeriesSystem κ L := ⟨S.m, S.r, S.n, S.arg, S.φ, fun j => MvPolynomial.map gL (S.G j)⟩
  have hphi : ∀ l, S'.seriesValue (fun i => g (y i)) l = g (S.seriesValue y l) := by
    intro l
    show ∑' d : Fin (S.n l) →₀ ℕ, ((S.φ l d : κ) : Ω) * ∏ i, g (y (S.arg l i)) ^ d i =
      g (∑' d : Fin (S.n l) →₀ ℕ, ((S.φ l d : κ) : Ω) * ∏ i, y (S.arg l i) ^ d i)
    rw [map_tsum_of_isometry g hg]
    refine tsum_congr fun d => ?_
    rw [map_mul, map_prod, hκ _ (S.φ l d).2]
    simp only [map_pow]
  have e1 : (Sum.elim (fun i => g (y i)) (S'.seriesValue fun i => g (y i))) =
      (g : Ω →+* Ω) ∘ Sum.elim y (S.seriesValue y) := by
    funext x
    cases x with
    | inl i => rfl
    | inr l => exact hphi l
  have hev : ∀ P : MvPolynomial (Fin S.m ⊕ Fin S.r) L,
      eval₂ (Subfield.subtype L) (Sum.elim (fun i => g (y i)) (S'.seriesValue fun i => g (y i))) (MvPolynomial.map gL P) =
        g (eval₂ (Subfield.subtype L) (Sum.elim y (S.seriesValue y)) P) := by
    intro P
    rw [MvPolynomial.eval₂_map, hgL, e1, ← MvPolynomial.eval₂_comp_left]
    rfl
  have hjac : S'.jacobian (fun i => g (y i)) = (S.jacobian y).map g := by
    ext a b
    show eval₂ (Subfield.subtype L) (Sum.elim (fun i => g (y i)) (S'.seriesValue fun i => g (y i)))
        (pderiv (Sum.inl b) (MvPolynomial.map gL (S.G a))) +
      ∑ l : Fin S.r, eval₂ (Subfield.subtype L) (Sum.elim (fun i => g (y i)) (S'.seriesValue fun i => g (y i)))
        (pderiv (Sum.inr l) (MvPolynomial.map gL (S.G a))) *
        ∑ i : Fin (S.n l), (if S.arg l i = b then
          ∑' d : Fin (S.n l) →₀ ℕ, (((S.φ l d : κ) : Ω) * (d i : Ω)) *
            ∏ i', g (y (S.arg l i')) ^ ((d - Finsupp.single i 1 : Fin (S.n l) →₀ ℕ) i')
        else 0) = g (S.jacobian y a b)
    simp only [PowerSeriesSystem.jacobian, Matrix.of_apply]
    rw [map_add, map_sum, MvPolynomial.pderiv_map, hev]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, MvPolynomial.pderiv_map, hev, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [map_tsum_of_isometry g hg]
      refine tsum_congr fun d => ?_
      rw [map_mul, map_mul, map_natCast, map_prod, hκ _ (S.φ l d).2]
      simp only [map_pow]
    · rw [map_zero]
  refine ⟨S', fun i => g (y i), j, ⟨fun i => map_mem_closure hc (hy.1 i) (fun x hx => hL x hx),
    fun l i => by rw [hg]; exact hy.2.1 l i, fun i => ?_, ?_⟩, rfl⟩
  · show eval₂ (Subfield.subtype L) (Sum.elim (fun i => g (y i)) (S'.seriesValue fun i => g (y i)))
      (MvPolynomial.map gL (S.G i)) = 0
    rw [hev, hy.2.2.1 i, map_zero]
  · rw [hjac]
    intro h0
    apply hy.2.2.2
    have h1 := RingHom.map_det (g : Ω →+* Ω) (S.jacobian y)
    rw [RingHom.mapMatrix_apply] at h1
    have h2 : (g : Ω →+* Ω) (S.jacobian y).det = 0 := by rw [h1]; exact h0
    exact (map_eq_zero_iff (g : Ω →+* Ω) g.injective).1 h2

end

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem algEquiv_image_subset_of_isometry {κ : Subfield Ω} {w : Valuation Ω NNReal} {M : IntermediateField k Ω} (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hκ : ∀ c ∈ κ, c ∈ M → g c = c) (hM : ∀ f ∈ M, g f ∈ M) :
    g '' henselizationOver κ w M ⊆ henselizationOver κ w M :=
  ringEquiv_image_subset_of_isometry g.toRingEquiv hg (fun c hc => hκ c (Subfield.mem_inf.1 hc).1 (Subfield.mem_inf.1 hc).2)
    (fun x hx => hM x hx)

theorem algEquiv_image_eq_of_isometry {κ : Subfield Ω} {w : Valuation Ω NNReal} {M : IntermediateField k Ω} (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hκ : ∀ c ∈ κ, c ∈ M → g c = c) (hM : ∀ f ∈ M, g f ∈ M)
    (hM' : ∀ f ∈ M, g.symm f ∈ M) : g '' henselizationOver κ w M = henselizationOver κ w M := by
  refine Set.Subset.antisymm (algEquiv_image_subset_of_isometry g hg hκ hM) fun z hz => ?_
  have hgs : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hg, AlgEquiv.apply_symm_apply]
  have hκs : ∀ c ∈ κ, c ∈ M → g.symm c = c := fun c hc hcM => by
    rw [AlgEquiv.symm_apply_eq, hκ c hc hcM]
  exact ⟨g.symm z, algEquiv_image_subset_of_isometry g.symm hgs hκs hM' ⟨z, hz, rfl⟩, by simp⟩

end
end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
