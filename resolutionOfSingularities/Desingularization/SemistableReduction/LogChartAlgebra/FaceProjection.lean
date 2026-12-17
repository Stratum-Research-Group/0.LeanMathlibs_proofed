import Desingularization.SemistableReduction.LogChartAlgebra.TensorPrimeComap
import Desingularization.SemistableReduction.LogChartAlgebra.FacePrimeIdeals
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open scoped TensorProduct
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FacePrimes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}
variable {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
variable (hL : LinearIndependent k (FaceProjection.monomialFamily e Q y W)) {F : AddSubmonoid (Fin r → ℤ)}

theorem faceProjection_mem_span {x : K} (hx : x ∈ Submodule.span k (Set.range (FaceProjection.monomialFamily e Q y W))) :
    FaceProjection.faceProjection hL F x ∈ Submodule.span k (Set.range (FaceProjection.monomialFamily e Q y W)) := by
  induction hx using Submodule.span_induction with
  | mem x hm =>
    obtain ⟨t, rfl⟩ := hm
    rcases FaceProjection.faceProjection_monomialFamily_eq_or hL F t with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact Submodule.subset_span ⟨t, rfl⟩
    · rw [h]; exact zero_mem _
  | zero => rw [FaceProjection.faceProjection_zero]; exact zero_mem _
  | add x z hx hz ihx ihz => rw [FaceProjection.faceProjection_add hL F hx hz]; exact add_mem ihx ihz
  | smul a x hx ih => rw [FaceProjection.faceProjection_smul hL F a hx]; exact Submodule.smul_mem _ a ih

theorem faceProjection_faceProjection {x : K} (hx : x ∈ Submodule.span k (Set.range (FaceProjection.monomialFamily e Q y W))) :
    FaceProjection.faceProjection hL F (FaceProjection.faceProjection hL F x) = FaceProjection.faceProjection hL F x := by
  induction hx using Submodule.span_induction with
  | mem x hm =>
    obtain ⟨t, rfl⟩ := hm
    rcases FaceProjection.faceProjection_monomialFamily_eq_or hL F t with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, h]
    · rw [h, FaceProjection.faceProjection_zero]
  | zero => rw [FaceProjection.faceProjection_zero, FaceProjection.faceProjection_zero]
  | add x z hx hz ihx ihz =>
    rw [FaceProjection.faceProjection_add hL F hx hz, FaceProjection.faceProjection_add hL F (faceProjection_mem_span hL hx) (faceProjection_mem_span hL hz), ihx, ihz]
  | smul a x hx ih =>
    rw [FaceProjection.faceProjection_smul hL F a hx, FaceProjection.faceProjection_smul hL F a (faceProjection_mem_span hL hx), ih]

variable (hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F)
include hFQ hface

theorem faceProjectionRingHom_mem_monomialSubalgebra (x : monomialSubalgebra (k := k) e Q y W) : FaceProjection.faceProjectionRingHom hL hFQ hface x ∈ monomialSubalgebra (k := k) e Q y W := by
  have := faceProjection_mem_span hL (F := F) (FaceProjection.mem_span_monomialFamily_of_mem k e Q y W x.2)
  rw [FaceProjection.span_monomialFamily_eq_toSubmodule] at this; exact this

noncomputable def faceProjectionEndo : monomialSubalgebra (k := k) e Q y W →+* monomialSubalgebra (k := k) e Q y W :=
  (FaceProjection.faceProjectionRingHom hL hFQ hface).codRestrict (monomialSubalgebra (k := k) e Q y W) (faceProjectionRingHom_mem_monomialSubalgebra hL hFQ hface)

theorem coe_faceProjectionEndo (x : monomialSubalgebra (k := k) e Q y W) : (faceProjectionEndo hL hFQ hface x : K) = FaceProjection.faceProjectionRingHom hL hFQ hface x := rfl

theorem faceProjectionEndo_sub_mem_ker (x : monomialSubalgebra (k := k) e Q y W) : faceProjectionEndo hL hFQ hface x - x ∈ RingHom.ker (FaceProjection.faceProjectionRingHom hL hFQ hface) := by
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact faceProjection_faceProjection hL (FaceProjection.mem_span_monomialFamily_of_mem k e Q y W x.2)
end

section
variable {P A : Type*} [CommRing P] [CommRing A] [Algebra P A] [Algebra.Etale P A]

theorem eq_of_le_of_comap_eq (pF : Ideal P) [pF.IsPrime] (q₀ p₁ p₂ : Ideal A) [q₀.IsPrime] [p₁.IsPrime] [p₂.IsPrime]
    (h₁ : p₁ ≤ q₀) (h₂ : p₂ ≤ q₀) (h₁' : p₁.comap (algebraMap P A) = pF) (h₂' : p₂.comap (algebraMap P A) = pF)
    (hN : ∀ x : FractionRing (P ⧸ pF), IsIntegral (P ⧸ pF) x → ∃ s : P, algebraMap P A s ∉ q₀ ∧ ∃ d : P,
      algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) (Ideal.Quotient.mk pF s) * x =
        algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) (Ideal.Quotient.mk pF d)) :
    p₁ = p₂ := by
  classical
  let φ : A →ₐ[P] (P ⧸ pF) ⊗[P] A := Algebra.TensorProduct.includeRight
  let φr : A →+* (P ⧸ pF) ⊗[P] A := φ.toRingHom
  have hφrs : Function.Surjective φr := Algebra.TensorProduct.includeRight_surjective A (by
    intro z; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z; exact ⟨p, rfl⟩)
  have hker : ∀ p : Ideal A, p.IsPrime → pF ≤ p.comap (algebraMap P A) → RingHom.ker φr ≤ p := by
    intro p hp hle x hx
    let f : (P ⧸ pF) →ₐ[P] A ⧸ p := Ideal.Quotient.liftₐ _ (Algebra.ofId P (A ⧸ p)) (fun a ha => by
      rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply P A (A ⧸ p), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hle ha)
    let χ := Algebra.TensorProduct.lift f (Ideal.Quotient.mkₐ P p) (fun _ _ => Commute.all _ _)
    have h0 : χ (φ x) = 0 := by rw [show φ x = 0 from RingHom.mem_ker.1 hx, map_zero]
    have h1 : χ (φ x) = Ideal.Quotient.mk p x := by
      show χ (1 ⊗ₜ x) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    rw [h1, Ideal.Quotient.eq_zero_iff_mem] at h0; exact h0
  have hprime : ∀ p : Ideal A, p.IsPrime → pF ≤ p.comap (algebraMap P A) →
      (p.map φr).IsPrime ∧ (p.map φr).comap φr = p := by
    intro p hp hle
    have hk := hker p hp hle
    refine ⟨Ideal.map_isPrime_of_surjective hφrs hk, ?_⟩
    refine le_antisymm (fun x hx => ?_) (Ideal.le_comap_map (f := φr))
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ hφrs] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have hzk : z - x ∈ RingHom.ker φr := by rw [RingHom.mem_ker, map_sub, hzx, sub_self]
    have := p.sub_mem hz (hk hzk)
    rwa [sub_sub_cancel] at this
  have ha₁ := hprime p₁ ‹_› h₁'.ge
  have ha₂ := hprime p₂ ‹_› h₂'.ge
  have hq := hprime q₀ ‹_› (h₁'.ge.trans (Ideal.comap_mono h₁))
  have := ha₁.1; have := ha₂.1; have := hq.1
  have halg : ∀ p : P, algebraMap (P ⧸ pF) ((P ⧸ pF) ⊗[P] A) (Ideal.Quotient.mk _ p) = φr (algebraMap P A p) := by
    intro p
    show _ = φ _
    rw [AlgHom.commutes, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hbot : ∀ p : Ideal A, p.comap (algebraMap P A) = pF →
      (p.map φr).comap φr = p → (p.map φr).comap (algebraMap (P ⧸ pF) ((P ⧸ pF) ⊗[P] A)) = ⊥ := by
    intro p hp hpp
    ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.mem_comap, halg, ← Ideal.mem_comap, hpp, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hp]
    rfl
  have hN' : ∀ x : FractionRing (P ⧸ pF), IsIntegral (P ⧸ pF) x → ∃ s : P ⧸ pF,
      algebraMap (P ⧸ pF) ((P ⧸ pF) ⊗[P] A) s ∉ q₀.map φr ∧
      ∃ d : P ⧸ pF, algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) s * x = algebraMap (P ⧸ pF) _ d := by
    intro x hx
    obtain ⟨s, hs, d, hd⟩ := hN x hx
    refine ⟨Ideal.Quotient.mk pF s, ?_, Ideal.Quotient.mk pF d, hd⟩
    rw [halg, ← Ideal.mem_comap, hq.2]; exact hs
  have := eq_of_le_of_comap_eq_bot (D := P ⧸ pF) (B := (P ⧸ pF) ⊗[P] A) (q₀.map φr) (p₁.map φr) (p₂.map φr)
    (Ideal.map_mono h₁) (Ideal.map_mono h₂) (hbot p₁ h₁' ha₁.2) (hbot p₂ h₂' ha₂.2) hN'
  rw [← ha₁.2, ← ha₂.2, this]
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FacePrimes
