import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvalAtUniqueness
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isEvalAt_unique (V : PerfectCompleteValuation p O) {π : IdealSheaf k K}
    {U : PointSpace k K} (c : ZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) {l : ℕ}
    (vb : Fin l → O) (v : Fin l → K') (q : PolydiscPoint p O c.n l) (ξ : WittVector p O)
    (e e' : laurentSubalgebra (k := k) c v →+* UntiltField V ξ) (he : IsEvalAt V c J vb v q ξ e) (he' : IsEvalAt V c J vb v q ξ e') :
    e = e' := by
  have hup : ∀ a, toExtensionField (K' := K') c a ∈ laurentSubalgebra (k := k) c v := fun a => by
    unfold laurentSubalgebra; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  have hA : ∀ a : c.A, e ⟨_, hup a⟩ = e' ⟨_, hup a⟩ := fun a => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
    exact (he.1 a s hs _).trans (he'.1 a s hs _).symm
  have hv : ∀ i, v i ∈ laurentSubalgebra (k := k) c v := fun i => by
    unfold laurentSubalgebra; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hinv : ∀ x : laurentSubalgebra (k := k) c v, ∀ hy : (x : K')⁻¹ ∈ laurentSubalgebra (k := k) c v, e x = e' x →
      e ⟨_, hy⟩ = e' ⟨_, hy⟩ := by
    intro x hy hx
    by_cases h0 : (x : K') = 0
    · have : (⟨_, hy⟩ : laurentSubalgebra (k := k) c v) = 0 := Subtype.ext (by simp [h0])
      rw [this, map_zero, map_zero]
    · exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.map_eq_map_of_mul_eq_one e e'
        (Subtype.ext (by simp [mul_inv_cancel₀ h0]) : x * ⟨_, hy⟩ = 1) hx
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, rfl⟩ | h) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hA a
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact hinv ⟨_, hup _⟩ _ (hA _)
    · exact (he.2 i _).trans (he'.2 i _).symm
    · exact hinv ⟨_, hv i⟩ _ ((he.2 i (hv i)).trans (he'.2 i (hv i)).symm)
  | algebraMap r =>
    have h1 : algebraMap k (laurentSubalgebra (k := k) c v) r = ⟨_, hup (algebraMap k c.A r)⟩ :=
      Subtype.ext (by simp only [toExtensionField]; exact IsScalarTower.algebraMap_apply k K K' r)
    show e (algebraMap k (laurentSubalgebra (k := k) c v) r) = e' (algebraMap k (laurentSubalgebra (k := k) c v) r)
    rw [h1]; exact hA _
  | add x y hx hy ihx ihy =>
    show e (⟨x, hx⟩ + ⟨y, hy⟩) = e' (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    show e (⟨x, hx⟩ * ⟨y, hy⟩) = e' (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
