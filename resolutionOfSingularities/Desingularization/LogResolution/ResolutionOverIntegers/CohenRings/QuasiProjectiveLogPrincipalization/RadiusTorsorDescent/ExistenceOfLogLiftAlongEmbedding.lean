import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LogLiftZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LogLiftAlongEmbedding
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogLiftAlongEmbedding

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem one_mem_ideal_of_zariskiChart_of_le_one {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} (hp : p ≤ 1)
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {R : Subalgebra Λ K} (hR : R ∈ spec c.A) :
    (1 : K) ∈ π R := by
  have hsub : ∀ x : c.S, x = 0 := by
    intro x
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hp with rfl | rfl
    · exact c.C.fpair.1 (by simp only [Nat.cast_zero, zero_smul])
    · have hH := c.C.fpair.2.1.toIsHausdorff
      refine hH.haus x fun n => SModEq.sub_mem.2 ?_
      rw [Nat.cast_one, Ideal.span_singleton_one, Ideal.top_pow, Submodule.top_smul]
      exact Submodule.mem_top
  have hq : ∀ z : c.S ⧸ Ideal.span {c.C.definingEquation p}, z = 0 := fun z => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hsub y, map_zero]
  have h1 : (1 : c.A) ∈ (Ideal.span {∏ i, c.xA i ^ c.C.α i}) ^ 1 :=
    (c.fch.modπ 1).2 1 ⟨0, by rw [hq (c.fch.ι 1), hq (Ideal.Quotient.mk _ _)]⟩
  rw [pow_one] at h1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
  rw [c.pi R hR]
  refine mem_spanIn_singleton_iff.2 ⟨(b : K), le_of_mem_spec hR b.2, ?_⟩
  have := congrArg (fun z : c.A => (z : K)) hb
  simpa using this.symm

theorem exists_zariskiChart_logLift_refinement_of_prime_or_le_one (Λ : Type u) [CommRing Λ] (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] (ι : K →ₐ[Λ] K') (j j' : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F' : EquivariantBoundaryVariety Λ K' j')
    (p : ℕ) (hp : p.Prime ∨ p ≤ 1) (U : PointSpace Λ K) (U' : PointSpace Λ K')
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U')
    (R : Subalgebra Λ K) (R' : Subalgebra Λ K')
    (hR : R ∈ spec c.A) (hR' : R' ∈ spec c'.A) (hdom : Dominates (R'.comap ι) R) (hAR' : ∀ a ∈ c.A, ι a ∈ R')
    (h1 : (1 : K') ∉ pullback F'.X F'.π R') (hπeq : pullback F'.X F'.π R' = spanIn R' (ι '' pullback F.X F.π R))
    (hmono : ∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K'), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ι ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K') ^ a l) * w) :
    ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C)
      (Lr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C), R' ∈ spec c''.A ∧
      (∀ a ∈ c.A, ι a ∈ c''.A) ∧ (∀ (a : K) (ha : a ∈ c.A) (ha' : ι a ∈ c''.A) (s : c.S),
        Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ → Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨_, ha'⟩) ∧
      c'.A ≤ c''.A ∧ c'.n = c''.n ∧ ∀ (a : K') (ha : a ∈ c'.A) (ha' : a ∈ c''.A) (s : c'.S),
        Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ → Ideal.Quotient.mk _ (Lr.Φ s) = c''.fch.ι ⟨a, ha'⟩ := by
  rcases hp with hp | hp
  · have := Fact.mk hp
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AffineChartMonomials.exists_zariskiChart_logLift_of_embedding Λ K K' ι j j' F F' p U U' c c' R R' hR hR' hdom hAR' h1
      hπeq hmono
  · exfalso
    apply h1
    rw [hπeq]
    exact Submodule.subset_span ⟨1, one_mem_ideal_of_zariskiChart_of_le_one hp c hR, map_one ι⟩

theorem exists_zariskiChart_logLift_of_prime_or_le_one (Λ : Type u) [CommRing Λ] (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] (ι : K →ₐ[Λ] K') (j j' : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F' : EquivariantBoundaryVariety Λ K' j')
    (p : ℕ) (hp : p.Prime ∨ p ≤ 1) (U : PointSpace Λ K) (U' : PointSpace Λ K')
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U')
    (R : Subalgebra Λ K) (R' : Subalgebra Λ K')
    (hR : R ∈ spec c.A) (hR' : R' ∈ spec c'.A) (hdom : Dominates (R'.comap ι) R) (hAR' : ∀ a ∈ c.A, ι a ∈ R')
    (h1 : (1 : K') ∉ pullback F'.X F'.π R') (hπeq : pullback F'.X F'.π R' = spanIn R' (ι '' pullback F.X F.π R))
    (hmono : ∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K'), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ι ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K') ^ a l) * w) :
    ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C), R' ∈ spec c''.A ∧
      (∀ a ∈ c.A, ι a ∈ c''.A) ∧
      ∀ (a : K) (ha : a ∈ c.A) (ha'' : ι a ∈ c''.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨ι a, ha''⟩ := by
  obtain ⟨c'', L, -, hspec, hmem, hphi, -⟩ :=
    exists_zariskiChart_logLift_refinement_of_prime_or_le_one Λ K K' ι j j' F F' p hp U U' c c' R R' hR hR' hdom hAR' h1 hπeq hmono
  exact ⟨c'', L, hspec, hmem, hphi⟩

theorem exists_zariskiChart_logLift_of_prime (Λ : Type u) [CommRing Λ] (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] (ι : K →ₐ[Λ] K') (j j' : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F' : EquivariantBoundaryVariety Λ K' j')
    (p : ℕ) [hpF : Fact p.Prime] (U : PointSpace Λ K) (U' : PointSpace Λ K')
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U')
    (R : Subalgebra Λ K) (R' : Subalgebra Λ K')
    (hR : R ∈ spec c.A) (hR' : R' ∈ spec c'.A) (hdom : Dominates (R'.comap ι) R) (hAR' : ∀ a ∈ c.A, ι a ∈ R')
    (h1 : (1 : K') ∉ pullback F'.X F'.π R') (hπeq : pullback F'.X F'.π R' = spanIn R' (ι '' pullback F.X F.π R))
    (hmono : ∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K'), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ι ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K') ^ a l) * w) :
    ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C), R' ∈ spec c''.A ∧
      (∀ a ∈ c.A, ι a ∈ c''.A) ∧
      ∀ (a : K) (ha : a ∈ c.A) (ha'' : ι a ∈ c''.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨ι a, ha''⟩ :=
  exists_zariskiChart_logLift_of_prime_or_le_one Λ K K' ι j j' F F' p (Or.inl hpF.out) U U' c c' R R' hR hR' hdom hAR' h1 hπeq hmono

theorem logLiftAlongEmbeddingExists (Λ : Type u) [CommRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogLiftAlongEmbeddingExists Λ := by
  intro K K' _ _ _ _ _ _ ι j j' F F' p _ U U' c c' R R' hR hR' hdom hAR' h1 hπeq hmono
  exact exists_zariskiChart_logLift_of_prime Λ K K' ι j j' F F' p U U' c c' R R' hR hR' hdom hAR' h1 hπeq hmono

theorem logLiftAlongEmbeddingWithRefinementExists (Λ : Type u) [CommRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogLiftAlongEmbeddingWithRefinementExists Λ := by
  intro K K' _ _ _ _ _ _ ι j j' F F' p hp U U' c c' R R' hR hR' hdom hAR' h1 hπeq hmono
  exact exists_zariskiChart_logLift_refinement_of_prime_or_le_one Λ K K' ι j j' F F' p (Or.inl hp.out) U U' c c' R R' hR hR' hdom hAR' h1 hπeq hmono

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogLiftAlongEmbedding
