import Foliation.AllRanks.Global.Assembly.ZariskiChartsStatements
import Foliation.AllRanks.Global.Assembly.ChartGlueStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.AllRanks.Global.Assembly

def HasZariskiOrbifoldChartModelWithEtaleOverlaps (k K : Type u) [Field k] [Field K] [Algebra k K] (F : Submodule K (Derivation k K K))
    {sX : ℕ} (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K) : Prop :=
  ∃ (s2 : ℕ) (A2 : Fin s2 → Subalgebra k K),
    IsCompleteModel k A2 ∧ ModelDominates k A2 AX ∧ IsIsoOffVanishingLocus π A2 AX ∧
    ∃ (ι : Type u) (_ : Finite ι) (j : ι → Fin s2) (B : ι → Type u) (_ : ∀ i, CommRing (B i))
      (_ : ∀ i, IsDomain (B i)) (_ : ∀ i, Algebra k (B i)) (G : ι → Type u) (_ : ∀ i, CommGroup (G i))
      (_ : ∀ i, Finite (G i)) (_ : ∀ i, MulSemiringAction (G i) (B i)) (_ : ∀ i, SMulCommClass (G i) k (B i))
      (ψ : ∀ i, A2 (j i) →+* FixedPoints.subring (B i) (G i)),
      (∀ i, (ψ i).Etale) ∧

      (∀ i, Function.Bijective (ψ i)) ∧
      (∀ i (c : k), ((ψ i (algebraMap k (A2 (j i)) c) : FixedPoints.subring (B i) (G i)) : B i) =
        algebraMap k (B i) c) ∧
      (∀ R : Subalgebra k K, IsLocalRingOfModel k A2 R →
        ∃ i, ∃ Q : Ideal (FixedPoints.subring (B i) (G i)), Q.IsPrime ∧
          (R : Set K) = localizationSet k (A2 (j i)) (Q.comap (ψ i))) ∧

      (∀ (i i' : ι) (p : Ideal (B i)) (p' : Ideal (B i')), p.IsPrime → p'.IsPrime →
        localizationSet k (A2 (j i)) ((p.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ i)) =
          localizationSet k (A2 (j i')) ((p'.comap (FixedPoints.subring (B i') (G i')).subtype).comap (ψ i')) →
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (a : B i →ₐ[k] C) (a' : B i' →ₐ[k] C) (m : Ideal C),
          Algebra.FiniteType k C ∧ a.toRingHom.Etale ∧ a'.toRingHom.Etale ∧
          m.IsPrime ∧ m.comap a = p ∧ m.comap a' = p' ∧
          ∃ (Om : Type u) (_ : Field Om) (ρ : K →+* Om) (γ : C →+* Om), Function.Injective γ ∧
            (∀ z : A2 (j i), γ (a ((ψ i z : FixedPoints.subring (B i) (G i)) : B i)) = ρ (z : K)) ∧
            (∀ z : A2 (j i'), γ (a' ((ψ i' z : FixedPoints.subring (B i') (G i')) : B i')) = ρ (z : K))) ∧
      ∀ i, Algebra.Smooth k (B i) ∧ Algebra.FiniteType k (B i) ∧
        letI := specFunctionFieldAlgebra (B i)
        letI := specFunctionFieldKAlgebra k (B i)
        ∃ (κ : K →+* (Spec (.of (B i))).functionField) (r : ℕ) (x : Fin r → B i),
          (∀ a : A2 (j i), κ (a : K) =
            algebraMap (B i) (Spec (.of (B i))).functionField
              ((ψ i a : FixedPoints.subring (B i) (G i)) : B i)) ∧

          (∀ q : Ideal (B i), q.IsPrime →
            ((∃ R₀ : Subalgebra k K, IsLocalRingOfModel k AX R₀ ∧ (1 : K) ∉ π R₀ ∧
                RingDominates (R₀ : Set K)
                  (localizationSet k (A2 (j i)) ((q.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ i)))) ↔
              ∃ l, x l ∈ q)) ∧

          (∀ p : Ideal (B i), p.IsMaximal → IsSncAt x p) ∧

          (∀ (g : G i) (l : Fin r) (p : Ideal (B i)), p.IsMaximal → x l ∈ p → g • x l ∈ p →
             ∃ s ∉ p, s * (g • x l) ∈ Ideal.span {x l}) ∧

          (∀ (g : G i) (l : Fin r), Ideal.span {g • x l} = Ideal.span {x l}) ∧

          (∀ (g : G i) (p : Ideal (B i)), p.IsMaximal → (∀ l, x l ∉ p) → (∀ b ∈ p, g • b ∈ p) →
             ∀ b : B i, g • b = b) ∧

          (∀ g : G i, (∀ b : B i, g • b = b) → g = 1) ∧

          Nonempty (Module.Basis (Fin (Module.finrank K F)) (B i) (logFoliationOnChart κ F x)) ∧
          ∀ (p : Ideal (B i)) [p.IsMaximal], IsStronglyGood (localizeDerivationModule (logFoliationOnChart κ F x) p)

def ZariskiOrbifoldChartsExistRadicalWithEtaleOverlaps : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K]
    (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasZariskiOrbifoldChartModelWithEtaleOverlaps k K F AX π

def ZariskiOrbifoldChartsExistRadicalInAlgClosedWithEtaleOverlaps : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasZariskiOrbifoldChartModelWithEtaleOverlaps k K F AX π

theorem hasZariskiOrbifoldChartModel_of_hasZariskiOrbifoldChartModelWithEtaleOverlaps {k K : Type u} [Field k] [Field K] [Algebra k K] {F : Submodule K (Derivation k K K)}
    {sX : ℕ} {AX : Fin sX → Subalgebra k K} {π : IdealSheaf k K} (h : HasZariskiOrbifoldChartModelWithEtaleOverlaps k K F AX π) :
    HasZariskiOrbifoldChartModel k K F AX π := by
  obtain ⟨s2, A2, hc, hdom, hiso, ι, hι, j, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4, ψ, het, hb, hk, hcov, -, hch⟩ := h
  exact ⟨s2, A2, hc, hdom, hiso, ι, hι, j, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4, ψ, het, hb, hk, hcov, hch⟩

def OverlapCommonEtaleChart : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K), CompleteSmoothModelHypotheses K F AX π → IsCompleteModel k A1 → ModelDominates k A1 AX →
  ∀ (A : Subalgebra k K) (f : K) (L : IntermediateField k E), IsGoodKummerChart K F AX π A1 A f L →
  ∀ (A' : Subalgebra k K) (f' : K) (L' : IntermediateField k E), IsGoodKummerChart K F AX π A1 A' f' L' →
    KummerChartsCompatible K A L A' L' →
  ∀ (hD : (integralClosureInField K A L).FG) (hf : ((f : K) : E) ∈ integralClosureInField K A L)
    (hD' : (integralClosureInField K A' L').FG) (hf' : ((f' : K) : E) ∈ integralClosureInField K A' L'),
  ∀ (Bq : Subalgebra k E), integralClosureInField K A L ≤ Bq → Bq ≤ L.toSubalgebra →
    (∀ z ∈ L, ∃ a ∈ Bq, ∃ b ∈ Bq, b ≠ 0 ∧ z = a / b) → Bq.FG → Algebra.Smooth k Bq → IsAutomorphismStable K Bq →
    (∀ O, Curves.GaloisCharts.IsLocalRingOfPiece k Bq O → O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A L) hD ⟨_, hf⟩) →
  ∀ (Bq' : Subalgebra k E), integralClosureInField K A' L' ≤ Bq' → Bq' ≤ L'.toSubalgebra →
    (∀ z ∈ L', ∃ a ∈ Bq', ∃ b ∈ Bq', b ≠ 0 ∧ z = a / b) → Bq'.FG → Algebra.Smooth k Bq' → IsAutomorphismStable K Bq' →
    (∀ O, Curves.GaloisCharts.IsLocalRingOfPiece k Bq' O → O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩) →
  ∀ (p : Ideal Bq) (p' : Ideal Bq'), p.IsPrime → p'.IsPrime →
  ∀ O O' : Subalgebra k E, (O : Set E) = localizationSet k Bq p → (O' : Set E) = localizationSet k Bq' p' → interSubfield K O = interSubfield K O' →
  ∃ (C : Subalgebra k E) (τ : E ≃ₐ[K] E) (a : Bq →ₐ[k] C) (a' : Bq' →ₐ[k] C),
    C.FG ∧ (∀ b, ((a b : C) : E) = (b : E)) ∧ (∀ b, ((a' b : C) : E) = τ (b : E)) ∧
    a.toRingHom.Etale ∧ a'.toRingHom.Etale ∧
    ∃ m : Ideal C, m.IsPrime ∧ m.comap a = p ∧ m.comap a' = p'


end Foliation.AllRanks.Global.Assembly
