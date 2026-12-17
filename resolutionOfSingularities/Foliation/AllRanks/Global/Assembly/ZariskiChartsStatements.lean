import Foliation.AllRanks.Global.Assembly.StrengthenedChartStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.AllRanks.Global.Assembly

def HasZariskiOrbifoldChartModel (k K : Type u) [Field k] [Field K] [Algebra k K] (F : Submodule K (Derivation k K K))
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

def ZariskiOrbifoldChartsExistRadical : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K]
    (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasZariskiOrbifoldChartModel k K F AX π

def ZariskiOrbifoldChartsExistRadicalInAlgClosed : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasZariskiOrbifoldChartModel k K F AX π

theorem hasFaithfulAbelianOrbifoldChartModel_of_hasZariskiOrbifoldChartModel {k K : Type u} [Field k] [Field K] [Algebra k K] {F : Submodule K (Derivation k K K)}
    {sX : ℕ} {AX : Fin sX → Subalgebra k K} {π : IdealSheaf k K} (h : HasZariskiOrbifoldChartModel k K F AX π) :
    HasFaithfulAbelianOrbifoldChartModel k K F AX π := by
  obtain ⟨s2, A2, hC, hD, hI, ι, hι, j, B, i1, i2, i3, G, i4, i5, i6, i7, ψ, hE, -, hk, hR, hB⟩ := h
  exact ⟨s2, A2, hC, hD, hI, ι, hι, j, B, i1, i2, i3, G, i4, i5, i6, i7, ψ, hE, hk, hR, hB⟩


end Foliation.AllRanks.Global.Assembly
