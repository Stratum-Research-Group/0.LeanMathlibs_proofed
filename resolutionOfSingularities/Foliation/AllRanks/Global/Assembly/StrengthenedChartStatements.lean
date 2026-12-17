import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.AllRanks.Global.Assembly

def HasFaithfulAbelianOrbifoldChartModel (k K : Type u) [Field k] [Field K] [Algebra k K] (F : Submodule K (Derivation k K K))
    {sX : ℕ} (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K) : Prop :=
  ∃ (s2 : ℕ) (A2 : Fin s2 → Subalgebra k K),
    IsCompleteModel k A2 ∧ ModelDominates k A2 AX ∧ IsIsoOffVanishingLocus π A2 AX ∧
    ∃ (ι : Type u) (_ : Finite ι) (j : ι → Fin s2) (B : ι → Type u) (_ : ∀ i, CommRing (B i))
      (_ : ∀ i, IsDomain (B i)) (_ : ∀ i, Algebra k (B i)) (G : ι → Type u) (_ : ∀ i, CommGroup (G i))
      (_ : ∀ i, Finite (G i)) (_ : ∀ i, MulSemiringAction (G i) (B i)) (_ : ∀ i, SMulCommClass (G i) k (B i))
      (ψ : ∀ i, A2 (j i) →+* FixedPoints.subring (B i) (G i)),
      (∀ i, (ψ i).Etale) ∧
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

def FaithfulAbelianOrbifoldChartsExistRadical : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K]
    (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasFaithfulAbelianOrbifoldChartModel k K F AX π

def FaithfulAbelianOrbifoldChartsExistRadicalInAlgClosed : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasFaithfulAbelianOrbifoldChartModel k K F AX π

def KummerPieceIsFaithfulAbelianQuotient : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K L : IntermediateField k E), Algebra.IsAlgebraic K E → K ≤ L → IsKummerRadicalExtension K L → IsAbelianOverSubfield K L →
  ∀ (F : Submodule K (Derivation k K K)),
  ∀ B : Subalgebra k E, B.FG → B ≤ L.toSubalgebra → (∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) →
    IsAutomorphismStable K B →
  ∃ (Γ : Type u) (_ : CommGroup Γ) (_ : Finite Γ) (_ : MulSemiringAction Γ B) (_ : SMulCommClass Γ k B)
    (ψ : interSubfield K B →+* FixedPoints.subring B Γ),
    Function.Bijective ψ ∧
    (∀ a : interSubfield K B, (((ψ a : FixedPoints.subring B Γ) : B) : E) = ((a : K) : E)) ∧
    (∀ g : Γ, ∃ σ : E ≃ₐ[K] E, ∀ b : B, ((g • b : B) : E) = σ (b : E)) ∧
    (∀ g : Γ, (∀ b : B, g • b = b) → g = 1) ∧
    letI := specFunctionFieldAlgebra B
    letI := specFunctionFieldKAlgebra k B
    ∃ κ : K →+* (Spec (.of B)).functionField,
      (∀ a : interSubfield K B, κ (a : K) = algebraMap B (Spec (.of B)).functionField ((ψ a : FixedPoints.subring B Γ) : B)) ∧
      ∀ (r : ℕ) (x : Fin r → B), logFoliationOnChart κ F x = logFoliationOn K F B x

def KummerAutomorphismFixingPointIsTrivial : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E]
    (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K)
    (π : IdealSheaf k K) (A1 : Fin s1 → Subalgebra k K) (A : Subalgebra k K) (f : K) (L : IntermediateField k E),
    IsGoodKummerChart K F AX π A1 A f L →
    (∀ z ∈ L, ∃ a ∈ integralClosureInField K A L, ∃ b ∈ integralClosureInField K A L, b ≠ 0 ∧ z = a / b) →
  ∀ (Bq : Subalgebra k E), integralClosureInField K A L ≤ Bq → Bq ≤ L.toSubalgebra → Bq.FG →
  ∀ (hB : IsAutomorphismStable K Bq) (p : Ideal Bq), p.IsMaximal → (¬ ∃ a ∈ p, (a : E) = ((f : K) : E)) →
  ∀ (σ : E ≃ₐ[K] E), (∀ b : Bq, b ∈ p → (⟨σ b, hB σ b b.2⟩ : Bq) ∈ p) →
    ∀ b ∈ Bq, σ b = b

theorem hasAbelianOrbifoldChartModel_of_hasFaithfulAbelianOrbifoldChartModel {k K : Type u} [Field k] [Field K] [Algebra k K] {F : Submodule K (Derivation k K K)}
    {sX : ℕ} {AX : Fin sX → Subalgebra k K} {π : IdealSheaf k K} (h : HasFaithfulAbelianOrbifoldChartModel k K F AX π) :
    HasAbelianOrbifoldChartModel k K F AX π := by
  obtain ⟨s2, A2, h1, h2, h3, ι, hι, j, B, i1, i2, i3, G, i4, i5, i6, i7, ψ, he, hc, hR, hB⟩ := h
  refine ⟨s2, A2, h1, h2, h3, ι, hι, j, B, i1, i2, i3, G, i4, i5, i6, i7, ψ, he, hc, hR, fun i => ?_⟩
  obtain ⟨hs, hf, κ, r, x, hκ, hT1, hT2, ha, -, -, -, hT4, hSG⟩ := hB i
  exact ⟨hs, hf, κ, r, x, hκ, hT1, hT2, ha, hT4, hSG⟩

end Foliation.AllRanks.Global.Assembly
