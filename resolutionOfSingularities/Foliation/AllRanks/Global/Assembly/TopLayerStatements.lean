import Mathlib
import Foliation.Statement.AnyRankReduction
import Foliation.Curves.GaloisCharts.StalksAndFunctionFields
import Foliation.Curves.GlobalStep.ModelsAndDeltaDivisor

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

section K

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def foliationTangentSubmodule (F : Submodule K (Derivation k K K)) (R : Subalgebra k K) : Submodule R (Derivation k R R) where
  carrier := {θ | ∃ D ∈ F, ∀ a : R, ((θ a : R) : K) = D (a : K)}
  add_mem' := by
    rintro θ η ⟨D, hD, h⟩ ⟨D', hD', h'⟩
    exact ⟨D + D', F.add_mem hD hD', fun a => by simp [h, h']⟩
  zero_mem' := ⟨0, F.zero_mem, fun a => by simp⟩
  smul_mem' := by
    rintro c θ ⟨D, hD, h⟩
    exact ⟨(c : K) • D, F.smul_mem _ hD, fun a => by simp [h]⟩

def IsFreeStronglyGoodAtSubring (F : Submodule K (Derivation k K K)) (R : Subalgebra k K) : Prop :=
  ∃ _ : IsLocalRing R, Module.Free R (foliationTangentSubmodule F R) ∧ Module.Finite R (foliationTangentSubmodule F R) ∧ IsStronglyGood (foliationTangentSubmodule F R)

def IsIsoOffVanishingLocus (π : IdealSheaf k K) {s2 sX : ℕ} (A2 : Fin s2 → Subalgebra k K) (AX : Fin sX → Subalgebra k K) : Prop :=
  (∀ O : Subalgebra k K, IsLocalRingOfModel k AX O → (1 : K) ∈ π O → IsLocalRingOfModel k A2 O) ∧
    ∀ O' O : Subalgebra k K, IsLocalRingOfModel k A2 O' → IsLocalRingOfModel k AX O → (1 : K) ∈ π O →
      RingDominates (O : Set K) (O' : Set K) → O' = O

end K

def HasAbelianOrbifoldChartModel (k K : Type u) [Field k] [Field K] [Algebra k K] (F : Submodule K (Derivation k K K))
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

          Nonempty (Module.Basis (Fin (Module.finrank K F)) (B i) (logFoliationOnChart κ F x)) ∧
          ∀ (p : Ideal (B i)) [p.IsMaximal], IsStronglyGood (localizeDerivationModule (logFoliationOnChart κ F x) p)

def AbelianOrbifoldChartsExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K]
    (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasAbelianOrbifoldChartModel k K F AX π

def AbelianOrbifoldChartsExistInAlgClosed : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasAbelianOrbifoldChartModel k K F AX π

def AbelianOrbifoldChartsTransport : Prop := AbelianOrbifoldChartsExistInAlgClosed.{u} → AbelianOrbifoldChartsExist.{u}

def FreeStronglyGoodTransferFromStalk : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X],
  letI := functionFieldAlgebra f
  ∀ (F : Submodule X.functionField (Derivation k X.functionField X.functionField)) (x : X),
    IsFreeStronglyGoodStalk f F x → IsFreeStronglyGoodAtSubring F (Curves.GaloisCharts.stalkSubalgebra f x)

def ClosedSetIsVanishingLocus : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k X.functionField), IsCompleteModel k AX →
    (∀ R : Subalgebra k X.functionField,
      IsLocalRingOfModel k AX R ↔ ∃ x : X, (R : Set X.functionField) = Curves.GaloisCharts.stalkImage x) →
  ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
    ∃ π : IdealSheaf k X.functionField, IsCoherentIdeal (spaceOfAffineCharts AX) π ∧
      ∀ x : X, x ∈ Z ↔ (1 : X.functionField) ∉ π (Curves.GaloisCharts.stalkSubalgebra f x)

def ReductionFromOrbifoldCharts : Prop :=
  FreeStronglyGoodTransferFromStalk.{u} → ClosedSetIsVanishingLocus.{u} → AbelianOrbifoldChartsExist.{u} → FoliationReductionAnyRank.{u}

section DegenerateCases

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem foliationTangentSubmodule_bot_apply (R : Subalgebra k K) (θ : Derivation k R R) (h : θ ∈ foliationTangentSubmodule (⊥ : Submodule K (Derivation k K K)) R)
    (a : R) : θ a = 0 := by
  obtain ⟨D, hD, h⟩ := h
  rw [Submodule.mem_bot] at hD
  subst hD
  exact Subtype.ext (by simpa using h a)

theorem isIsoOffVanishingLocus_of_empty {s2 sX : ℕ} (A2 : Fin s2 → Subalgebra k K) (AX : Fin sX → Subalgebra k K) :
    IsIsoOffVanishingLocus (fun _ => (∅ : Set K)) A2 AX :=
  ⟨fun _ _ h => absurd h (Set.notMem_empty _), fun _ _ _ _ h => absurd h (Set.notMem_empty _)⟩

theorem abelianOrbifoldChartsExistInAlgClosed_of_abelianOrbifoldChartsExist (h : AbelianOrbifoldChartsExist.{u}) : AbelianOrbifoldChartsExistInAlgClosed.{u} := by
  intro k E _ _ _ _ _ _ K _ F hF sX AX h1 h2 h3 π h4 h5
  exact h k K F hF sX AX h1 h2 h3 π h4 h5

end DegenerateCases

end Foliation.AllRanks.Global.Assembly
