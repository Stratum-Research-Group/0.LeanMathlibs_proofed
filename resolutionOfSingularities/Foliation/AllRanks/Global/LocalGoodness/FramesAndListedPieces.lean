import Foliation.AllRanks.Global.LocalGoodness.KummerChartGenerators

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def IsAdaptedToKummerRoots (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (Vy : Model k K) {r' : ℕ} (n : Fin r' → E) (m : ℕ) : Prop :=
  (∀ R ∈ Vy, ∀ i, n i ∈ kummerNormalization K (Statement.mapToExtension K R) n m) ∧
  (∀ R ∈ Vy, ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K R) n m), M.IsMaximal →
    ∃ _ : IsRegularLocalRing (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M),
      ∃ nb : {i : Fin r' // (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M} → Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M,
        (∀ i, (nb i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧ IsFreeStronglyGoodAt K F (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M) nb) ∧
  (∀ R ∈ Vy, ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K R) n m), M.IsMaximal →
    ((∃ i, (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M) ↔ (1 : K) ∉ pullback X π R)) ∧
  (∀ i, ∀ R₁ ∈ Vy, ∀ R₂ ∈ Vy, ∀ P₁ : Ideal (kummerNormalization K (Statement.mapToExtension K R₁) n m), ∀ P₂ : Ideal (kummerNormalization K (Statement.mapToExtension K R₂) n m),
    P₁.IsPrime → P₂.IsPrime → P₁.height = 1 → P₂.height = 1 →
    (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R₁) n m) P₁ → (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R₂) n m) P₂ →
    ∃ σ : E ≃ₐ[K] E, (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R₁) n m) P₁).map ((σ : E →ₐ[K] E).restrictScalars k) =
      Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R₂) n m) P₂)

structure FrameData (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) where
  model : Model k K
  isNormalizedBlowupModel : IsNormalizedBlowupModel X π model
  isNormalVariety : IsNormalVariety model
  ξ : Subalgebra k K
  hξ : ξ ∈ model
  numEquations : ℕ
  equations : Fin numEquations → K
  rootDegree : ℕ
  roots : Fin numEquations → E
  fπ : K
  hfπ : pullback X π ξ = spanIn ξ {fπ}
  isStronglyVeryGood_atCenter : IsStronglyVeryGood K F (Statement.mapToExtension K ξ) (fun i => ((equations i : K) : E)) roots rootDegree (fπ : E)
  Vξ : Model k K
  isOpenIn_adaptedNbhd : IsOpenSubspace Vξ model
  mem_adaptedNbhd : ξ ∈ Vξ
  adapted : IsAdaptedToKummerRoots K F X π Vξ roots rootDegree
  adaptedNbhd_eq_of_numEquations_eq_zero : numEquations = 0 → Vξ = {R | R ∈ model ∧ (1 : K) ∈ pullback X π R}

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

namespace FrameData

variable (ff : FrameData K F X π)

def Y : Model k K := {R | R ∈ ff.model ∧ R ≤ ff.ξ}

def residualLocus : Model k K := {R | R ∈ ff.Y ∧ R ∉ ff.Vξ}

def β : IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R' ∈ ff.model, R ≤ R' → R' ≤ ff.ξ → R' ∉ ff.Vξ → f ∈ nonUnits R'}

def IsOverResidualLocus (R : Subalgebra k K) : Prop := (1 : K) ∉ pullback ff.model ff.β R

def IsFrameOpenIn (W' V : Model k K) : Prop :=
  (ff.residualLocus.Nonempty → IsFrameBlowupModel ff.model ff.β W' ∧ IsOpenSubspace V W' ∧ ∀ R ∈ V, ¬ ff.IsOverResidualLocus R → R ∈ ff.Vξ) ∧
  (ff.residualLocus = ∅ → W' = ff.model ∧ IsOpenSubspace V ff.Vξ)

def IsFrameOpen (V : Model k K) : Prop := ∃ W', ff.IsFrameOpenIn W' V

end FrameData

def IsCartierOn (V : Model k K) (D : IdealSheaf k K) : Prop :=
  ∀ R ∈ V, ∃ A : Subalgebra k K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧
    ∃ h : K, h ≠ 0 ∧ ∀ R' ∈ spec A, D R' = spanIn R' {h}

def principalDivisor (g : K) : IdealSheaf k K := fun R => spanIn R {g}

def divisorAdd (D D' : IdealSheaf k K) : IdealSheaf k K := fun R => spanIn R {z | ∃ x ∈ D R, ∃ y ∈ D' R, z = x * y}

def divisorNsmul (D : IdealSheaf k K) : ℕ → IdealSheaf k K
  | 0 => fun R => spanIn R {1}
  | C + 1 => divisorAdd (divisorNsmul D C) D

def IsDivisorZeroAt (D : IdealSheaf k K) (R : Subalgebra k K) : Prop := D R = spanIn R {1}

structure DivisorList (k K : Type u) [Field k] [Field K] [Algebra k K] where
  length : ℕ
  divisor : Fin length → IdealSheaf k K
  order : Fin length → ℕ

namespace DivisorList

def empty : DivisorList k K := ⟨0, Fin.elim0, Fin.elim0⟩

def concat (La La' : DivisorList k K) : DivisorList k K := ⟨La.length + La'.length, Fin.append La.divisor La'.divisor, Fin.append La.order La'.order⟩

def pullback (V : Model k K) (La : DivisorList k K) : DivisorList k K := ⟨La.length, fun a => Desingularization.LogRegularModels.pullback V (La.divisor a), La.order⟩

def LeOn (V : Model k K) (La La' : DivisorList k K) : Prop :=
  ∀ a, ∃ b, (∀ R ∈ V, La'.divisor b R = La.divisor a R) ∧ La.order a ∣ La'.order b

def IsEffective (V : Model k K) (La : DivisorList k K) : Prop := ∀ a, ∀ R ∈ V, La.divisor a R ⊆ (R : Set K)

end DivisorList

def IsFrameList (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) : Prop :=
  ff.IsFrameOpen V ∧ ∀ a, IsCartierOn V (La.divisor a) ∧ (∀ R ∈ V, ¬ ff.IsOverResidualLocus R → IsDivisorZeroAt (La.divisor a) R) ∧ 1 ≤ La.order a

def IsTrivializedAffine (V : Model k K) (La : DivisorList k K) (A : Subalgebra k K) (h : Fin La.length → K) : Prop :=
  IsAffineChart A ∧ spec A ⊆ V ∧ ∀ a, h a ≠ 0 ∧ ∀ R ∈ spec A, La.divisor a R = spanIn R {h a}

def frameKummerField (ff : FrameData K F X π) (La : DivisorList k K) (h : Fin La.length → K) : IntermediateField k E :=
  KummerCharts.kummerField K (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order

def frameKummerChart (ff : FrameData K F X π) (A : Subalgebra k K) (La : DivisorList k K) (h : Fin La.length → K) :
    Subalgebra k E :=
  KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order

theorem frameKummerField_eq_sup (ff : FrameData K F X π) (La : DivisorList k K) (h : Fin La.length → K) :
    frameKummerField ff La h = K ⊔ IntermediateField.adjoin k
      ({x : E | ∃ i, x ^ ff.rootDegree = ((ff.equations i : K) : E)} ∪ {x : E | ∃ a, x ^ (La.order a) = ((h a : K) : E)}) :=
  KummerCharts.kummerField_eq_sup_adjoin K _ _ _ _

theorem piGens_subset_frameKummerChart (ff : FrameData K F X π) (A : Subalgebra k K) (La : DivisorList k K)
    (h : Fin La.length → K) : piGens K X π A ⊆ frameKummerChart ff A La h :=
  fun _ hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A) (piGens_subset K X π A hx)

def IsListedPiece (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) : Prop :=
  IsFrameList ff V La ∧ ∀ A h, IsTrivializedAffine V La A h → InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La h) (piGens K X π A)

def IsListedStructure (ff : FrameData K F X π) (Kc : Set (AnalyticFrameLocus ff.model ff.β)) (W' V : Model k K) (La : DivisorList k K) :
    Prop :=
  ff.residualLocus.Nonempty ∧ IsFrameBlowupModel ff.model ff.β W' ∧ ff.IsFrameOpenIn W' V ∧ IsListedPiece ff V La ∧
    tube ff.model ff.β V ∈ nhdsSet Kc

def ListDominatesAt (V : Model k K) (La La' : DivisorList k K) (y : Subalgebra k K) : Prop :=
  ∃ A : Subalgebra k K, y ∈ spec A ∧ ∃ h : Fin La.length → K, ∃ h' : Fin La'.length → K,
    IsTrivializedAffine V La A h ∧ IsTrivializedAffine V La' A h' ∧
    ∀ a, ∃ M : ℕ, 1 ≤ M ∧ ∃ c : Fin La'.length → ℤ,
      (∀ R ∈ spec A, spanIn R {h a ^ M} = spanIn R {∏ b, h' b ^ c b}) ∧
      ∀ b, ((La.order a * M : ℕ) : ℤ) ∣ c b * (La'.order b : ℤ)

end Foliation.AllRanks.Global.LocalGoodness
