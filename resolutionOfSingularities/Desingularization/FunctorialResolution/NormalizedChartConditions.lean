import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def normalizedChartIdeal (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Ideal (Q.Chart h₁ h₂) :=
  Ideal.span {Q.chartParameter h₁ h₂} * (chartFittingIdeal k Q h₁ h₂ 0 ⊔
    ⨆ D : ℕ, (Submodule.annihilator (chartFittingIdeal k Q h₁ h₂ D) ⊓ chartFittingIdeal k Q h₁ h₂ (D + 1)))

def diagonalFractionSet (Q : BigradedData A K) (c c' : A) : Set K :=
  {z | ∃ (j : ℕ) (x : K), x ∈ Q.piece (j, j) ∧ z = x * Ring.inverse (algebraMap A K (c * c')) ^ j}

def normalizedChartSet (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) : Set K :=
  {z | ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)), z = x * Ring.inverse (algebraMap A K (c * c')) ^ j ∧
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∈
      normalizedChartIdeal k Q hc hc'}

def GeneratorSpansMatchChartSets (k : Type u) [Field k] [Algebra k A] (𝔠 : Ideal A) (Q : BigradedData A K) {ι : Type*} (X : ι → Subalgebra A K)
    (nn : ι → Set K) : Prop :=
  ∀ i (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)),
    c ∈ 𝔠 → c' ∈ 𝔠 * Q.baseIdeal → c * c' ∈ nonZeroDivisors A →
    Submodule.span (Algebra.adjoin A ((X i : Set K) ∪ diagonalFractionSet Q c c')) (nn i) =
      Submodule.span (Algebra.adjoin A ((X i : Set K) ∪ diagonalFractionSet Q c c')) (normalizedChartSet k Q c c' hc hc')

end

noncomputable section

def PointLiesOver {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {κ : Type u} [Field κ]
    (P : Q.FibrePoint (HahnRing κ)) {X : Subalgebra A K} (P₀ : X →+* HahnRing κ) : Prop :=
  (∀ (f : X) (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν), (f : K) * xb = xa →
    P.eval (Q.generator hb) ≠ 0 → P.eval (Q.generator ha) = P₀ f * P.eval (Q.generator hb)) ∧
  ∀ f : X, ∃ (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν), (f : K) * xb = xa ∧ P.eval (Q.generator hb) ≠ 0

def GeneratorNormsMatchSections {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) {ι' : Type*} (X' : ι' → Subalgebra A K) (JG : ι' → Set K) : Prop :=
  ∀ i (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (P₀ : X' i →+* HahnRing κ),
    S.IsGoodPoint P t → PointLiesOver P P₀ →
    ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
      sSup ((fun f : X' i => hahnNorm (P₀ f)) '' {f | (f : K) ∈ JG i}) =
        setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d

def GeneratorIdealsIntegrallyClosed {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {ι' : Type*} (X' : ι' → Subalgebra A K)
    (JG : ι' → Set K) : Prop :=
  ∀ i, Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {f : X' i | (f : K) ∈ JG i}) = (Ideal.span {f : X' i | (f : K) ∈ JG i} : Set (X' i))

end

end Desingularization.FunctorialResolution
