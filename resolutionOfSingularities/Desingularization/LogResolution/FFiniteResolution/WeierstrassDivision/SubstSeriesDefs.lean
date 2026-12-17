import Mathlib

universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

variable {Ω : Type u} [NontriviallyNormedField Ω]

def IsCoefficientField (F₁ : Subfield Ω) : Prop :=
  (∀ x ∈ F₁, x ≠ 0 → ‖x‖ = 1) ∧ ∀ y : Ω, ‖y‖ ≤ 1 → ∃ c ∈ F₁, ‖y - c‖ < 1

noncomputable def substPoint (F₁ : Subfield Ω) {k a : ℕ} (y : Fin k → Ω) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) :
    MvPowerSeries (Fin a) Ω :=
  fun m => ∑' n : Fin k →₀ ℕ,
    ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * ∏ i, y i ^ n i

noncomputable def mapCoeffField (F₁ : Subfield Ω) {a : ℕ} : MvPowerSeries (Fin a) F₁ →+* MvPowerSeries (Fin a) Ω :=
  MvPowerSeries.map F₁.subtype

def MemIntegralSubstSeries (F₁ : Subfield Ω) {a : ℕ} (f : MvPowerSeries (Fin a) Ω) : Prop :=
  ∃ (k : ℕ) (y : Fin k → Ω) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁), (∀ i, ‖y i‖ < 1) ∧ f = substPoint F₁ y G

def MemSubstSeries (F₁ : Subfield Ω) {a : ℕ} (f : MvPowerSeries (Fin a) Ω) : Prop :=
  ∃ (c : Ω) (g : MvPowerSeries (Fin a) Ω), MemIntegralSubstSeries F₁ g ∧ f = c • g

def SubstSeriesIsSubring (F₁ : Subfield Ω) : Prop :=
  ∀ a : ℕ, (MemIntegralSubstSeries F₁ (1 : MvPowerSeries (Fin a) Ω) ∧ MemIntegralSubstSeries F₁ (0 : MvPowerSeries (Fin a) Ω) ∧
    (∀ f g : MvPowerSeries (Fin a) Ω, MemIntegralSubstSeries F₁ f → MemIntegralSubstSeries F₁ g → MemIntegralSubstSeries F₁ (f + g) ∧ MemIntegralSubstSeries F₁ (f * g)) ∧
    ∀ f : MvPowerSeries (Fin a) Ω, MemIntegralSubstSeries F₁ f → MemIntegralSubstSeries F₁ (-f)) ∧
   (MemSubstSeries F₁ (1 : MvPowerSeries (Fin a) Ω) ∧ MemSubstSeries F₁ (0 : MvPowerSeries (Fin a) Ω) ∧
    (∀ f g : MvPowerSeries (Fin a) Ω, MemSubstSeries F₁ f → MemSubstSeries F₁ g → MemSubstSeries F₁ (f + g) ∧ MemSubstSeries F₁ (f * g)) ∧
    ∀ f : MvPowerSeries (Fin a) Ω, MemSubstSeries F₁ f → MemSubstSeries F₁ (-f))

def substSeries (F₁ : Subfield Ω) (hS : SubstSeriesIsSubring F₁) (a : ℕ) : Subring (MvPowerSeries (Fin a) Ω) where
  carrier := {f | MemSubstSeries F₁ f}
  one_mem' := (hS a).2.1
  zero_mem' := (hS a).2.2.1
  add_mem' := fun hf hg => ((hS a).2.2.2.1 _ _ hf hg).1
  mul_mem' := fun hf hg => ((hS a).2.2.2.1 _ _ hf hg).2
  neg_mem' := fun hf => (hS a).2.2.2.2 _ hf

def OpenUnitPolydisc (a : ℕ) : Set (Fin a → Ω) := {z | ∀ i, ‖z i‖ < 1}

noncomputable def eval {a : ℕ} (f : MvPowerSeries (Fin a) Ω) (z : Fin a → Ω) : Ω :=
  ∑' m : Fin a →₀ ℕ, MvPowerSeries.coeff m f * ∏ i, z i ^ m i

def zeroLocus {a : ℕ} (I : Set (MvPowerSeries (Fin a) Ω)) : Set (Fin a → Ω) := {z | z ∈ OpenUnitPolydisc a ∧ ∀ f ∈ I, eval f z = 0}

def IsIsolatedZero {a : ℕ} (I : Set (MvPowerSeries (Fin a) Ω)) (z : Fin a → Ω) : Prop :=
  z ∈ zeroLocus I ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z' ∈ zeroLocus I, (∀ i, ‖z' i - z i‖ < δ) → z' = z

def linearForm {a : ℕ} (c : Fin a → Ω) (z : Fin a → Ω) : Ω := ∑ i, c i * z i

def IsRegularInLastVar {K : Type u} [Field K] {a : ℕ} (g : MvPowerSeries (Fin (a + 1)) K) (D : ℕ) : Prop :=
  MvPowerSeries.coeff (Finsupp.single (Fin.last a) D) g ≠ 0 ∧
    ∀ j < D, MvPowerSeries.coeff (Finsupp.single (Fin.last a) j) g = 0

def ReducesTo (F₁ : Subfield Ω) {a : ℕ} (f : MvPowerSeries (Fin a) Ω) (H : MvPowerSeries (Fin a) F₁) : Prop :=
  ∀ m, ‖MvPowerSeries.coeff m f - MvPowerSeries.coeff m (mapCoeffField F₁ H)‖ < 1

def DegreeLtInLastVar {a : ℕ} (r : MvPowerSeries (Fin (a + 1)) Ω) (D : ℕ) : Prop :=
  ∀ m : Fin (a + 1) →₀ ℕ, D ≤ m (Fin.last a) → MvPowerSeries.coeff m r = 0

noncomputable def linearSubst {a : ℕ} (A : Matrix (Fin a) (Fin a) Ω) :
    MvPowerSeries (Fin a) Ω →ₐ[Ω] MvPowerSeries (Fin a) Ω :=
  MvPowerSeries.substAlgHom (a := fun i => ∑ j, MvPowerSeries.C (A i j) * MvPowerSeries.X j)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp)

noncomputable def embedFirstVars {d a : ℕ} (h : d ≤ a) : MvPowerSeries (Fin d) Ω →ₐ[Ω] MvPowerSeries (Fin a) Ω :=
  MvPowerSeries.substAlgHom (a := fun i => MvPowerSeries.X (Fin.castLE h i))
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp)

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
