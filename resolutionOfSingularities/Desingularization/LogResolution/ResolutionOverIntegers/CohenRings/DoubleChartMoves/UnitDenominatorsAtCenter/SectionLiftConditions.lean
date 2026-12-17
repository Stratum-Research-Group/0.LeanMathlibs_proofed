import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartGeometry
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def CorrespondenceCalculus (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (g g' : TD.AA) (hb hb' : TD.AAb),
    TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb → TD.residueEquiv (Ideal.Quotient.mk _ g') = Ideal.Quotient.mk _ hb' →
    (hb : TD.Kb) ≠ 0 → (g : TD.Kh) ≠ 0 →
    (∀ x y xb yb, CorrespondModUniformizer TD g hb x xb → CorrespondModUniformizer TD g hb y yb → CorrespondModUniformizer TD g hb (x * y) (xb * yb)) ∧
    (∀ x xb, CorrespondModUniformizer TD g hb x xb → CorrespondModUniformizer TD (g * g') (hb * hb') x xb) ∧
    (∀ x ∈ adjoinInverse TD.AA (g : TD.Kh), ∃ xb ∈ adjoinInverse TD.AAb (hb : TD.Kb), CorrespondModUniformizer TD g hb x xb) ∧
    (∀ x xb xb', CorrespondModUniformizer TD g hb x xb → CorrespondModUniformizer TD g hb x xb' →
      ∃ (n : ℕ) (c : TD.AAb), (xb - xb') * (hb : TD.Kb) ^ n = (∏ i, TD.tiltCoord i ^ TD.α i) * (c : TD.Kb)) ∧
    (∀ k, CorrespondModUniformizer TD g hb (TD.coord k) (TD.tiltCoord k))
end

section
variable {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {π : IdealSheaf Λ KV} {U : PointSpace Λ KV} {p : ℕ} [Fact p.Prime]

def CompatibleEquations (c₁ c₂ : ZariskiChart p π U) (J₁ : Finset (Fin c₁.n)) (J₂ : Finset (Fin c₂.n))
    {r r₁ r₂ : ℕ} (lab₁ : Fin r ≃ ↥J₁ ⊕ Fin r₁) (lab₂ : Fin r ≃ ↥J₂ ⊕ Fin r₂) {W : Type u} [CommRing W]
    (u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W) (u₂ : TorsorAlgebra p c₂.C J₂ r₂ →+* W) : Prop :=
  (∀ s₁ d₁ s₂ d₂, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₂ d₂ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₂ s₂ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ d₁ →
    u₁ (ofChartAlgebra p c₁ J₁ r₁ s₁) * u₂ (ofChartAlgebra p c₂ J₂ r₂ d₂) = u₂ (ofChartAlgebra p c₂ J₂ r₂ s₂) * u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁)) ∧
  ∀ k s₁ d₁, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation c₂ J₂ lab₂ k = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation c₁ J₁ lab₁ k * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ d₁ →
    u₂ (torsorVar p c₂.C J₂ r₂ (lab₂ k)) * u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁) =
      u₁ (torsorVar p c₁.C J₁ r₁ (lab₁ k)) * u₁ (ofChartAlgebra p c₁ J₁ r₁ s₁)

def CompatiblePointClauses (c₁ c₂ : ZariskiChart p π U) (J₁ : Finset (Fin c₁.n)) (J₂ : Finset (Fin c₂.n))
    {r r₁ r₂ : ℕ} (lab₁ : Fin r ≃ ↥J₁ ⊕ Fin r₁) (lab₂ : Fin r ≃ ↥J₂ ⊕ Fin r₂) {W : Type u} [CommRing W]
    (u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W) (u₂ : TorsorAlgebra p c₂.C J₂ r₂ →+* W) : Prop :=
  (∀ s₂, ∃ s₁ d₁, IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁)) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₂ s₂ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ d₁ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ s₁) ∧
  (∀ s₁, ∃ s₂ d₂, IsUnit (u₂ (ofChartAlgebra p c₂ J₂ r₂ d₂)) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₂ d₂ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₂ s₂) ∧
  (∀ k, ∃ s₁ d₁, IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁)) ∧ IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ s₁)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation c₂ J₂ lab₂ k = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation c₁ J₁ lab₁ k * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ d₁) ∧
  ∃ s₁ d₁, IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₂ (∏ i, c₂.xA i ^ c₂.C.α i) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ d₁ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ (∏ i, c₁.xA i ^ c₁.C.α i) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement c₁ s₁
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

def ForallCommonPointLifts (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY)
    (Cl : ∀ (i i' : Fin G.m) (R : Subalgebra kb KY) (hi : G.A i ≤ R),
      ((G.L i).CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}) →
      ((G.L i').CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}) → Prop) : Prop :=
  ∀ i i' (R : Subalgebra kb KY) (hi : G.A i ≤ R) (hi' : G.A i' ≤ R), R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i) →
    R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i') → ¬ IsUnit (⟨G.πA i, hi (G.πA i).2⟩ : R) →
    ∀ (u : (G.L i).CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)})
      (u' : (G.L i').CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hi (G.πA i) (G.sE i) _ u → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hi' (G.πA i') (G.sE i') _ u' → Cl i i' R hi u u'
end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]

def SectionLiftsCompatibleEquations : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ForallGeometricData Vp Λ kb (fun G => ForallCommonPointLifts G (fun i i' _ _ u u' =>
  CompatibleEquations (G.L i).doubleChart.zc (G.L i').doubleChart.zc (G.L i).doubleChart.P.J (G.L i').doubleChart.P.J (G.L i).doubleChart.P.componentLabel (G.L i').doubleChart.P.componentLabel u u'))

def SectionLiftsCompatiblePointClauses : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ForallGeometricData Vp Λ kb (fun G => ForallCommonPointLifts G (fun i i' _ _ u u' =>
  CompatiblePointClauses (G.L i).doubleChart.zc (G.L i').doubleChart.zc (G.L i).doubleChart.P.J (G.L i').doubleChart.P.J (G.L i).doubleChart.P.componentLabel (G.L i').doubleChart.P.componentLabel u u'))

def ExistsFractionOfGaussContent : Prop := ∀ (Λ K Kh : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]
  (ι : K →ₐ[Λ] Kh) (A : Subalgebra Λ K) (ν : Type) (v : ν → Kh) (U : Set ν) (h₀ : Kh) (R : Subalgebra Λ Kh),
  (∀ P : MvPolynomial ν K, MvPolynomial.eval₂ ι.toRingHom v P = 0 → P = 0) →
  h₀ ∈ Algebra.adjoin Λ ((ι '' (A : Set K)) ∪ Set.range v ∪ (fun i => (v i)⁻¹) '' U) → h₀ ≠ 0 →
  R ≤ Algebra.adjoin Λ ((ι '' (A : Set K)) ∪ Set.range v ∪ (fun i => (v i)⁻¹) '' U ∪ {h₀⁻¹}) →
  (ι '' (A : Set K)) ∪ Set.range v ∪ (fun i => (v i)⁻¹) '' U ∪ {h₀⁻¹} ⊆ (R : Set Kh) →
  (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) →
  ∀ (𝔮 : Ideal R), 𝔮.IsPrime → ∀ (x : K) (w : R), w ∉ 𝔮 → ι x * (w : Kh) ∈ R →
  ∃ a ∈ A, ∃ b ∈ A, ∃ hb : ι b ∈ R, (⟨ι b, hb⟩ : R) ∉ 𝔮 ∧ x = a / b

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility
