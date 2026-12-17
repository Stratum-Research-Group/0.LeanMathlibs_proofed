import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorData
import Desingularization.LogResolution.UniformizationStates.TriangularFrames
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
variable {E : Type u} [NormedField E] {m M1 : ℕ}

noncomputable def frameCoordInl (l : Fin m) : MvPowerSeries (Fin m ⊕ Fin M1) E := if (l : ℕ) = 0 then 1 else X (Sum.inl l)

noncomputable def frameCoord {H : Type u} [NormedField H] (l : Fin m) : MvPowerSeries (Fin m) H := if (l : ℕ) = 0 then 1 else X l

noncomputable def frameLinearForms (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) :
    Fin m ⊕ Fin M1 → MvPowerSeries (Fin m ⊕ Fin M1) E :=
  Sum.elim (fun l => ∑ l', C (M⁻¹ l l') * frameCoordInl l')
    (fun r => X (Sum.inr r) + ∑ l, C (a r l) * ∑ l', C (M⁻¹ l l') * frameCoordInl l')

noncomputable def restrictYZero (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : MvPowerSeries (Fin m) E :=
  fun I => f (Finsupp.mapDomain Sum.inl I)

noncomputable def evalSubst {σ τ : Type} {H : Type u} [NormedField H] (G : MvPowerSeries σ H) (z : σ → MvPowerSeries τ H) :
    MvPowerSeries τ H :=
  fun J => ∑' I : σ →₀ ℕ, G I * (∏ i ∈ I.support, z i ^ I i) J

noncomputable def weightedGaussNorm (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : ℝ :=
  ⨆ I : Fin m ⊕ Fin M1 →₀ ℕ, ‖f I‖ * R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
    ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i)

def IsWeightedRestricted (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : Prop :=
  ∀ δ : ℝ, 0 < δ → {I : Fin m ⊕ Fin M1 →₀ ℕ | δ ≤ ‖f I‖ * R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
    ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i)}.Finite

end

variable (p : ℕ)

structure FrobeniusFiniteFrame (E : Type u) [NormedField E] [IsUltrametricDist E] (κ : Type u) [Field κ] where
  P : Subfield E
  perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x
  onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P, ‖x‖ = ρ
  j : ℕ
  u : Fin j → E
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u
  m : ℕ
  M : Matrix (Fin m) (Fin m) E
  diag : ∀ a, M a a ∈ P ∧ M a a ≠ 0
  tri : ∀ a l, a < l → M a l = 0
  e0 : ℕ
  e'' : ℕ
  s0 : Fin e0 → κ
  ss : Fin e'' → κ
  pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)
  al : κ →+* E
  al_le : ∀ c, ‖al c‖ ≤ 1
  ρ : ℝ
  ρ_lt : ρ < 1
  M1 : ℕ
  a : Matrix (Fin M1) (Fin m) E
  m_pos : 0 < m
  nt : ℕ
  tIdx : Fin nt → Fin M1
  t_row : ∀ i (l : Fin m), (l : ℕ) ≠ 0 → a (tIdx i) l = 0
  s0_t : ∀ i, ∃ i', al (s0 i) = a (tIdx i') ⟨0, m_pos⟩
  ssIdx : Fin e'' → Fin m ⊕ Fin M1
  alT : κ →+* MvPowerSeries (Fin m ⊕ Fin M1) E
  alT_s0 : ∀ i, alT (s0 i) = C (al (s0 i))
  alT_ss : ∀ b, alT (ss b) = frameLinearForms M a (ssIdx b)
  alT_le : ∀ c I, ‖alT c I‖ ≤ 1
  alT_cong : ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε → ε < 1 → ρ * R < 1 → ∃ r : ℝ, r < 1 ∧ ∀ c (I : Fin m ⊕ Fin M1 →₀ ℕ),
    ‖coeff I (alT c - C (al c))‖ * R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
      ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ r
  nf : ℕ
  f : Fin nf → MvPolynomial (Fin m ⊕ Fin M1) κ
  mτ : ℕ
  Tpol : Fin mτ → MvPolynomial (Fin m ⊕ Fin M1) κ
  pbA : ∀ P : MvPolynomial (Fin m ⊕ Fin M1) κ, ∃ c : (Fin nt → Fin p) → (Fin mτ → Fin p) → MvPolynomial (Fin m ⊕ Fin M1) κ,
    P - ∑ I, ∑ J, (∏ i, MvPolynomial.X (Sum.inr (tIdx i)) ^ (I i : ℕ)) * (∏ b, Tpol b ^ (J b : ℕ)) * c I J ^ p ∈
      Ideal.span (Set.range f)
  dg : ℕ
  Ibar : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E))
  alT_in : ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε → ε < 1 → ρ * R < 1 → ∀ c, IsWeightedRestricted R ε (alT c)
  M00 : M ⟨0, m_pos⟩ ⟨0, m_pos⟩ = 1

namespace FrobeniusFiniteFrame
variable {p} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p E κ)

noncomputable def relationSeries (i : Fin F.nf) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E :=
  MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) (F.f i)

noncomputable def relationsAtZero (i : Fin F.nf) : MvPowerSeries (Fin F.m) E := restrictYZero (F.relationSeries i)

noncomputable def extraPBasisSeries (b : Fin F.mτ) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E :=
  MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) (F.Tpol b)

def MemIdealRelationsAtZero (G : MvPowerSeries (Fin F.m) E) : Prop :=
  ∃ q : Fin F.nf → MvPowerSeries (Fin F.m) E, (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) ∧ G = ∑ i, q i * F.relationsAtZero i

def MemRelationIdealWithUnit (R ε : ℝ) (G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) : Prop :=
  ∃ (q : Fin F.nf → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) (q' : Fin F.nt → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E)
    (q0 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E),
    (∀ i, IsWeightedRestricted R ε (q i)) ∧ (∀ i, IsWeightedRestricted R ε (q' i)) ∧ IsWeightedRestricted R ε q0 ∧
    G = ∑ i, q i * F.relationSeries i + ∑ i, q' i * X (Sum.inr (F.tIdx i)) + q0 * (X (Sum.inl ⟨0, F.m_pos⟩) - 1)

def MemIdealRelationsAtZeroWithUnit (G : MvPowerSeries (Fin F.m) E) : Prop :=
  ∃ (q : Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : MvPowerSeries (Fin F.m) E), (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) ∧
    Desingularization.NonarchimedeanAnalysis.IsRestricted q0 ∧ G = ∑ i, q i * F.relationsAtZero i + q0 * (X ⟨0, F.m_pos⟩ - 1)

def MemIdealRelationsAtZeroWithUnitOfRadius (R : ℝ) (G : MvPowerSeries (Fin F.m) E) : Prop :=
  ∃ (q : Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : MvPowerSeries (Fin F.m) E),
    (∀ i, ∀ δ : ℝ, 0 < δ → {I : Fin F.m →₀ ℕ | δ ≤ ‖q i I‖ * R ^ I.degree}.Finite) ∧
    (∀ δ : ℝ, 0 < δ → {I : Fin F.m →₀ ℕ | δ ≤ ‖q0 I‖ * R ^ I.degree}.Finite) ∧
    G = ∑ i, q i * F.relationsAtZero i + q0 * (X ⟨0, F.m_pos⟩ - 1)

def ReducedIdealEq : Prop :=
  ∀ Gb, Gb ∈ F.Ibar ↔ Gb.totalDegree ≤ F.dg ∧ ∃ G : MvPowerSeries (Fin F.m) E, CoeffNormLeOne G ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧ F.MemIdealRelationsAtZero G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb

def ReducedIdealEqWithUnit : Prop :=
  ∀ Gb, Gb ∈ F.Ibar ↔ Gb.totalDegree ≤ F.dg ∧ ∃ G : MvPowerSeries (Fin F.m) E, CoeffNormLeOne G ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧ F.MemIdealRelationsAtZeroWithUnit G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb

noncomputable def residueNorm {H : Type u} [NormedField H] (T : E →+* H) (g : MvPowerSeries (Fin F.m) H) : ℝ :=
  ⨅ q : {q : Fin F.nf → MvPowerSeries (Fin F.m) H // ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)},
    Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q.1 i * MvPowerSeries.map T (F.relationsAtZero i))

noncomputable def residueNormModXZeroSubOne {H : Type u} [NormedField H] (T : E →+* H) (g : MvPowerSeries (Fin F.m) H) : ℝ :=
  ⨅ q : {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2},
    Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q.1.1 i * MvPowerSeries.map T (F.relationsAtZero i) + q.1.2 * (X ⟨0, F.m_pos⟩ - 1))

def PreservesOrthonormal {H : Type u} [NormedField H] (T : E →+* H) : Prop :=
  ∀ (s : ℕ) (c : Fin s → MvPowerSeries (Fin F.m) E), (∀ r, CoeffNormLeOne (c r) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted (c r)) →
    (∀ b : Fin s → E, ∀ r, ‖b r‖ ≤ F.residueNorm (RingHom.id E) (∑ r', C (b r') * c r')) →
    ∀ b : Fin s → H, ∀ r, ‖b r‖ ≤ F.residueNorm T (∑ r', C (b r') * MvPowerSeries.map T (c r'))

def PreservesOrthonormalWithUnit {H : Type u} [NormedField H] (T : E →+* H) : Prop :=
  ∀ (s : ℕ) (c : Fin s → MvPowerSeries (Fin F.m) E), (∀ r, CoeffNormLeOne (c r) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted (c r)) →
    (∀ b : Fin s → E, ∀ r, ‖b r‖ ≤ F.residueNormModXZeroSubOne (RingHom.id E) (∑ r', C (b r') * c r')) →
    ∀ b : Fin s → H, ∀ r, ‖b r‖ ≤ F.residueNormModXZeroSubOne T (∑ r', C (b r') * MvPowerSeries.map T (c r'))

def AreLinkedOnGround {H : Type u} [NormedField H] (T₁ T₂ : E →+* H) : Prop :=
  (∀ i, T₁ (F.al (F.s0 i)) = T₂ (F.al (F.s0 i))) ∧ ∃ r : ℝ, r < 1 ∧ ∀ c, ‖T₁ (F.al c) - T₂ (F.al c)‖ ≤ r

def WindowEstimate (e : ℕ) : Prop :=
  ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ x ∈ F.P, T₁ x = T₂ x) → (∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) → F.AreLinkedOnGround T₁ T₂ → 0 ≤ μ →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

def WindowEstimateWithoutPerfectAgreement (e : ℕ) : Prop :=
  ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) → F.AreLinkedOnGround T₁ T₂ → 0 ≤ μ →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

end FrobeniusFiniteFrame

noncomputable def evalFrame {E Pf : Type u} [NormedField E] [NormedField Pf] {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf)
    (G : MvPowerSeries (Fin m) E) : Pf := Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι G)

noncomputable def evalAtRing {σ : Type} {H : Type u} [NormedCommRing H] (a : σ → H) (f : MvPowerSeries σ H) : H :=
  ∑' I : σ →₀ ℕ, MvPowerSeries.coeff I f * I.prod fun m e => a m ^ e

def UnitriangularNormLeOneOfDiagonalTwist : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j m : ℕ) (u : Fin j → κ) (J : Set (MvPolynomial (Fin m) κ)),
    Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u → TotalDegreeBounded J → IsWound J →
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E], (∀ ρ : ℝ, 0 ≤ ρ → ∃ x : E, ‖x‖ = ρ ∧
      ∀ e : ℕ, ∃ y, y ^ p ^ e = x) →
  ∀ (φ₁ φ₂ : κ →+* E) (e : ℕ) (b : Fin e → E), (∀ x, x ≠ 0 → ‖φ₁ x‖ = 1 ∧ ‖φ₂ x‖ = 1) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => φ₁ (u s)) b) →
  ∀ (τ Δ : Matrix (Fin m) (Fin m) E), IsLowerUnitriangular τ → (∀ a l, a ≠ l → Δ a l = 0) → (∀ a, ‖Δ a a‖ = 1) →
    (spanMap φ₁ J).map (linearSubst τ).toLinearMap = (spanMap φ₂ J).map (linearSubst Δ⁻¹).toLinearMap →
    ∀ a l, ‖τ a l‖ ≤ 1

def IsFrameValues {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [Field κ] (F : FrobeniusFiniteFrame p E κ)
    (ι : E →+* Pf) (x : Fin F.m → Pf) : Prop :=
  x ⟨0, F.m_pos⟩ = 1 ∧ (∀ l, ‖x l‖ ≤ 1) ∧ ∀ b : Fin F.m → E, ∀ l, ‖b l‖ ≤ ‖∑ l', ι (b l') * x l'‖

def IsPIndependentOverRestrictedValues {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [Field κ] (F : FrobeniusFiniteFrame p E κ)
    (ι : E →+* Pf) (x : Fin F.m → Pf) : Prop :=
  ∀ c : (Fin F.j → Fin p) → (Fin F.mτ → Fin p) → MvPowerSeries (Fin F.m) E, (∀ I J, Desingularization.NonarchimedeanAnalysis.IsRestricted (c I J)) →
    ∑ I, ∑ J, (∏ s, ι (F.u s) ^ (I s : ℕ)) * (∏ b, evalFrame ι x (restrictYZero (F.extraPBasisSeries b)) ^ (J b : ℕ)) * evalFrame ι x (c I J) ^ p = 0 →
      ∀ I J, evalFrame ι x (c I J) = 0

def ExistsPthPowerComponentsModRelationsAndUnit : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] (κ : Type u) [Field κ]
    (F : FrobeniusFiniteFrame p E κ) (R ε : ℝ), 1 ≤ R → 0 < ε → ε < 1 → F.ρ * R < 1 →
    ∃ C₁ : ℝ, ∀ G, IsWeightedRestricted R ε G → ∃ g : (Fin F.j → Fin p) → (Fin F.mτ → Fin p) → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E,
      (∀ I J, IsWeightedRestricted R ε (g I J) ∧ weightedGaussNorm R ε (g I J) ^ p ≤ C₁ * weightedGaussNorm R ε G) ∧
      F.MemRelationIdealWithUnit R ε (G - ∑ I, ∑ J, C (∏ s, F.u s ^ (I s : ℕ)) * (∏ b, F.extraPBasisSeries b ^ (J b : ℕ)) * g I J ^ p)

def ExistsIdempotentPIndepValues : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf)
    (x : Fin F.m → Pf) (R ε : ℝ),
    (∀ y, ‖ι y‖ = ‖y‖) → IsFrameValues p F ι x → 1 ≤ R → 0 < ε → ε < 1 → F.ρ * R < 1 → IsPIndependentOverRestrictedValues p F ι x →
    (∀ i, evalFrame ι x (F.relationsAtZero i) = 0) →
    ∃ e, IsWeightedRestricted R ε e ∧ evalFrame ι x (restrictYZero e) = 1 ∧ ∀ G, IsWeightedRestricted R ε G → evalFrame ι x (restrictYZero G) = 0 → F.MemRelationIdealWithUnit R ε (e * G)

def ExistsTransferRadiusPIndepValues : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf)
    (x : Fin F.m → Pf) (R ε : ℝ),
    (∀ y, ‖ι y‖ = ‖y‖) → IsFrameValues p F ι x → IsPIndependentOverRestrictedValues p F ι x → (∀ i, evalFrame ι x (F.relationsAtZero i) = 0) →
    (∀ G : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → (evalFrame ι x G = 0 ↔ F.MemIdealRelationsAtZeroWithUnit G)) →
    1 < R → 0 < ε → ε < 1 → F.ρ * R < 1 →
    ∃ R' ε₀ : ℝ, 1 < R' ∧ R' ≤ R ∧ 0 < ε₀ ∧ ε₀ ≤ ε ∧
      ∀ (H : Type u) [NormedCommRing H] [IsUltrametricDist H] [CompleteSpace H], ‖(1 : H)‖ ≤ 1 →
        (∀ y : H, ‖y ^ p‖ ≤ ‖y‖ ^ p) → ∀ (T₁ : E →+* H) (z : Fin F.m ⊕ Fin F.M1 → H),
        (∀ y, ‖T₁ y‖ ≤ ‖y‖) → (∀ l, ‖z (Sum.inl l)‖ ≤ R') → (∀ r, ‖z (Sum.inr r)‖ ≤ ε₀) →
        (∀ G, F.MemRelationIdealWithUnit R' ε G → evalAtRing z (MvPowerSeries.map T₁ G) = 0) →
        ∀ G, IsWeightedRestricted R ε G → evalFrame ι x (restrictYZero G) = 0 → evalAtRing z (MvPowerSeries.map T₁ G) = 0

def ResidueNormSubstEqZeroXZeroEqOne : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ)
    (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : E →+* H) (R' ε : ℝ),
    (∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) → (∀ i, T₁ (F.a (F.tIdx i) ⟨0, F.m_pos⟩) = T₂ (F.a (F.tIdx i) ⟨0, F.m_pos⟩)) →
    F.AreLinkedOnGround T₁ T₂ → F.ρ * R' < 1 → ε < 1 →
    let N' := (F.M.map T₁) * (F.M.map T₂)⁻¹
    let zX : Fin F.m → MvPowerSeries (Fin F.m) H := fun l => ∑ l', C (N' l l') * frameCoord l'
    let h2 : Fin F.m → MvPowerSeries (Fin F.m) H := fun l => ∑ l', C ((F.M.map T₂)⁻¹ l l') * frameCoord l'
    let zY : Fin F.M1 → MvPowerSeries (Fin F.m) H := fun r => ∑ l, C (T₂ (F.a r l) - T₁ (F.a r l)) * h2 l
    (∀ l l', ‖N' l l'‖ ≤ R') →
    (∀ r l', ‖∑ l, (T₂ (F.a r l) - T₁ (F.a r l)) * (F.M.map T₂)⁻¹ l l'‖ ≤ ε) →
    ∀ G, F.MemRelationIdealWithUnit R' ε G →
      F.residueNormModXZeroSubOne T₂ (evalSubst (MvPowerSeries.map T₁ G) (Sum.elim zX zY)) = 0

def AnchorsEqOfClosePIndepValues : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf),
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) →
    (∀ y, ‖ι y‖ = ‖y‖) → IsFrameValues p F ι x → IsPIndependentOverRestrictedValues p F ι x → (∀ i, evalFrame ι x (F.relationsAtZero i) = 0) →
    (∀ G : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → (evalFrame ι x G = 0 ↔ F.MemIdealRelationsAtZeroWithUnit G)) →
    ∃ R₁ ε₁ : ℝ, 1 < R₁ ∧ 0 < ε₁ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
      (T₁ T₂ : E →+* H), (∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) →
      (∀ i, T₁ (F.a (F.tIdx i) ⟨0, F.m_pos⟩) = T₂ (F.a (F.tIdx i) ⟨0, F.m_pos⟩)) → F.AreLinkedOnGround T₁ T₂ →
      (∀ l l', ‖((F.M.map T₁) * (F.M.map T₂)⁻¹) l l'‖ ≤ R₁) → (∀ r l, ‖T₁ (F.a r l) - T₂ (F.a r l)‖ ≤ ε₁) →
      ∀ r l, T₁ (F.a r l) = T₂ (F.a r l)

def ExistsLiftOfRelationsXZeroEqOne : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (R : ℝ),
    F.ReducedIdealEqWithUnit → 1 < R → ∀ (a : ℕ) (Gb : Fin a → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)), (∀ s, Gb s ∈ F.Ibar) →
    ∃ (β R'' : ℝ) (G0 : Fin a → MvPolynomial (Fin F.m) E) (G1 : Fin a → MvPowerSeries (Fin F.m) E),
      0 < β ∧ 1 < R'' ∧ R'' ≤ R ∧ ∀ s, (G0 s).totalDegree ≤ F.dg ∧ (∀ I, ‖(G0 s).coeff I‖ ≤ 1) ∧
        Desingularization.NonarchimedeanAnalysis.IsReduction ((G0 s : MvPolynomial (Fin F.m) E) : MvPowerSeries (Fin F.m) E) (Gb s) ∧
        F.MemIdealRelationsAtZeroWithUnitOfRadius R'' ((G0 s : MvPowerSeries (Fin F.m) E) + G1 s) ∧
        (⨆ I : Fin F.m →₀ ℕ, ‖G1 s I‖ * R'' ^ I.degree) ≤ Real.exp (-β)

def OrthonormalXZeroEqOneOfIsometry : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] (κ : Type u) [Field κ]
    (F : FrobeniusFiniteFrame p E κ), Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) →
    ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T

def WindowOfIsWoundCompleteTargets : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ),
    F.ReducedIdealEqWithUnit →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H), (∀ y, ‖T y‖ = ‖y‖) →
      F.PreservesOrthonormalWithUnit T) →
    IsWound F.Ibar → ∀ e, F.WindowEstimate e

def MovingWindowOfIsWoundCompleteTargets : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ),
    F.ReducedIdealEqWithUnit →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H), (∀ y, ‖T y‖ = ‖y‖) →
      F.PreservesOrthonormalWithUnit T) →
    IsWound F.Ibar → ∀ e, F.WindowEstimateWithoutPerfectAgreement e

def closureAdjoinRange {E Pf : Type u} [NormedField E] [NormedField Pf] {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) : Set Pf :=
  closure (Subring.closure (Set.range ι ∪ Set.range x) : Set Pf)

def IsPIndependentOverClosure {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [Field κ] (F : FrobeniusFiniteFrame p E κ)
    (ι : E →+* Pf) (x : Fin F.m → Pf) : Prop :=
  ∀ c : (Fin F.j → Fin p) → (Fin F.mτ → Fin p) → Pf, (∀ I J, c I J ∈ closureAdjoinRange ι x) →
    ∑ I, ∑ J, (∏ s, ι (F.u s) ^ (I s : ℕ)) * (∏ b, evalFrame ι x (restrictYZero (F.extraPBasisSeries b)) ^ (J b : ℕ)) * c I J ^ p = 0 →
      ∀ I J, c I J = 0

theorem evalFrame_mem_closureAdjoinRange {E Pf : Type u} [NormedField E] [NormedField Pf] {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf)
    (G : MvPowerSeries (Fin m) E) : evalFrame ι x G ∈ closureAdjoinRange ι x := by
  unfold evalFrame Desingularization.NonarchimedeanAnalysis.evalTsum closureAdjoinRange
  set S := Subring.closure (Set.range ι ∪ Set.range x) with hS
  have hterm : ∀ I : Fin m →₀ ℕ, coeff I (MvPowerSeries.map ι G) * I.prod (fun l e => x l ^ e) ∈ S := by
    intro I
    refine S.mul_mem ?_ ?_
    · rw [MvPowerSeries.coeff_map]
      exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
    · unfold Finsupp.prod
      exact Subring.prod_mem _ fun l _ => S.pow_mem (Subring.subset_closure (Or.inr ⟨l, rfl⟩)) _
  by_cases hs : Summable (fun I : Fin m →₀ ℕ => coeff I (MvPowerSeries.map ι G) * I.prod (fun l e => x l ^ e))
  · exact mem_closure_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun t => S.sum_mem fun I _ => hterm I)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact subset_closure S.zero_mem

theorem isPIndependentOverRestrictedValues_of_closure {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [Field κ]
    (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (h : IsPIndependentOverClosure p F ι x) : IsPIndependentOverRestrictedValues p F ι x := by
  intro c _ hsum I J
  exact h (fun I J => evalFrame ι x (c I J)) (fun I J => evalFrame_mem_closureAdjoinRange ι x (c I J)) hsum I J

def ExistsIdempotentPIndepClosure : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf)
    (x : Fin F.m → Pf) (R ε : ℝ),
    (∀ y, ‖ι y‖ = ‖y‖) → IsFrameValues p F ι x → 1 ≤ R → 0 < ε → ε < 1 → F.ρ * R < 1 → IsPIndependentOverClosure p F ι x →
    (∀ i, evalFrame ι x (F.relationsAtZero i) = 0) →
    ∃ e, IsWeightedRestricted R ε e ∧ evalFrame ι x (restrictYZero e) = 1 ∧ ∀ G, IsWeightedRestricted R ε G → evalFrame ι x (restrictYZero G) = 0 → F.MemRelationIdealWithUnit R ε (e * G)

theorem existsIdempotentPIndepClosure_of_values (h : ExistsIdempotentPIndepValues.{u} p) : ExistsIdempotentPIndepClosure.{u} p := by
  intro E Pf _ _ _ _ _ _ _ κ _ F ι x R ε hi hv hR hε hε1 hρ hC
  exact h E Pf κ F ι x R ε hi hv hR hε hε1 hρ (isPIndependentOverRestrictedValues_of_closure p F ι x hC)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
