import Desingularization.LogResolution.UniformizationStates.TriangularFrames
import Desingularization.LogResolution.UniformizationStates.TangentModels
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.ThickLocalUniformization

section
variable {E : Type u} [NormedField E] {m M1 : ℕ}

noncomputable def frameCoordXY (l : Fin m) : MvPowerSeries (Fin m ⊕ Fin M1) E := if (l : ℕ) = 0 then 1 else X (Sum.inl l)

noncomputable def frameCoord {H : Type u} [NormedField H] (l : Fin m) : MvPowerSeries (Fin m) H := if (l : ℕ) = 0 then 1 else X l

noncomputable def generatorSeries (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) :
    Fin m ⊕ Fin M1 → MvPowerSeries (Fin m ⊕ Fin M1) E :=
  Sum.elim (fun l => ∑ l', C (M⁻¹ l l') * frameCoordXY l')
    (fun r => X (Sum.inr r) + ∑ l, C (a r l) * ∑ l', C (M⁻¹ l l') * frameCoordXY l')

noncomputable def setYZero (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : MvPowerSeries (Fin m) E :=
  fun I => f (Finsupp.mapDomain Sum.inl I)

def MemWeightedTate (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : Prop :=
  ∀ δ : ℝ, 0 < δ → {I : Fin m ⊕ Fin M1 →₀ ℕ | δ ≤ ‖f I‖ * R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
    ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i)}.Finite

end

variable (p : ℕ)

structure FFiniteGroundFrame (E : Type u) [NormedField E] [IsUltrametricDist E] (κ : Type u) [Field κ] where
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
  alT_ss : ∀ b, alT (ss b) = generatorSeries M a (ssIdx b)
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
  alT_in : ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε → ε < 1 → ρ * R < 1 → ∀ c, MemWeightedTate R ε (alT c)
  M00 : M ⟨0, m_pos⟩ ⟨0, m_pos⟩ = 1

namespace FFiniteGroundFrame
variable {p} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] (F : FFiniteGroundFrame p E κ)

noncomputable def relationSeries (i : Fin F.nf) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E :=
  MvPolynomial.eval₂ F.alT (generatorSeries F.M F.a) (F.f i)

noncomputable def relationSeriesAtYZero (i : Fin F.nf) : MvPowerSeries (Fin F.m) E := setYZero (F.relationSeries i)

noncomputable def ringPBasisSeries (b : Fin F.mτ) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E :=
  MvPolynomial.eval₂ F.alT (generatorSeries F.M F.a) (F.Tpol b)

def MemRelationIdealAtYZero (G : MvPowerSeries (Fin F.m) E) : Prop :=
  ∃ (q : Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : MvPowerSeries (Fin F.m) E), (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) ∧
    Desingularization.NonarchimedeanAnalysis.IsRestricted q0 ∧ G = ∑ i, q i * F.relationSeriesAtYZero i + q0 * (X ⟨0, F.m_pos⟩ - 1)

def ReducedIdealCharacterization : Prop :=
  ∀ Gb, Gb ∈ F.Ibar ↔ Gb.totalDegree ≤ F.dg ∧ ∃ G : MvPowerSeries (Fin F.m) E, CoeffNormLeOne G ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧ F.MemRelationIdealAtYZero G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb

noncomputable def residueNorm {H : Type u} [NormedField H] (T : E →+* H) (g : MvPowerSeries (Fin F.m) H) : ℝ :=
  ⨅ q : {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2},
    Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q.1.1 i * MvPowerSeries.map T (F.relationSeriesAtYZero i) + q.1.2 * (X ⟨0, F.m_pos⟩ - 1))

def PreservesResidueOrthonormality {H : Type u} [NormedField H] (T : E →+* H) : Prop :=
  ∀ (s : ℕ) (c : Fin s → MvPowerSeries (Fin F.m) E), (∀ r, CoeffNormLeOne (c r) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted (c r)) →
    (∀ b : Fin s → E, ∀ r, ‖b r‖ ≤ F.residueNorm (RingHom.id E) (∑ r', C (b r') * c r')) →
    ∀ b : Fin s → H, ∀ r, ‖b r‖ ≤ F.residueNorm T (∑ r', C (b r') * MvPowerSeries.map T (c r'))

def IsLinkedOnGround {H : Type u} [NormedField H] (T₁ T₂ : E →+* H) : Prop :=
  (∀ i, T₁ (F.al (F.s0 i)) = T₂ (F.al (F.s0 i))) ∧ ∃ r : ℝ, r < 1 ∧ ∀ c, ‖T₁ (F.al c) - T₂ (F.al c)‖ ≤ r

def FrameMatrixStable (e : ℕ) : Prop :=
  ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ x ∈ F.P, T₁ x = T₂ x) → (∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) → F.IsLinkedOnGround T₁ T₂ → 0 ≤ μ →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

end FFiniteGroundFrame

end Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames
