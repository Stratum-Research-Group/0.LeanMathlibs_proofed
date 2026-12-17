import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.LogResolution.ContractionFlows.VisibleFlows
open scoped NNReal TensorProduct
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ThickLocalUniformization

section
variable {k : Type u} [Field k] {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)

structure GenericAnchor where
  kst : Type u
  [instField : Field kst]
  e0 : ℕ
  e'' : ℕ
  s0 : Fin e0 → kst
  ss : Fin e'' → kst
  pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)
  al : kst →+* G.E
  al_le : ∀ c, ‖al c‖ ≤ 1
  io : Fin e0 → Fin j
  al_s0 : ∀ i, al (s0 i) = G.ψ (β (io i))
  ρ : ℝ
  ρ_lt : ρ < 1
attribute [instance] GenericAnchor.instField

variable {G β}
variable {H : Type u} [NormedField H]

def IsAnchorLinked (A : GenericAnchor (p := p) G β) (T₁ T₂ : G.E →+* H) : Prop :=
  (∀ i, T₁ (A.al (A.s0 i)) = T₂ (A.al (A.s0 i))) ∧ ∃ r : ℝ, r < 1 ∧ ∀ c, ‖T₂ (A.al c) - T₁ (A.al c)‖ ≤ r

variable (G β)

def IsFramed {m₀ : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) : Prop :=
  (∀ a l, a < l → M a l = 0) ∧ (∀ a, ∃ c : P, c ≠ 0 ∧ M a a = G.ψ (algebraMap P G.O c))

def DistBoundImprovesOfLinked (A : GenericAnchor (p := p) G β) {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) : Prop :=
  ∃ (a : ℕ) (C₀ t₀ : ℝ), 0 < C₀ ∧ 0 < t₀ ∧
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (μ : ℝ),
    Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β T₁ T₂ → IsAnchorLinked A T₁ T₂ → (∀ s, T₁ (b s) = T₂ (b s)) → 0 ≤ μ →
    (∀ T ∈ ({T₁, T₂} : Set (G.E →+* H)), ∀ x : H, ∃! z : (Fin j → Fin (p ^ a)) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ^ a ∧ ∀ I, ‖z I‖ ^ p ^ a ≤ Real.exp μ * ‖x‖) →
    ∀ c : ℝ, c < Real.exp t₀ → Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c → Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ (Real.exp (C₀ * μ))

def RelationCoeffsRigid (A : GenericAnchor (p := p) G β) {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) : Prop :=
  ∃ c₁ ε₁ : ℝ, 1 < c₁ ∧ 0 < ε₁ ∧
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H),
    Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β T₁ T₂ → IsAnchorLinked A T₁ T₂ → Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c₁ → (∀ s, ‖T₁ (b s) - T₂ (b s)‖ ≤ ε₁) →
    ∀ s, T₁ (b s) = T₂ (b s)

def MovingBasisDisplacementLe (A : GenericAnchor (p := p) G β) {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (c : ℝ),
    Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β T₁ T₂ → (∀ s, T₁ (b s) = T₂ (b s)) → Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c →
    ∀ b', ‖T₁ (A.al (A.ss b')) - T₂ (A.al (A.ss b'))‖ ≤ A.ρ * c

end

variable (k : Type u) [Field k] (p : ℕ)

def SeparatedOfSeparatedAtOne : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {_ _ _ _} G β =>
  ∀ (A : GenericAnchor (p := p) G β) (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E), IsFramed G M →
    DistBoundImprovesOfLinked G β A M b → RelationCoeffsRigid G β A M b → Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b 1 → ∃ c : ℝ, 1 < c ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c

def IsFiniteFiberOfSeparated : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {j P _ _} G β =>
  ∀ (A : GenericAnchor (p := p) G β) (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ),
    IsFramed G M → DistBoundImprovesOfLinked G β A M b → RelationCoeffsRigid G β A M b → MovingBasisDisplacementLe G β A M b → 1 < c → Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c →
    (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite

section
variable {k : Type u} [Field k] {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}

structure GaussExtension (A : GenericAnchor (p := p) G β) (Kh : Subfield G.E) where
  ρ' : ℝ
  ρ'_pos : 0 < ρ'
  ρ'_lt : ρ' < 1
  KbP : Type u
  [instNormedFieldGaussField : NormedField KbP]
  [umP : IsUltrametricDist KbP]
  [csP : CompleteSpace KbP]
  emb : G.E →+* KbP
  emb_iso : ∀ x, ‖emb x‖ = ‖x‖
  Y : Fin A.e'' → KbP
  gauss_ge : ∀ (F : MvPolynomial (Fin A.e'') G.E) I, ‖F.coeff I‖ * ρ' ^ I.degree ≤ ‖MvPolynomial.eval₂ emb Y F‖
  gauss_le : ∀ (F : MvPolynomial (Fin A.e'') G.E) (c : ℝ), (∀ I, ‖F.coeff I‖ * ρ' ^ I.degree ≤ c) →
    ‖MvPolynomial.eval₂ emb Y F‖ ≤ c
  dense : ∀ (x : KbP) (ε : ℝ), 0 < ε → ∃ F F' : MvPolynomial (Fin A.e'') G.E,
    ‖x - MvPolynomial.eval₂ emb Y F / MvPolynomial.eval₂ emb Y F'‖ < ε
  alP : A.kst →+* KbP
  alP_ss : ∀ b, alP (A.ss b) = emb (A.al (A.ss b)) + Y b
  alP_s0 : ∀ i, alP (A.s0 i) = emb (A.al (A.s0 i))
  alP_le : ∀ c, ‖alP c - emb (A.al c)‖ ≤ ρ'
  EP : Subfield KbP
  EP_eq : (EP : Set KbP) = closure (Subfield.closure ((emb '' (Kh : Set G.E)) ∪ Set.range alP) : Set KbP)
attribute [instance] GaussExtension.instNormedFieldGaussField GaussExtension.umP GaussExtension.csP

structure GaussRealization {A : GenericAnchor (p := p) G β} {Kh : Subfield G.E} (D : GaussExtension A Kh) (l : ℝ) (z : D.KbP ⊗[D.EP] D.KbP → ℝ) where
  H : Type u
  [instNormedFieldTarget : NormedField H]
  [um : IsUltrametricDist H]
  [cs : CompleteSpace H]
  [ac : IsAlgClosed H]
  algClosedSubfield : Subfield H
  isAlgClosed_algClosedSubfield : IsAlgClosed algClosedSubfield
  isClosed_algClosedSubfield : IsClosed (algClosedSubfield : Set H)
  ι₁ : D.KbP →+* H
  ι₂ : D.KbP →+* H
  iso : (∀ x, ‖ι₁ x‖ = ‖x‖) ∧ ∀ x, ‖ι₂ x‖ = ‖x‖
  mem : ∀ a, ι₁ a ∈ algClosedSubfield ∧ ι₂ a ∈ algClosedSubfield
  agree : ∀ a ∈ D.EP, ι₁ a = ι₂ a
  real : ∀ (n : ℕ) (a b : Fin n → D.KbP), z (∑ i, a i ⊗ₜ b i) = ‖∑ i, ι₁ (a i) * ι₂ (b i)‖
  x : Fin j → H
  gauss : IsGaussPoint algClosedSubfield l x
attribute [instance] GaussRealization.instNormedFieldTarget GaussRealization.um GaussRealization.cs GaussRealization.ac

def WitnessedPoints.IsWitnessedAt {A : GenericAnchor (p := p) G β} {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ) (D : GaussExtension A Kh)
    {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) {l : ℝ} {z : D.KbP ⊗[D.EP] D.KbP → ℝ}
    (R : GaussRealization D l z) (c : ℝ) : Prop :=
  ∃ (e₁ e₂ : Fin j → R.H) (T₁ T₂ : G.E →+* R.H), L.IsGraphPoint (R.ι₁.comp D.emb) R.x e₁ T₁ ∧
    L.IsGraphPoint (R.ι₂.comp D.emb) R.x e₂ T₂ ∧ (∀ s, T₁ (b s) = T₂ (b s)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c

end

def ExistsUniformWitnessGap : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {_ P _ _} G β =>
  ∀ (A : GenericAnchor (p := p) G β) (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ),
    IsFramed G M → DistBoundImprovesOfLinked G β A M b → RelationCoeffsRigid G β A M b → 1 < c → Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c →
    ∃ c₁ c₂ l₀ : ℝ, 1 ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ c ∧ l₀ < 1 ∧
    ∀ (Kh : Subfield G.E) (γ l : ℝ) (L : TowerLevel p G β Kh γ) (D : GaussExtension A Kh), IsClosed (Kh : Set G.E) →
      (∀ c : P, G.ψ (algebraMap P G.O c) ∈ Kh) → (∀ m, G.ψ (β m) ∈ Kh) → l₀ < l → 0 < l → l < γ ^ 2 →
      0 < γ → γ < 1 → ∀ (z : D.KbP ⊗[D.EP] D.KbP → ℝ) (R : GaussRealization D l z),
        WitnessedPoints.IsWitnessedAt L D M b R c₂ → WitnessedPoints.IsWitnessedAt L D M b R c₁

def WitnessIndependentOfRealization : Prop := ForallLevel k p fun {_ _ _ _ G _ Kh _} L l =>
  ∀ (A : GenericAnchor (p := p) G _) (D : GaussExtension A Kh), ∀ z ∈ tensorSpectrum D.EP D.KbP D.KbP, Nonempty (GaussRealization D l z) ∧
    ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ) (R R' : GaussRealization D l z),
      WitnessedPoints.IsWitnessedAt L D M b R c → WitnessedPoints.IsWitnessedAt L D M b R' c

def WitnessSetIsClopenOfGap : Prop := ForallLevel k p fun {_ _ _ _ G β Kh _} L l =>
  ∀ (A : GenericAnchor (p := p) G β) (D : GaussExtension A Kh) (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E)
    (c₁ c₂ : ℝ), IsFramed G M → c₁ < c₂ →
    (∀ (z : D.KbP ⊗[D.EP] D.KbP → ℝ) (R : GaussRealization D l z), WitnessedPoints.IsWitnessedAt L D M b R c₂ → WitnessedPoints.IsWitnessedAt L D M b R c₁) →
    IsClopen ((↑) ⁻¹' {z | ∃ R : GaussRealization D l z, WitnessedPoints.IsWitnessedAt L D M b R c₁} : Set (tensorSpectrum D.EP D.KbP D.KbP))

def WitnessSetIsClopenOfGapOfRigid : Prop := ForallLevel k p fun {_ _ _ _ G β Kh _} L l =>
  ∀ (A : GenericAnchor (p := p) G β) (D : GaussExtension A Kh) (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E)
    (c₁ c₂ : ℝ), IsFramed G M → c₁ < c₂ →
    (∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H),
      Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β T₁ T₂ → IsAnchorLinked A T₁ T₂ → Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c₂ → (∀ s, ‖T₁ (b s) - T₂ (b s)‖ ≤ ε₁) →
      ∀ s, T₁ (b s) = T₂ (b s)) →
    (∀ (z : D.KbP ⊗[D.EP] D.KbP → ℝ) (R : GaussRealization D l z), WitnessedPoints.IsWitnessedAt L D M b R c₂ → WitnessedPoints.IsWitnessedAt L D M b R c₁) →
    IsClopen ((↑) ⁻¹' {z | ∃ R : GaussRealization D l z, WitnessedPoints.IsWitnessedAt L D M b R c₁} : Set (tensorSpectrum D.EP D.KbP D.KbP))

section

structure VisibilityData (p : ℕ) where
  Kb : Type u
  [instNormedFieldBaseField : NormedField Kb]
  [um : IsUltrametricDist Kb]
  [cs : CompleteSpace Kb]
  kst : Type u
  [instFieldCoeffField : Field kst]
  e0 : ℕ
  e'' : ℕ
  s0 : Fin e0 → kst
  ss : Fin e'' → kst
  pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)
  tk : kst →+* MvPowerSeries (Fin e'') kst
  tk_c : ∀ c, constantCoeff (tk c) = c
  tk_ss : ∀ b, tk (ss b) = C (ss b) + X b
  tk_s0 : ∀ i, tk (s0 i) = C (s0 i)
  al : kst →+* Kb
  al_le : ∀ c, ‖al c‖ ≤ 1
  ρ' : ℝ
  π' : Kb
  π'_norm : ‖π'‖ = ρ'
  ρ'_pos : 0 < ρ'
  ρ'_lt : ρ' < 1
  KbP : Type u
  [instNormedFieldExtensionField : NormedField KbP]
  [umP : IsUltrametricDist KbP]
  [csP : CompleteSpace KbP]
  emb : Kb →+* KbP
  emb_iso : ∀ x, ‖emb x‖ = ‖x‖
  Y : Fin e'' → KbP
  gauss_ge : ∀ (F : MvPolynomial (Fin e'') Kb) I, ‖F.coeff I‖ * ρ' ^ I.degree ≤ ‖MvPolynomial.eval₂ emb Y F‖
  gauss_le : ∀ (F : MvPolynomial (Fin e'') Kb) (c : ℝ), (∀ I, ‖F.coeff I‖ * ρ' ^ I.degree ≤ c) →
    ‖MvPolynomial.eval₂ emb Y F‖ ≤ c
  dense : ∀ (x : KbP) (ε : ℝ), 0 < ε → ∃ F F' : MvPolynomial (Fin e'') Kb,
    ‖x - MvPolynomial.eval₂ emb Y F / MvPolynomial.eval₂ emb Y F'‖ < ε
  alP : kst →+* KbP
  alP_ss : ∀ b, alP (ss b) = emb (al (ss b)) + Y b
  alP_s0 : ∀ i, alP (s0 i) = emb (al (s0 i))
  alP_le : ∀ c, ‖alP c - emb (al c)‖ ≤ ρ'
  E : Subfield Kb
  E_closed : IsClosed (E : Set Kb)
  E_s0 : ∀ i, al (s0 i) ∈ E
  Pf : Subfield Kb
  Pf_le : Pf ≤ E
  Pf_onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Pf, ‖x‖ = r
  EP : Subfield KbP
  EP_eq : (EP : Set KbP) = closure (Subfield.closure ((emb '' (E : Set Kb)) ∪ Set.range alP) : Set KbP)
attribute [instance] VisibilityData.instNormedFieldBaseField VisibilityData.um VisibilityData.cs VisibilityData.instFieldCoeffField VisibilityData.instNormedFieldExtensionField VisibilityData.umP VisibilityData.csP

def VisibilityData.HasFiniteFixingExtension {p : ℕ} (D : VisibilityData.{u} p) (K1P : Subfield D.KbP) (ρ'' : ℝ) : Prop :=
  D.EP ≤ K1P ∧ (∃ S : Finset D.KbP, (∀ x ∈ S, IsAlgebraic D.EP x) ∧
    K1P = Subfield.closure ((D.EP : Set D.KbP) ∪ (S : Set D.KbP))) ∧ ρ'' < D.ρ' ∧
  ∀ (Om : Type u) [NormedField Om] [IsUltrametricDist Om] [CompleteSpace Om] [IsAlgClosed Om]
    (ξ : D.KbP →+* Om) (h : Om ≃+* Om), (∀ x, ‖ξ x‖ = ‖x‖) → (∀ x, ‖h x‖ = ‖x‖) → (∀ x ∈ K1P, h (ξ x) = ξ x) →
    ∀ b, ‖h (ξ (D.emb (D.al (D.ss b)))) - ξ (D.emb (D.al (D.ss b)))‖ ≤ ρ''

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {v : Valuation K ℝ≥0} {G : Ground p K v} {s e' : ℕ}

structure LineFlow (Y : GroundDescentLevel p η t (j + 1) hj .flat G s e') where
  lam : Y.T.K'
  lam_mem : (lam : P) ∈ Y.T.P₀ ∧ lam ≠ 0
  ψ : Y.T.K' →+* PowerSeries Y.T.K'
  const : ∀ x, PowerSeries.coeff 0 (ψ x) = x
  le : ∀ x m, ‖PowerSeries.coeff m (ψ x)‖ ≤ ‖x‖
  apply_eq_C_of_mem_perfectSubfield : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → ψ x = PowerSeries.C x
  apply_eq_C_of_mem_baseSubfield : ∀ (x : Y.T.K') (h : K), h ∈ Desingularization.LogResolution.DeckTransformations.baseSubfield k t j → (x : P) = η h → ψ x = PowerSeries.C x
  mv : ∀ x : Y.T.K', (x : P) = η (Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj) → ψ x = PowerSeries.C x + PowerSeries.C lam * PowerSeries.X
  iter : ∀ x l m, PowerSeries.coeff l (ψ (PowerSeries.coeff m (ψ x))) =
    ((l + m).choose l : Y.T.K') * PowerSeries.coeff (l + m) (ψ x)
  max : ¬ ∃ r ρ : ℝ, 1 < r ∧ ρ < 1 ∧ ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (Y.T.u i))‖ * r ^ m ≤ ρ

end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def AnchorFlowCoeffUniformLtOneOfCodimTwo : Prop := ForallIsometricPoint k p fun {K _ _ _ _ _ _ _} G η => ∀ (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
  (hj : j + 1 ≤ n), GroundFrame p G t s e' → s ≤ j → j + 2 ≤ n → ∀ (Y : GroundDescentLevel p η t (j + 1) hj .flat G s e')
  (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound → ∀ W : LineFlow Y, ∃ ρ₃ : ℝ, ρ₃ < 1 ∧
    ∀ (c : Y.T.an.kst) (m : ℕ), 0 < m → ‖PowerSeries.coeff m (W.ψ (Y.T.an.al c))‖ ≤ ρ₃

def CoordQuotientIsIntegralCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : VisibilityData.{u} p), CharP D.Kb p → ∀ (K1P : Subfield D.KbP) (ρ'' : ℝ),
    D.HasFiniteFixingExtension K1P ρ'' → D.π' ∈ D.Pf →
    ∀ b, ∃ f : Polynomial D.KbP, f.Monic ∧ (∀ i, f.coeff i ∈ D.EP ∧ ‖f.coeff i‖ ≤ 1) ∧
      ‖f.eval (D.Y b / D.emb D.π')‖ < 1

def ExistsAlgIndepReductionsCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : VisibilityData.{u} p), CharP D.Kb p → ∀ (K1P : Subfield D.KbP) (ρ'' : ℝ),
    D.HasFiniteFixingExtension K1P ρ'' →
    ∀ E₀ : Subring D.Kb, (∀ x ∈ D.Pf, x ∈ E₀) → (∀ x ∈ E₀, x ∈ D.E) →
    (∀ x ∈ D.E, ∀ ε : ℝ, 0 < ε → ∃ a ∈ E₀, ∃ b ∈ E₀, b ≠ 0 ∧ ‖x - a / b‖ < ε) →
    ∃ (L : ℕ) (a : Fin D.e'' → Fin L → D.Kb) (c : Fin L → D.kst), (∀ i l, a i l ∈ E₀) ∧
      (∀ i, ‖∑ l, D.emb (a i l) * D.alP (c l)‖ = 1) ∧
      ∀ F : MvPolynomial (Fin D.e'') D.Kb, (∀ I, ‖F.coeff I‖ ≤ 1) → (∃ I, ‖F.coeff I‖ = 1) →
        ‖MvPolynomial.eval₂ D.emb (fun i => ∑ l, D.emb (a i l) * D.alP (c l)) F‖ = 1

def TaylorSystemSolutionsFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : VisibilityData.{u} p), CharP D.Kb p → ∀ (K1P : Subfield D.KbP) (ρ'' : ℝ),
    D.HasFiniteFixingExtension K1P ρ'' →
    ∀ (L : ℕ) (a : Fin D.e'' → Fin L → D.Kb) (c : Fin L → D.kst),
    (∀ F : MvPolynomial (Fin D.e'') D.Kb, (∀ I, ‖F.coeff I‖ ≤ 1) → (∃ I, ‖F.coeff I‖ = 1) →
        ‖MvPolynomial.eval₂ D.emb (fun i => ∑ l, D.emb (a i l) * D.alP (c l)) F‖ = 1) →
    ∀ (Om : Type u) [NormedField Om] [IsUltrametricDist Om] [CompleteSpace Om] [IsAlgClosed Om]
      (ξ ξ' : D.Kb →+* Om) (y : Fin D.e'' → Om),
      (∀ x, ‖ξ x‖ = ‖x‖) → (∀ x, ‖ξ' x‖ = ‖x‖) → (∀ x, x ≠ 0 → ‖ξ' x - ξ x‖ < ‖x‖) →
      (∀ b, ‖y b‖ ≤ 1) →
      (∀ F : MvPolynomial (Fin D.e'') D.Kb, (∀ I, ‖F.coeff I‖ ≤ 1) → (∃ I, ‖F.coeff I‖ = 1) →
        ‖MvPolynomial.eval₂ ξ y F‖ = 1) →
      let S := {Yv : Fin D.e'' → Om | (∀ b, ‖Yv b‖ ≤ D.ρ') ∧
        ∀ i, ∑ l, ξ' (a i l) * Desingularization.NonarchimedeanAnalysis.evalTsum Yv (map (ξ'.comp D.al) (D.tk (c l))) = y i}
      S.Finite ∧ S.Nonempty

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {v : Valuation K ℝ≥0} {G : Ground p K v} {s e' : ℕ}

structure LineFlowWithSeries (Y : GroundDescentLevel p η t (j + 1) hj .flat G s e') extends LineFlow Y where
  φ : Fin (j + 1) → MvPowerSeries (Option (Fin (j + 1))) P
  flow : IsFlow Y.β' (Fin.last j) (lam : P) φ
  φ_eq : ∀ i (m : ℕ) (I : Fin (j + 1) →₀ ℕ), 0 < m →
    coeff (Finsupp.single none m + Finsupp.mapDomain some I) (φ i) =
      coeff I (Y.tay' (PowerSeries.coeff m (ψ (Y.T.u i))))
end

def ExistsEtaleFrameExtension : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (T : E →+* Kb)
    (K'' Kc : Subfield Kb) (j e : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (alc : κ →+* Kb),
    F.ReducedIdealEq → WoundFrames.IsWound F.Ibar →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] (T' : E →+* H), (∀ y, ‖T' y‖ = ‖y‖) → F.PreservesOrthonormal T') →
    (∀ x, ‖T x‖ = ‖x‖) → Desingularization.AbsorbingWords.SphericallyComplete K'' → (∀ x ∈ F.P, T x ∈ K'') →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u'' → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u'' a : Kb)) s) →
    (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) →
    (∀ i, T (F.a (F.tIdx i) ⟨0, F.m_pos⟩) ∈ Kc) →
    (∀ c, alc c ∈ Kc ∧ ‖alc c‖ ≤ 1) → (∀ i, alc (F.s0 i) = T (F.al (F.s0 i))) →
    (∃ r : ℝ, r < 1 ∧ ∀ c, ‖alc c - T (F.al c)‖ ≤ r) →
    ∃ (θ : Kb) (g : Polynomial Kc) (K1 : Subfield Kb), K1 = Kc ⊔ Subfield.closure {θ} ∧
      g.Monic ∧ (∀ i, ‖g.coeff i‖ ≤ 1) ∧ Polynomial.aeval θ g = 0 ∧
      ‖Polynomial.aeval θ (Polynomial.derivative g)‖ = 1 ∧ (∀ r l, T (F.a r l) ∈ K1) ∧
      ∃ M', WoundFrames.IsLowerTriangularOver K1 (fun a => T (F.M a a)) M' ∧ WoundFrames.IsFrameDistLE M' (F.M.map T) 1

def AnchorDistLEOfRowIdentity : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ)
    (H : Type u) [NormedField H] [IsUltrametricDist H] (T₁ T₂ : E →+* H) (c : ℝ) (ze : Fin F.e'' → Fin F.m → E),
    (∀ x, ‖T₁ x‖ = ‖x‖) → (∀ x, ‖T₂ x‖ = ‖x‖) → (∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) → 1 ≤ c →
    (∀ a l, ‖(F.M.map T₁ * (F.M.map T₂)⁻¹) a l‖ ≤ c) → (∀ b l, ‖ze b l‖ ≤ F.ρ) →
    (∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin F.m → E)) (fun r => F.a r) (F.ssIdx b) -
        F.al (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → E) = Matrix.vecMul (ze b) F.M) →
    ∀ b, ‖T₂ (F.al (F.ss b)) - T₁ (F.al (F.ss b))‖ ≤ F.ρ * c

def ExistsEtaleFrameExtensionOfOrthoBasis : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (T : E →+* Kb)
    (K'' Kc : Subfield Kb) (j e e' : ℕ) (u'' : Fin j → K'') (s : Fin e → Kb) (b : Fin e' → Kb) (alc : κ →+* Kb)
    (ze : Fin F.e'' → Fin F.m → E),
    F.ReducedIdealEqWithUnit → WoundFrames.IsWound F.Ibar →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T' : E →+* H),
      (∀ y, ‖T' y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T') →
    EmbeddingPairsAgreeOnRelationCoeffs p F →
    (∀ b l, ‖ze b l‖ ≤ F.ρ) →
    (∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin F.m → E)) (fun r => F.a r) (F.ssIdx b) -
        F.al (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → E) = Matrix.vecMul (ze b) F.M) →
    (∀ x, ‖T x‖ = ‖x‖) → Desingularization.AbsorbingWords.SphericallyComplete K'' → (∀ x ∈ F.P, T x ∈ K'') →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u'' → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => (u'' a : Kb)) s) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (F.u a)) b) →
    (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb) →
    (∀ i, T (F.a (F.tIdx i) ⟨0, F.m_pos⟩) ∈ Kc) →
    (∀ c, alc c ∈ Kc ∧ ‖alc c‖ ≤ 1) → (∀ i, alc (F.s0 i) = T (F.al (F.s0 i))) →
    (∃ r : ℝ, r < 1 ∧ ∀ c, ‖alc c - T (F.al c)‖ ≤ r) →
    ∃ (θ : Kb) (g : Polynomial Kc) (K1 : Subfield Kb), K1 = Kc ⊔ Subfield.closure {θ} ∧
      g.Monic ∧ (∀ i, ‖g.coeff i‖ ≤ 1) ∧ Polynomial.aeval θ g = 0 ∧
      ‖Polynomial.aeval θ (Polynomial.derivative g)‖ = 1 ∧ (∀ r l, T (F.a r l) ∈ K1) ∧
      ∃ M', WoundFrames.IsLowerTriangularOver K1 (fun a => T (F.M a a)) M' ∧ WoundFrames.IsFrameDistLE M' (F.M.map T) 1

def ExistsSeparableFrameExtensionOfRelation : Prop :=
  ∀ (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [CompleteSpace Kb] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (T : E →+* Kb)
    (Kc : Subfield Kb) (e n : ℕ) (b : Fin e → Kb) (z : Fin n → Kc) (alc : κ →+* Kb),
    F.WindowEstimateWithoutPerfectAgreement e → EmbeddingPairsAgreeOnRelationCoeffs p F → (∀ x, ‖T x‖ = ‖x‖) →
    IsClosed (Kc : Set Kb) → (∀ x ∈ F.P, T x ∈ Kc) → (∀ i, T (F.a (F.tIdx i) ⟨0, F.m_pos⟩) ∈ Kc) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : Kb)) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => T (F.u s)) b) →
    (∀ c, alc c ∈ Kc ∧ ‖alc c‖ ≤ 1) → (∀ i, alc (F.s0 i) = T (F.al (F.s0 i))) →
    (∃ r : ℝ, r < 1 ∧ ∀ c, ‖alc c - T (F.al c)‖ ≤ r) →
    ∃ (θ : Kb) (K1 : Subfield Kb), IsSeparable Kc θ ∧ K1 = Kc ⊔ Subfield.closure {θ} ∧
      (∀ r l, T (F.a r l) ∈ K1) ∧
      ∀ ρ : ℝ, 1 < ρ → ∃ M', WoundFrames.IsLowerTriangularOver K1 (fun a => T (F.M a a)) M' ∧ WoundFrames.IsFrameDistLE M' (F.M.map T) ρ

def WoundTransferUnitriangular : Prop :=
  ∀ (κ κ' κS : Type u) [Field κ] [Field κ'] [Field κS] [CharP κ p] [CharP κ' p] (φ : κ →+* κS) (φ' : κ' →+* κS)
    (j j' e e' m : ℕ) (u : Fin j → κ) (u' : Fin j' → κ') (b : Fin e → κS) (b' : Fin e' → κS)
    (J : Set (MvPolynomial (Fin m) κ)) (J' : Set (MvPolynomial (Fin m) κ')) (g : Matrix (Fin m) (Fin m) κS),
    WoundFrames.IsPBasis p u → WoundFrames.IsPBasis p (Sum.elim (fun s => φ (u s)) b) →
    WoundFrames.IsPBasis p u' → WoundFrames.IsPBasis p (Sum.elim (fun s => φ' (u' s)) b') →
    WoundFrames.TotalDegreeBounded J → WoundFrames.TotalDegreeBounded J' → WoundFrames.IsLowerUnitriangular g → WoundFrames.spanMap φ' J' = WoundFrames.linearSubst g '' WoundFrames.spanMap φ J → (WoundFrames.IsWound J ↔ WoundFrames.IsWound J')

def VisibilityHypAtMarginOfFrame : Prop :=
  ∀ (E' : Type u) [NormedField E'] [IsUltrametricDist E'] [CharP E' p] (V : VisibilityData.{u} p) [CharP V.Kb p]
    (F : FrobeniusFiniteFrame p E' V.kst) (T : E' →+* V.Kb) (h0 : V.e0 = F.e0) (h1 : V.e'' = F.e'')
    (n e : ℕ) (z : Fin n → V.E) (b : Fin e → V.Kb) (ze : Fin F.e'' → Fin F.m → E'),
    (∀ i, V.s0 i = F.s0 (Fin.cast h0 i)) → (∀ i, V.ss i = F.ss (Fin.cast h1 i)) →
    (∀ c, V.al c = T (F.al c)) →
    F.ReducedIdealEqWithUnit → WoundFrames.IsWound F.Ibar → F.WindowEstimateWithoutPerfectAgreement e →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T' : E' →+* H),
      (∀ y, ‖T' y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T') →
    EmbeddingPairsAgreeOnRelationCoeffs p F → (∀ x, ‖T x‖ = ‖x‖) →
    (∀ x ∈ F.P, T x ∈ V.E) → (∀ i, T (F.a (F.tIdx i) ⟨0, F.m_pos⟩) ∈ V.E) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (z i : V.Kb)) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => T (F.u s)) b) →
    (∀ b' l, ‖ze b' l‖ ≤ F.ρ) →
    (∀ b', Sum.elim (fun l => (Pi.single l 1 : Fin F.m → E')) (fun r => F.a r) (F.ssIdx b') -
        F.al (F.ss b') • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → E') = Matrix.vecMul (ze b') F.M) →
    0 ≤ F.ρ → F.ρ < V.ρ' →
    ∃ K1P : Subfield V.KbP, V.HasFiniteFixingExtension K1P F.ρ

noncomputable def GaussExtension.toVisibilityData {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
    {A : GenericAnchor (p := p) G β} {Kh : Subfield G.E} (D' : GaussExtension A Kh)
    (tk : A.kst →+* MvPowerSeries (Fin A.e'') A.kst) (tk_c : ∀ c, constantCoeff (tk c) = c)
    (tk_ss : ∀ b, tk (A.ss b) = C (A.ss b) + X b) (tk_s0 : ∀ i, tk (A.s0 i) = C (A.s0 i))
    (Pf : Subfield G.E) (Pf_le : Pf ≤ Kh) (Pf_onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Pf, ‖x‖ = r)
    (π' : G.E) (hπn : ‖π'‖ = D'.ρ') (hK : IsClosed (Kh : Set G.E)) (hs0 : ∀ i, A.al (A.s0 i) ∈ Kh) :
    VisibilityData.{u} p where
  Kb := G.E
  kst := A.kst
  e0 := A.e0
  e'' := A.e''
  s0 := A.s0
  ss := A.ss
  pb := A.pb
  tk := tk
  tk_c := tk_c
  tk_ss := tk_ss
  tk_s0 := tk_s0
  al := A.al
  al_le := A.al_le
  ρ' := D'.ρ'
  π' := π'
  π'_norm := hπn
  ρ'_pos := D'.ρ'_pos
  ρ'_lt := D'.ρ'_lt
  KbP := D'.KbP
  emb := D'.emb
  emb_iso := D'.emb_iso
  Y := D'.Y
  gauss_ge := D'.gauss_ge
  gauss_le := D'.gauss_le
  dense := D'.dense
  alP := D'.alP
  alP_ss := D'.alP_ss
  alP_s0 := D'.alP_s0
  alP_le := D'.alP_le
  E := Kh
  E_closed := hK
  E_s0 := hs0
  Pf := Pf
  Pf_le := Pf_le
  Pf_onto := Pf_onto
  EP := D'.EP
  EP_eq := D'.EP_eq

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
