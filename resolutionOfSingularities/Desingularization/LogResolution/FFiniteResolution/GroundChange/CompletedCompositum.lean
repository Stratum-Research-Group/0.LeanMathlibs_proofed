import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorData
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ)

def ringAdjoin {L : Type u} [Field L] (kst : Subfield L) {M : ℕ} (h : Fin M → L) : Subring L :=
  Subring.closure ((kst : Set L) ∪ Set.range h)

def ExistsRingPBasisGenerators : Prop :=
  ∀ (L : Type u) [Field L] [CharP L p] (kst : Subfield L) {e : ℕ} (s : Fin e → kst), Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s →
    (∃ S : Finset L, Subfield.closure ((kst : Set L) ∪ (S : Set L)) = ⊤) →
    ∀ {N : ℕ} (τ : Fin N → L), Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ → ∀ S : Finset L,
      ∃ (M : ℕ) (h : Fin M → L), (∀ g ∈ S, ∃ i, h i = g) ∧ (∀ i, ∃ i', h i' = τ i) ∧
        (∀ g : L, ∃ a ∈ ringAdjoin kst h, ∃ b ∈ ringAdjoin kst h, b ≠ 0 ∧ g = a / b) ∧
        ∃ τA : Fin N → ringAdjoin kst h, (∀ i, (τA i : L) = τ i) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τA

end

section
variable (p : ℕ) {E : Type u} [NormedField E] (K' : Subfield E) (L : Type u) [Field L]

structure DenseModelData where
  kst : Subfield L
  e0 : ℕ
  e'' : ℕ
  s0 : Fin e0 → kst
  ss : Fin e'' → kst
  pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)
  fg : ∃ S : Finset L, Subfield.closure ((kst : Set L) ∪ (S : Set L)) = ⊤
  l : ℕ
  m : ℕ
  tb : Fin l → L
  y : Fin m → L
  pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)
  s0_tb : ∀ i, ∃ i', (s0 i : L) = tb i'
  x : L →+* E
  x_tb : ∀ i, x (tb i) ∈ K'
  al : kst →+* E
  al_mem : ∀ c, al c ∈ K'
  al_le : ∀ c, ‖al c‖ ≤ 1
  al_s0 : ∀ i, al (s0 i) = x (s0 i)
  ρ0 : ℝ
  ρ0_lt : ρ0 < 1
  al_lnk : ∀ c : kst, ‖x c - al c‖ ≤ ρ0

variable {p K' L}

namespace DenseModelData
variable (D : DenseModelData p K' L)

def completedCompositum : Set E := closure (Subfield.closure ((K' : Set E) ∪ Set.range D.x) : Set E)

def completedRingCompositum : Set E := closure (Subring.closure ((K' : Set E) ∪ Set.range D.x) : Set E)

def adjoinImageCoords : Subfield E := Subfield.closure ((K' : Set E) ∪ Set.range (D.x ∘ D.y))

def IsRingPBasisGenerators {M : ℕ} (h : Fin M → L) : Prop :=
  (∀ i, ∃ i', h i' = D.tb i) ∧ (∀ i, ∃ i', h i' = D.y i) ∧
    (∀ g : L, ∃ a ∈ ringAdjoin D.kst h, ∃ b ∈ ringAdjoin D.kst h, b ≠ 0 ∧ g = a / b) ∧
    ∃ τA : Fin D.l ⊕ Fin D.m → ringAdjoin D.kst h, (∀ i, (τA i : L) = Sum.elim D.tb D.y i) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τA

end DenseModelData

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (σ : ι' ≃ ι) {t : ι → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => t (σ i)) := by
  let φ : (ι → Fin p) ≃ (ι' → Fin p) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hprod : ∀ I : ι → Fin p, (∏ i', t (σ i') ^ (φ I i' : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [hφ]
    exact Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin p) → R, (∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p) =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (φ I) ^ p := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (φ.symm I'), ?_, ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (φ.symm I')) ^ p
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · intro b hb
    have hb' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p := hb
    rw [hsum] at hb'
    replace hb := hb'
    have h2 := hu (fun I => b (φ I)) hb
    funext I'
    rw [← h2]
    simp

theorem isPBasis_sum_elim_empty {R : Type u} [CommRing R] {e : ℕ} {t : Fin e → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim (Fin.elim0 : Fin 0 → R) t) := by
  have h2 := isPBasis_comp_equiv (Equiv.emptySum (Fin 0) (Fin e)) h
  convert h2 using 1
  funext i
  rcases i with i | i
  · exact i.elim0
  · rfl

def DenseModelData.ofSinglePBasis (kst : Subfield L) (e'' : ℕ) (ss : Fin e'' → kst) (pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p ss)
    (fg : ∃ S : Finset L, Subfield.closure ((kst : Set L) ∪ (S : Set L)) = ⊤) (l m : ℕ) (tb : Fin l → L)
    (y : Fin m → L) (pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)) (x : L →+* E) (x_tb : ∀ i, x (tb i) ∈ K')
    (al : kst →+* E) (al_mem : ∀ c, al c ∈ K') (al_le : ∀ c, ‖al c‖ ≤ 1) (ρ0 : ℝ) (ρ0_lt : ρ0 < 1)
    (al_lnk : ∀ c : kst, ‖x c - al c‖ ≤ ρ0) : DenseModelData p K' L where
  kst := kst
  e0 := 0
  e'' := e''
  s0 := Fin.elim0
  ss := ss
  pbst := isPBasis_sum_elim_empty pbst
  fg := fg
  l := l
  m := m
  tb := tb
  y := y
  pb := pb
  s0_tb := fun i => i.elim0
  x := x
  x_tb := x_tb
  al := al
  al_mem := al_mem
  al_le := al_le
  al_s0 := fun i => i.elim0
  ρ0 := ρ0
  ρ0_lt := ρ0_lt
  al_lnk := al_lnk

variable (p)

def ExistsSeparableDenseModel : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' : Subfield E),
    IsClosed (K' : Set E) → ∀ (L : Type u) [Field L] [CharP L p] (D : DenseModelData p K' L) (M : ℕ) (h : Fin M → L),
      D.IsRingPBasisGenerators h → ∀ δ : ℝ, 0 < δ →
        ∃ (h' : Fin M → E) (z' : Fin D.e'' → E),
          (∀ i, h' i ∈ D.completedRingCompositum ∧ ‖h' i - D.x (h i)‖ < δ ∧ IsSeparable D.adjoinImageCoords (h' i)) ∧
          (∀ b, z' b ∈ D.completedRingCompositum ∧ ‖z' b - (D.x (D.ss b : L) - D.al (D.ss b))‖ < δ ∧ IsSeparable D.adjoinImageCoords (z' b)) ∧
          ∀ g : L, D.x g ∈ closure (Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z') : Set E)

def ExistsReductionRelation : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' : Subfield E),
    IsClosed (K' : Set E) → ∀ (L : Type u) [Field L] [CharP L p] (D : DenseModelData p K' L)
      (a : Fin (D.m + 1) → E), (∀ i, a i ∈ D.completedCompositum ∧ ‖a i‖ ≤ 1) →
      ∃ G : MvPolynomial (Fin (D.m + 1)) E, (∀ I, G.coeff I ∈ K' ∧ ‖G.coeff I‖ ≤ 1) ∧
        (∃ I, ‖G.coeff I‖ = 1) ∧ ‖MvPolynomial.eval a G‖ < 1

def ResidueFieldFiniteOverGauss : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' : Subfield E),
    IsClosed (K' : Set E) → ∀ (L : Type u) [Field L] [CharP L p] (D : DenseModelData p K' L) (w : Fin D.m → E),
      (∀ i, w i ∈ D.completedCompositum ∧ ‖w i‖ ≤ 1) → IsGaussVariables K' w →
      ∃ (d : ℕ) (b : Fin d → E), (∀ i, b i ∈ D.completedCompositum ∧ ‖b i‖ ≤ 1) ∧ ∀ a ∈ D.completedCompositum, ‖a‖ ≤ 1 →
        ∃ (Q : MvPolynomial (Fin D.m) E) (P : Fin d → MvPolynomial (Fin D.m) E),
          (∀ I, Q.coeff I ∈ K' ∧ ‖Q.coeff I‖ ≤ 1) ∧ (∃ I, ‖Q.coeff I‖ = 1) ∧
          (∀ i I, (P i).coeff I ∈ K' ∧ ‖(P i).coeff I‖ ≤ 1) ∧
          ‖MvPolynomial.eval w Q * a - ∑ i, MvPolynomial.eval w (P i) * b i‖ < 1

def IsPBasisOfOrthonormal : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' : Subfield E),
    IsClosed (K' : Set E) → ∀ (L : Type u) [Field L] [CharP L p] (D : DenseModelData p K' L) {j : ℕ} (u : Fin j → K'),
      Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → (∃ w : Fin D.m → E, (∀ i, w i ∈ D.completedCompositum ∧ ‖w i‖ ≤ 1) ∧ IsGaussVariables K' w) →
      (∀ a ∈ D.completedCompositum, ∃ c : (Fin j → Fin p) → (Fin D.m → Fin p) → E, (∀ I J, c I J ∈ D.completedCompositum) ∧
        a = ∑ I, ∑ J, evalMonomial (fun i => (u i : E)) I * evalMonomial (D.x ∘ D.y) J * c I J ^ p) ∧
      ∀ c : (Fin j → Fin p) → (Fin D.m → Fin p) → E, (∀ I J, c I J ∈ D.completedCompositum) →
        ∑ I, ∑ J, evalMonomial (fun i => (u i : E)) I * evalMonomial (D.x ∘ D.y) J * c I J ^ p = 0 → c = 0

end

variable (k : Type u) [Field k] (p : ℕ)

def ForallFiberSystem (X : ∀ {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {m : ℕ}, IntermediateField k L → (Fin m → L) → (L →ₐ[k] P) →
    (L →ₐ[k] MvPowerSeries (Fin m) P) → Prop) : Prop :=
  ∀ (L P : Type u) [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] (m l : ℕ)
    (tb : Fin l → L) (y : Fin m → L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y) → Desingularization.LogResolution.FiberSystems.IsFiberSystem (IntermediateField.adjoin k (Set.range tb)) y η Ψ →
    (Cardinal.aleph0 < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ #(Set.range η) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) → X (IntermediateField.adjoin k (Set.range tb)) y η Ψ

def TaylorDisplacementLe {L P : Type u} [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ} (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) {e : ℕ} (ss : Fin e → L) (ρ : ℝ) : Prop :=
  ∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ (ss b) - C (η (ss b))) ≤ ρ

def HasTriviallyValuedCoeffSubfield {L P : Type u} [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}
    (B : IntermediateField k L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∃ (κM : Subfield L) (e0 e'' : ℕ) (s0 : Fin e0 → κM) (ss : Fin e'' → κM) (ρ : ℝ), ρ < 1 ∧
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧ (∀ i, (s0 i : L) ∈ B) ∧ Algebra.EssFiniteType κM L ∧
    (∀ c : κM, c ≠ 0 → ‖η (c : L)‖ = 1) ∧ TaylorDisplacementLe k η Ψ (fun b => (ss b : L)) ρ

def SupNormAttainedOfCoeffSubfield : Prop := ForallFiberSystem k p fun B _ η Ψ => HasTriviallyValuedCoeffSubfield k p B η Ψ → Desingularization.LogResolution.FiberSystems.ExistsIndependentCoordsInSpan Ψ → Desingularization.LogResolution.FiberSystems.SupNormAttained Ψ

def DenseOrbitOfIsometricExtension : Prop := ForallFiberSystem k p fun {L P _ _ _ _ _ m} B _ η Ψ => Desingularization.LogResolution.FiberSystems.ExistsIndependentCoordsInSpan Ψ → Desingularization.LogResolution.FiberSystems.NormCoeffLt η Ψ →
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → Desingularization.LogResolution.FiberSystems.IsIsometric i →
    #(MvPowerSeries (Fin m) P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) → ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q,
      (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) → Desingularization.LogResolution.FiberSystems.ExistsIndependentCoordsInSpan Ψ' ∧ Desingularization.LogResolution.FiberSystems.DenseOrbit B (i.comp η) Ψ'

def DenseOrbitOfCoeffSubfield : Prop := ForallFiberSystem k p fun {L P _ _ _ _ _ m} B _ η Ψ => HasTriviallyValuedCoeffSubfield k p B η Ψ → Desingularization.LogResolution.FiberSystems.ExistsIndependentCoordsInSpan Ψ →
  Desingularization.LogResolution.FiberSystems.NormCoeffLt η Ψ →
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → Desingularization.LogResolution.FiberSystems.IsIsometric i →
    #(MvPowerSeries (Fin m) P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) → ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q,
      (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) → Desingularization.LogResolution.FiberSystems.ExistsIndependentCoordsInSpan Ψ' ∧ Desingularization.LogResolution.FiberSystems.DenseOrbit B (i.comp η) Ψ'

def ExistsReductionGeneratorsOfCoeffSubfield : Prop := ForallFiberSystem k p fun B _ η Ψ => HasTriviallyValuedCoeffSubfield k p B η Ψ →
  Desingularization.LogResolution.FiberSystems.ExistsIndependentCoordsInSpan Ψ → Desingularization.LogResolution.FiberSystems.DenseOrbit B η Ψ → ∃ hv, Desingularization.LogResolution.FiberSystems.IsReductionGenerators Ψ hv

def ExistsHullOfCoeffSubfield : Prop := ForallFiberSystem k p fun B _ η Ψ => HasTriviallyValuedCoeffSubfield k p B η Ψ →
  Desingularization.LogResolution.FiberSystems.NormCoeffLt η Ψ → Desingularization.LogResolution.FiberSystems.SupNormAttained Ψ → ∀ hv, Desingularization.LogResolution.FiberSystems.IsReductionGenerators Ψ hv → ∃ H : Desingularization.LogResolution.FiberSystems.Hull η Ψ, H.hv = hv

def ForallOverFFiniteGround (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n n' j m : ℕ} {v : Valuation K ℝ≥0} {G : Ground p K v}, HullSetting p η n n' j m G → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) (n n' j m : ℕ) (v : Valuation K ℝ≥0) (G : Ground p K v) (T : HullSetting p η n n' j m G), X T

def IsTensorNormFrobeniusPow [Fact p.Prime] : Prop := ForallOverFFiniteGround k p fun {_ P _ _ _ _ _ η _ _ _ _ _ _} T => ∀ [CharP P p] (D : ℕ),
  IsTensorNorm (frobeniusPowImage p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (frobeniusPowImage p D T.KK)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
