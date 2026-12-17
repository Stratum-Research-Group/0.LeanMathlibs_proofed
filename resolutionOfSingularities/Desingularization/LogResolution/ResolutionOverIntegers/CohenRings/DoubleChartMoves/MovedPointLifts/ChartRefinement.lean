import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.TransitionMatrixExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w w₁ w₂

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n₁ n₂ n'' : ℕ} {S₁ : Type w₁} {S₂ : Type w₂} {S'' : Type w} [CommRing S₁] [CommRing S₂] [CommRing S'']

noncomputable def normalizedLogJacobian {C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂} {C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S''} (Ψ : LogLift p C₂ C'')
    (D : Fin n'' → Derivation ℤ S'' S'') (i : Fin n₂) (l : Fin n'') : S'' :=
  if i ∈ C₂.xs then (Ψ.a i l : S'') + C''.logFactor l * D l (Ψ.u i) * ((Ψ.u_unit i).unit⁻¹ : S''ˣ)
  else C''.logFactor l * D l (Ψ.Φ (C₂.coord i))

noncomputable def refinementCoordFactor {C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁} {C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S''} (ι : S₁ →+* S'')
    (e : Fin n'' ≃ Fin n₁) (l : Fin n'') : S'' :=
  if l ∈ C''.xs then 1 else ι (C₁.logFactor (e l))

def IsRefinement (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁) (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'') (ι : S₁ →+* S'') (e : Fin n'' ≃ Fin n₁) :
    Prop :=
  (∀ l, C''.coord l = ι (C₁.coord (e l))) ∧ ∀ l ∈ C''.xs, e l ∈ C₁.xs

def LogLiftTaylorEstimate (V : PerfectCompleteValuation p O) (n₂ n'' : ℕ) (S₂ : Type w₂) (S'' : Type w) [CommRing S₂] [CommRing S''] : Prop :=
  ∀ (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂) (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'') (Ψ : LogLift p C₂ C'')
    (D : Fin n'' → Derivation ℤ S'' S''),
    IsPartialDerivations C'' D → ∀ (j : S'' →+* WittVector p O) (τ : Fin n'' → O)
    (J : S'' →+* MvPowerSeries (Fin n'') (WittVector p O)) (ε : Fin n'' → O)
    (ψ : MvPowerSeries (Fin n'') (WittVector p O) →ₐ[WittVector p O] WittVector p O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C'' j τ → IsFormalExpansionMap C'' j J → IsOpenUnitBallPoint V ε ψ → IsDistinguished V (ψ (J (C''.definingEquation p))) →
    ∀ i, untiltNorm V (ψ (J (C''.definingEquation p)))
        (ψ (J (Ψ.Φ (C₂.coord i))) - j (Ψ.Φ (C₂.coord i)) -
          j (Ψ.Φ (C₂.logFactor i)) * ∑ l, j (normalizedLogJacobian Ψ D i l) * WittVector.teichmuller p (ε l)) ≤
      ballRadius V ε ^ 2 * untiltNorm V (ψ (J (C''.definingEquation p))) (j (Ψ.Φ (C₂.logFactor i)))

def ChartMoveComparison (V : PerfectCompleteValuation p O) (n₁ n₂ n'' : ℕ) (S₁ : Type w₁) (S₂ : Type w₂) (S'' : Type w) [CommRing S₁]
    [CommRing S₂] [CommRing S''] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂) (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'')
    (ι : S₁ →+* S'') (e : Fin n'' ≃ Fin n₁),
    IsRefinement C₁ C'' ι e → ∀ (Ψ : LogLift p C₂ C'') (D : Fin n'' → Derivation ℤ S'' S''), IsPartialDerivations C'' D →
    ∀ (N : ℕ) (j'' jbb : S'' →+* WittVector p O) (jP₂ jb' j₂Q : S₂ →+* WittVector p O) (jb : S₁ →+* WittVector p O)
      (τ'' τb : Fin n'' → O) (τ₂ τ₂Q : Fin n₂ → O) (β : Fin n₁ → O) (β' : Fin n₂ → O) (ϖ : O) (h'' : S'')
      (Y : Matrix (Fin n₂) (Fin n'') S''),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C'' j'' τ'' → IsDistinguished V (j'' (C''.definingEquation p)) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C₂ jP₂ τ₂ →
    (∀ s, jP₂ s - j'' (Ψ.Φ s) ∈ Ideal.span {j'' (C''.definingEquation p)}) →
    (∀ i l, Y i l * Ψ.Φ (∏ m, C₂.coord m ^ (N * C₂.α m)) -
        h'' * (normalizedLogJacobian Ψ D i l * refinementCoordFactor (C₁ := C₁) (C'' := C'') ι e l * ι (∏ m, C₁.coord m ^ (N * C₁.α m))) ∈
      Ideal.span {C''.definingEquation p}) →
    IsUnit (j'' h'') → V.v ϖ = V.v (∏ l, τ'' l ^ C''.α l) →
    ∀ τ₁ : Fin n₁ → O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C₁ (j''.comp ι) τ₁ → V.v (∏ m, τ₁ m ^ C₁.α m) = V.v ϖ →
    (∀ i, WittVector.constantCoeff (j'' h'') * β' i -
        ∑ l, WittVector.constantCoeff (j'' (Y i l)) * β (e l) ∈ Ideal.span {ϖ}) →
    (∀ i, V.v (β i) ≤ 1) → (∀ i, V.v (β' i) ≤ 1) →
    IsMoveLift V C₁ N (j''.comp ι) β jb → IsMoveLift V C₂ N jP₂ β' jb' → IsDistinguished V (jb' (C₂.definingEquation p)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C'' jbb τb → IsDistinguished V (jbb (C''.definingEquation p)) → jbb.comp ι = jb → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C'' j'' jbb →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C₂ j₂Q τ₂Q → (∀ s, j₂Q s - jbb (Ψ.Φ s) ∈ Ideal.span {jbb (C''.definingEquation p)}) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C₂ jb' j₂Q ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C₂ jb' j₂Q ≤ V.v ϖ ^ (N + 1)
end

section

def IsLocalizationModPMonomial {p n₁ : ℕ} {S₁ S'' : Type u} [CommRing S₁] [CommRing S''] (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁)
    (ι : S₁ →+* S'') (fS : S₁) : Prop :=
  ∀ s'' : S'', ∃ (s₁ : S₁) (n : ℕ), ι fS ^ n * s'' - ι s₁ ∈ Ideal.span {(p : S''), ι C₁.monomial}

variable (k : Type u) [CommRing k]

def LogCoordIsMonomialTimesUnit [IsLocalRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (p : ℕ) [Fact p.Prime]
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t), (∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) →
  ∀ (c₁ c₂ : ZariskiChart p F₀.π F₀.X) (RB : Subalgebra k K), RB ∈ spec c₁.A → RB ∈ spec c₂.A → (1 : K) ∉ F₀.π RB →
    ∀ i ∈ c₂.C.xs, ∃ (a : Fin c₁.n → ℕ) (w : K), w ∈ RB ∧ IsUnitIn RB w ∧ (∀ l, l ∉ c₁.C.xs → a l = 0) ∧
      ((c₂.xA i : c₂.A) : K) = (∏ l, ((c₁.xA l : c₁.A) : K) ^ a l) * w

def ExistsLogLiftOnRefinement [IsLocalRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (p : ℕ) [Fact p.Prime]
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t),
  ∀ (c₁ c₂ : ZariskiChart p F₀.π F₀.X) (RB : Subalgebra k K), RB ∈ spec c₁.A → RB ∈ spec c₂.A → (1 : K) ∉ F₀.π RB →
    (∀ i ∈ c₂.C.xs, ∃ (a : Fin c₁.n → ℕ) (w : K), w ∈ RB ∧ IsUnitIn RB w ∧ (∀ l, l ∉ c₁.C.xs → a l = 0) ∧
      ((c₂.xA i : c₂.A) : K) = (∏ l, ((c₁.xA l : c₁.A) : K) ^ a l) * w) →
    ∃ (c'' : ZariskiChart p F₀.π F₀.X) (ι : c₁.S →+* c''.S) (e : Fin c''.n ≃ Fin c₁.n) (Ψ : LogLift p c₂.C c''.C)
      (fA : c₁.A) (fS : c₁.S), IsRefinement c₁.C c''.C ι e ∧ RB ∈ spec c''.A ∧ IsUnitIn RB (fA : K) ∧
      Ideal.Quotient.mk _ fS = c₁.fch.ι fA ∧
      (∀ (a : c₁.A) (s₁ : c₁.S), Ideal.Quotient.mk _ s₁ = c₁.fch.ι a →
        ∃ a'' : c''.A, (a'' : K) = (a : K) ∧ c''.fch.ι a'' = Ideal.Quotient.mk _ (ι s₁)) ∧
      (∀ (a : c₂.A) (s₂ : c₂.S), Ideal.Quotient.mk _ s₂ = c₂.fch.ι a →
        ∃ a'' : c''.A, (a'' : K) = (a : K) ∧ c''.fch.ι a'' = Ideal.Quotient.mk _ (Ψ.Φ s₂)) ∧
      (∀ x ∈ c''.A, ∃ (a : c₁.A) (n : ℕ), x * (fA : K) ^ n = (a : K)) ∧
      IsLocalizationModPMonomial c₁.C ι fS

def LiftExtendsAlongRefinement : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (p : ℕ) [Fact p.Prime]
  {π : IdealSheaf k K} {U : PointSpace k K} (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {mt : ℕ} (t : Fin mt → k) (ι' : K →ₐ[k] K') (c₁ c'' : ZariskiChart p π U) (ι : c₁.S →+* c''.S)
  (e : Fin c''.n ≃ Fin c₁.n) (fA : c₁.A) (fS : c₁.S), IsRefinement c₁.C c''.C ι e →
  Ideal.Quotient.mk _ fS = c₁.fch.ι fA →
  (∀ (a : c₁.A) (s₁ : c₁.S), Ideal.Quotient.mk _ s₁ = c₁.fch.ι a →
    ∃ a'' : c''.A, (a'' : K) = (a : K) ∧ c''.fch.ι a'' = Ideal.Quotient.mk _ (ι s₁)) →
  (∀ x ∈ c''.A, ∃ (a : c₁.A) (n : ℕ), x * (fA : K) ^ n = (a : K)) →
  ∀ (P : UntiltPoint Vp k K' t) (j : c₁.S →+* WittVector p O) (τ : Fin c₁.n → O), IsChartLift c₁ ι' P j τ → IsUnit (j fS) →
    ∃ j'' : c''.S →+* WittVector p O, IsChartLift c'' ι' P j'' (τ ∘ e) ∧ j''.comp ι = j ∧
      Vp.v (∏ l, (τ ∘ e) l ^ c''.C.α l) = Vp.v (∏ l, τ l ^ c₁.C.α l)

def ExistsMatrixFractionModPMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] {π : IdealSheaf k K} {U : PointSpace k K}
  (c₁ c'' : ZariskiChart p π U) (ι : c₁.S →+* c''.S) (fA : c₁.A) (fS : c₁.S) (RB : Subalgebra k K), RB ∈ spec c₁.A →
  IsUnitIn RB (fA : K) → Ideal.Quotient.mk _ fS = c₁.fch.ι fA → IsLocalizationModPMonomial c₁.C ι fS →
  ∀ {a b : ℕ} (Y : Matrix (Fin a) (Fin b) c''.S),
    ∃ (h : c₁.S) (Jb : Matrix (Fin a) (Fin b) c₁.S) (h' : c₁.S) (hA : c₁.A), h = fS * h' ∧
      Ideal.Quotient.mk _ h' = c₁.fch.ι hA ∧ IsUnitIn RB (hA : K) ∧
      ∀ i l, ι (Jb i l) - ι h * Y i l ∈ Ideal.span {(p : c''.S), ι c₁.C.monomial}
end

section
variable (k : Type u) [CommRing k]

def ExistsCommonBasePoint : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {mt : ℕ} (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K'), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsWittBase p red t →
  ∀ (R₁ R₂ R : Subalgebra k K') (D₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R₁) (D₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R₂),
    R ∈ spec D₁.c.A → R ∈ spec D₂.c.A → (1 : K') ∉ pullback X'.F.X X'.F.π R →
    ∃ RB : Subalgebra k K, RB ∈ spec D₁.cB.A ∧ RB ∈ spec D₂.cB.A ∧ (1 : K) ∉ F₀.π RB ∧
      (∀ x ∈ RB, algebraMap K K' x ∈ R) ∧ (∀ x ∈ RB, IsUnitIn R (algebraMap K K' x) → IsUnitIn RB x)

def ExistsBaseTransitionOfChartEstimates [IsLocalRing k] : Prop :=
  ExistsCommonBasePoint k → LogCoordIsMonomialTimesUnit k → ExistsLogLiftOnRefinement k → LiftExtendsAlongRefinement k → ExistsMatrixFractionModPMonomial k →
  (∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n₁ n₂ n'' : ℕ) (S₁ S₂ S'' : Type u) [CommRing S₁] [CommRing S₂] [CommRing S''],
    ChartMoveComparison V n₁ n₂ n'' S₁ S₂ S'') →
  ExistsBaseChartTransitionMatrix k
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
