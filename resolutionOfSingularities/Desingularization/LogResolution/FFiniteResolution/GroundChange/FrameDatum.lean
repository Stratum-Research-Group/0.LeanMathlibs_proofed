import Desingularization.LogResolution.FFiniteResolution.GroundChange.DescentLevel
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] [IsUltrametricDist P]
  {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0} {G : Ground p K v}

structure CoeffFrame (T : GroundSetting p η n n' j G) where
  M : ℕ
  h : Fin M → K
  A : Matrix (Fin M) (Fin M) P
  A_mem : ∀ a l, A a l ∈ T.K'
  diag : ∀ a, A a a ∈ T.P₀ ∧ A a a ≠ 0
  tri : ∀ a l, a < l → A a l = 0
  one : ∃ a : Fin M, (a : ℕ) = 0 ∧ h a = 1
  x : Fin M → P
  x_eq : ∀ a, x a = ∑ l, A a l * η (h l)
  x_le : ∀ a, ‖x a‖ ≤ 1
  orth : ∀ c : Fin M → P, (∀ a, c a ∈ T.K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * x b‖
  aff : ∀ y ∈ T.toUltrametricSetting.adjoinRangeClosure, ∃ c : MvPowerSeries (Fin M) P, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, coeff I c ∈ T.K' ∧ ‖coeff I c‖ ≤ ‖y‖) ∧
    Desingularization.NonarchimedeanAnalysis.evalTsum x c = y
  gen : True
  N : ℕ
  rel : ∀ G : MvPolynomial (Fin M) P, (∀ I, G.coeff I ∈ T.K' ∧ ‖G.coeff I‖ ≤ 1) →
    ‖MvPolynomial.eval x G‖ < 1 → ∃ (r : ℕ) (R H : Fin r → MvPolynomial (Fin M) P),
      (∀ s I, (R s).coeff I ∈ T.K' ∧ ‖(R s).coeff I‖ ≤ 1 ∧ (H s).coeff I ∈ T.K' ∧ ‖(H s).coeff I‖ ≤ 1) ∧
      (∀ s, (R s).totalDegree ≤ N ∧ ‖MvPolynomial.eval x (R s)‖ < 1) ∧
      ∀ I, ‖(G - ∑ s, H s * R s).coeff I‖ < 1
  M1 : ℕ
  h1 : Fin M1 → K
  a : Matrix (Fin M1) (Fin M) P
  a_mem : ∀ r l, a r l ∈ T.K'
  a_eq : ∀ r, η (h1 r) = ∑ l, a r l * η (h l)
  tb_mem : ∀ i, ∃ r, h1 r = T.tb i
  ss_mem : ∀ b, (∃ l, h l = T.an.ss b) ∨ ∃ r, h1 r = T.an.ss b
  Aring : Subring K
  Aring_eq : Aring = Subring.closure ((T.an.kst : Set K) ∪ Set.range h ∪ Set.range h1)
  frac : ∀ g : K, ∃ c ∈ Aring, ∃ d ∈ Aring, d ≠ 0 ∧ g = c / d
  ypb : ∃ (my : ℕ) (y : Fin my → K), (∀ i, y i ∈ Aring) ∧ ∀ g ∈ Aring, ∃! r : (Fin T.l ⊕ Fin my → Fin p) → K,
    (∀ I, r I ∈ Aring) ∧ g = ∑ I, monomial p (Sum.elim T.tb y) I * r I ^ p
  nf : ℕ
  f : Fin nf → MvPolynomial (Fin M ⊕ Fin M1) T.an.kst
  f_ker : ∀ F : MvPolynomial (Fin M ⊕ Fin M1) T.an.kst,
    MvPolynomial.eval₂ T.an.kst.subtype (Sum.elim h h1) F = 0 ↔ F ∈ Ideal.span (Set.range f)

structure FrameDatum {T : GroundSetting p η n n' j G} (F : CoeffFrame T) where
  Fr : FrobeniusFiniteFrame p T.K' T.an.kst
  em : Fr.m = F.M
  ej : Fr.j = j
  P_eq : ∀ x : T.K', x ∈ Fr.P ↔ (x : P) ∈ T.P₀
  u_eq : ∀ i, Fr.u i = T.u (Fin.cast ej i)
  M_eq : ∀ a l, (Fr.M a l : P) = F.A (Fin.cast em a) (Fin.cast em l)
  Ibar_eq : Fr.ReducedIdealEqWithUnit
  e0_eq : Fr.e0 = T.an.e0
  e''_eq : Fr.e'' = T.an.e''
  s0_eq : ∀ i, Fr.s0 (Fin.cast e0_eq.symm i) = T.an.s0 i
  ss_eq : ∀ b, Fr.ss (Fin.cast e''_eq.symm b) = T.an.ss b
  al_eq : ∀ c, Fr.al c = T.an.al c
  M1_eq : Fr.M1 = F.M1
  a_eq : ∀ r l, (Fr.a r l : P) = F.a (Fin.cast M1_eq r) (Fin.cast em l)
  nf_eq : Fr.nf = F.nf
  normal : ∀ c : MvPowerSeries (Fin Fr.m) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted c →
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => F.x (Fin.cast em l)) (MvPowerSeries.map T.K'.subtype c) = 0 → Fr.MemIdealRelationsAtZeroWithUnit c
  f_eq : ∀ i, Fr.f i = MvPolynomial.rename (Sum.map (Fin.cast em.symm) (Fin.cast M1_eq.symm)) (F.f (Fin.cast nf_eq i))
  dg_eq : Fr.dg = F.N
  rho_eq : Fr.ρ = T.an.ρ
  nt_eq : Fr.nt = j
  t_idx : ∀ i, F.h1 (Fin.cast M1_eq (Fr.tIdx i)) = T.tb (Fin.cast (nt_eq.trans T.l_eqj.symm) i)
  ss_idx : ∀ b, Sum.elim F.h F.h1 (Sum.map (Fin.cast em) (Fin.cast M1_eq) (Fr.ssIdx b)) = (T.an.ss (Fin.cast e''_eq b) : K)
  mt_eq : j + Fr.mτ = n

def FrameDatum.IsWound {T : GroundSetting p η n n' j G} {F : CoeffFrame T} (Δ : FrameDatum F) : Prop := Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsWound Δ.Fr.Ibar

end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def NotWoundAtLastCoordinate : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ n _ j hj} s _ Y => j = s → j < n →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → ¬ Δ.IsWound

def PolyActOfLargeTranscendence : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (G : Ground p K v), HasNontrivialValuation G → IsThick G →
    IsNormalized G → ((Desingularization.rationalRank v + Desingularization.residueTrdeg G.kap v : ℕ) : Cardinal.{u}) < Algebra.trdeg G.kap K → HasPolynomialFamily p v

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
