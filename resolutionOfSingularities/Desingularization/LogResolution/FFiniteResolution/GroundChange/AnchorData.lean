import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
variable (p : ℕ) (K : Type u) [Field K] (v : Valuation K ℝ≥0)

structure Ground where
  kap : Subfield K
  e : ℕ
  s : Fin e → kap
  pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s
  fg : ∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤
  triv : ∀ c ∈ kap, c ≠ 0 → v c = 1

variable {p K v}

def HasNontrivialValuation (_G : Ground p K v) : Prop := ∃ x : K, v x ≠ 0 ∧ v x ≠ 1

def IsThick (_G : Ground p K v) : Prop := Desingularization.LogResolution.ThickLocalUniformization.IsThick p v

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} {v : Valuation K ℝ≥0}

def extendByZero {n : ℕ} (t : Fin n → K) (m : ℕ) : K := if h : m < n then t ⟨m, h⟩ else 0

variable (k p)

structure GroundFrame (G : Ground p K v) {n : ℕ} (t : Fin n → K) (s e' : ℕ) : Prop where
  vff : HasNontrivialValuation G
  thick : IsThick G
  pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t
  gr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s
  le : s ≤ n
  lay : ∃ e0 d0 r : ℕ, e0 + e' = G.e ∧ s = e0 + d0 + r ∧ s + e' < n ∧
    (∀ i : Fin G.e, (G.s i : K) = if (i : ℕ) < e0 then extendByZero t i else extendByZero t (s + ((i : ℕ) - e0))) ∧
    ∀ c : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K, (∀ ab, c ab ∈ G.kap) → ∀ hc : c ≠ 0,
      v (c.sum fun ab x => x * (∏ i : Fin d0, extendByZero t (e0 + (i : ℕ)) ^ ab.1 i) *
          ∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i) =
        c.support.sup' (Finsupp.support_nonempty_iff.mpr hc)
          fun ab => v (∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i)
  lay6 : ∃ e0 d0 r : ℕ, e0 + e' = G.e ∧ s = e0 + d0 + r ∧ s + e' < n ∧
    (∀ i : Fin G.e, (G.s i : K) = if (i : ℕ) < e0 then extendByZero t i else extendByZero t (s + ((i : ℕ) - e0))) ∧
    (∀ c : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K, (∀ ab, c ab ∈ G.kap) → ∀ hc : c ≠ 0,
      v (c.sum fun ab x => x * (∏ i : Fin d0, extendByZero t (e0 + (i : ℕ)) ^ ab.1 i) *
          ∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i) =
        c.support.sup' (Finsupp.support_nonempty_iff.mpr hc)
          fun ab => v (∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i)) ∧
    ∀ b : Fin r → ℤ, v (∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ b i) = 1 → b = 0

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] {p : ℕ}

def FiberSeriesNearConstant {ι : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} (S : TangentModelData p ι t j) (s e' : ℕ) : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∀ (b : ℕ) (hb : s + b < n), b < e' → j ≤ s + b →
    Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (S.Φ ⟨t ⟨s + b, hb⟩ ^ p ^ S.a, S.pow_mem _⟩) - C (ι (t ⟨s + b, hb⟩ ^ p ^ S.a))) ≤ ρ

end

section
variable {K P : Type u} [Field K] [NormedField P]

variable {p : ℕ} {v : Valuation K ℝ≥0}

structure Anchor (G : Ground p K v) (η : K →+* P) (K' : Subfield P) where
  a : ℕ
  kst : Subfield K
  e0 : ℕ
  e'' : ℕ
  s0 : Fin e0 → kst
  ss : Fin e'' → kst
  pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)
  fin : ∃ S : Finset K, Subfield.closure ((kst : Set K) ∪ (S : Set K)) = ⊤
  triv : ∀ c ∈ kst, c ≠ 0 → ‖η c‖ = 1
  al : kst →+* K'
  al_le : ∀ c, ‖(al c : P)‖ ≤ 1
  al_s0 : ∀ i, (al (s0 i) : P) = η (s0 i)
  ρ : ℝ
  ρ0 : ℝ
  ρ_lt : ρ < 1
  ρ0_lt : ρ0 < 1
  al_ss : ∀ b, ‖η (ss b) - al (ss b)‖ ≤ ρ
  al_lnk : ∀ c : kst, ‖η c - al c‖ ≤ ρ0
  kapq_le : ∀ c ∈ G.kap, c ^ p ^ a ∈ kst
  kst_le_kap : kst ≤ G.kap

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] [IsUltrametricDist P]
  {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0}

structure GroundSetting (p : ℕ) (η : K →ₐ[k] P) (n n' j : ℕ) (G : Ground p K v) extends UltrametricSetting p η n n' j where
  l_eqj : toUltrametricSetting.l = j
  kapG : toUltrametricSetting.an.kap = G.kap

structure HullSetting (p : ℕ) (η : K →ₐ[k] P) (n n' j m : ℕ) (G : Ground p K v) extends GroundSetting p η n n' j G where
  big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P
  H : PolydiscHull η ⊤ B₀ m
  lift : Fin n ⊕ Fin n' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P
  lift_int : ∀ a, CoeffNormLeOne (lift a) ∧ constantCoeff (lift a) = 0
  lift_L : ∀ h : K, subst lift (taylor ⟨η h, L_le h⟩) = H.ex ⟨h, trivial⟩
  lift_st : ∀ i, subst lift (st i) = (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  indep : ∃ y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P,
    (∀ l, y l ∈ Submodule.span K' (Set.range H.ex) ∧ CoeffNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G)
  nK : n = j + m
  ysep : ∃ y : Fin m → K, Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)

def HullSetting.CountableFiberComponents {m : ℕ} {G : Ground p K v} (T : HullSetting p η n n' j m G) : Prop :=
  ∀ E : BigIsometricExtension k P, ∃ S : Set (K →ₐ[k] E.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E.Q,
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E.i (η h)) Q → (∀ h ∈ T.B₀, Q h = E.i (η h)) → ∃ Q' ∈ S, ∃ g : E.Q ≃ₐ[k] E.Q,
      Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (E.i (η h)) = Q' h) ∧ ∃ z : Fin m → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧
        ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)))

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
