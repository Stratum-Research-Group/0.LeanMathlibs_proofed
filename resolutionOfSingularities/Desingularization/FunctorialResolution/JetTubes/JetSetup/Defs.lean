import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

noncomputable section

structure JetSetup (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] where
  jetData : JetPresentation (powerSubalgebra k Q.baseIdeal q)
  truncatedJetMap : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m
  jetElements : Fin jetData.rank → K
  isJetOf : Q.IsJetBasis q m truncatedJetMap jetData jetElements
  presented : Q.IsPresentedInDegree jetData.degreeBound
  reesAlgebra_fg : Q.bigradedAlgebra.FG
  ideal_isRadical : Q.baseIdeal.IsRadical
  truncatedJetMap_pow : ∀ x : A, truncatedJetMap ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal q x⟩ = Ideal.Quotient.mk _ (x ^ q)
  t_dvd_of_mem_ideal : ∀ (Λ : Type u) [CommRing Λ] (P : Q.FibrePoint Λ) (liftedCoordinates : Λ), P.HasParameter liftedCoordinates → ∀ a ∈ Q.baseIdeal, liftedCoordinates ∣ P.eval (algebraMap A Q.bigradedAlgebra a)
  jetLift : powerSubalgebra k Q.baseIdeal q →ₐ[k] A
  jetLift_spec : ∀ c, Ideal.Quotient.mk (Q.baseIdeal ^ m) (jetLift c) = truncatedJetMap c
  dim : ℕ
  etaleCoordinates : Fin dim → powerSubalgebra k Q.baseIdeal q
  etaleCoordinates_etale : @Algebra.Etale (MvPolynomial (Fin dim) k) (powerSubalgebra k Q.baseIdeal q) _ _ (MvPolynomial.aeval etaleCoordinates).toRingHom.toAlgebra
  groupoidIdeal : Ideal (FrameGroupoidRing k (powerSubalgebra k Q.baseIdeal q) jetData.rank)
  f₀ : powerSubalgebra k Q.baseIdeal q
  f₀_ne : f₀ ≠ 0
  sE_smooth : (sourceAway k (powerSubalgebra k Q.baseIdeal q) jetData.rank groupoidIdeal f₀).Smooth
  tE_smooth : (targetAway k (powerSubalgebra k Q.baseIdeal q) jetData.rank groupoidIdeal f₀).Smooth
  gpd : IsSubgroupoidAway k (powerSubalgebra k Q.baseIdeal q) jetData.rank f₀ (separablePart k (powerSubalgebra k Q.baseIdeal q) jetData.rank groupoidIdeal)
  hasTheta : ContainsWeightedTorus k (powerSubalgebra k Q.baseIdeal q) jetData.rank (fun i => (jetData.degree i).1 + (jetData.degree i).2) (separablePart k (powerSubalgebra k Q.baseIdeal q) jetData.rank groupoidIdeal)
  thComm : ActionCommutes k (powerSubalgebra k Q.baseIdeal q) jetData.rank (fun i => (jetData.degree i).2) groupoidIdeal
  exists_groupoid_point : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (x : FrameGroupoidRing k (powerSubalgebra k Q.baseIdeal q) jetData.rank →+* Λ),
    IsPointOf (separablePart k (powerSubalgebra k Q.baseIdeal q) jetData.rank groupoidIdeal) x → ∃ ε : jetData.BasisChange Λ, ε.source = pointSource x ∧ ε.target = pointTarget x ∧ ε.matrix = pointMatrix x
  f : powerSubalgebra k Q.baseIdeal q
  L : ℕ
  N : ℕ
  n₀ : ℤ
  ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables jetData.rank) k)
  quotientIdealI : Ideal (MvPolynomial (Fin L) k)
  quotientIdealA : Ideal (MvPolynomial (Fin L) k)
  κ : Fin L → MvPolynomial (Fin jetData.rank × Fin jetData.rank) (powerSubalgebra k Q.baseIdeal q)
  coefficientMap : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) jetData.rank f
  quotient : QuotientConditions k (powerSubalgebra k Q.baseIdeal q) jetData.rank (fun i => (jetData.degree i).2) groupoidIdeal f₀ f L N n₀ ρ quotientIdealI quotientIdealA κ coefficientMap
  fittingExponent : ℕ
  innerBound : ℕ
  M : ℕ
  innerBound_le : innerBound ≤ M
  m_eq : m = 2 * M
  m_le_q : m ≤ q
  perfectField : PerfectField k
  p : ℕ
  p_prime : Fact p.Prime
  charP : CharP k p
  e : ℕ
  q_eq : q = p ^ e
  finiteType : Algebra.FiniteType k A
  isReduced : IsReduced A
  ideal_isPrime : Q.baseIdeal.IsPrime
  smooth_quotient : Algebra.Smooth k (A ⧸ Q.baseIdeal)
  liftedCoordinates : Fin dim → A
  liftedCoordinates_etale : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (liftedCoordinates i)) :
    MvPolynomial (Fin dim) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale
  etaleCoordinates_eq : ∀ i, etaleCoordinates i = ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal q (liftedCoordinates i)⟩
  isUnit_jetLift_f : IsUnit (jetLift f)
  relativeDim : ℕ
  h₃ : ℕ
  tubeLevel : ℕ
  consts : Desingularization.FunctorialResolution.FormalTubes.AdmissibleExponents fittingExponent h₃ innerBound M tubeLevel
  tubeLevel_bound : 4 * M + 2 * fittingExponent ≤ tubeLevel
  quotientStable : Desingularization.FunctorialResolution.GroupoidQuotient.IsStablePair ρ quotientIdealI quotientIdealA

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

abbrev ParameterRing : Type u := MvPolynomial (Option (Fin S.L ⊕ Fin S.jetData.rank)) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)

variable {Λ : Type u} [CommRing Λ] [Algebra k Λ]

abbrev ofFraction (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) : S.ParameterRing := MvPolynomial.C z

def baseMap (ξ : S.ParameterRing →ₐ[k] Λ) : powerSubalgebra k Q.baseIdeal q →ₐ[k] Λ :=
  ξ.comp ((IsScalarTower.toAlgHom k (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) S.ParameterRing).comp
    (IsScalarTower.toAlgHom k (powerSubalgebra k Q.baseIdeal q) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)))

def groupMatrix (ξ : S.ParameterRing →ₐ[k] Λ) : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ :=
  Matrix.of fun i j => ξ (S.ofFraction (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
    (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X (some (i, j)))))

def tValue (ξ : S.ParameterRing →ₐ[k] Λ) : Λ := ξ (MvPolynomial.X none)

def aValues (ξ : S.ParameterRing →ₐ[k] Λ) : Fin S.L → Λ := fun l => ξ (MvPolynomial.X (some (Sum.inl l)))

def xValues (ξ : S.ParameterRing →ₐ[k] Λ) : Fin S.jetData.rank → Λ := fun j => ξ (MvPolynomial.X (some (Sum.inr j)))

def coefficientMapValues (ξ : S.ParameterRing →ₐ[k] Λ) : Fin S.L → Λ := fun l => ξ (S.ofFraction (S.coefficientMap (MvPolynomial.X l)))

def uValues (ξ : S.ParameterRing →ₐ[k] Λ) : Fin S.jetData.rank → Λ := Matrix.vecMul (S.xValues ξ) (S.groupMatrix ξ)⁻¹

def constantValues (ξ : S.ParameterRing →ₐ[k] Λ) : Fin S.L → Λ := fun l => S.coefficientMapValues ξ l + S.tValue ξ ^ S.M * S.aValues ξ l

def pointValues (ξ : S.ParameterRing →ₐ[k] Λ) : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → Λ :=
  Sum.elim (S.constantValues ξ) (Sum.elim (fun _ => S.tValue ξ) (S.xValues ξ))

def actOnPoint (g₀ : GL (Fin S.jetData.rank) Λ) (u v : Λˣ) (t₁ : Fin S.L → Λ) (tx : Fin S.jetData.rank → Λ)
    (P : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → Λ) : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → Λ :=
  Sum.elim ((representationEval S.ρ g₀ u v).mulVec (P ∘ Sum.inl) + ((u : Λ) * P (Sum.inr (Sum.inl ()))) ^ S.M • t₁)
    (Sum.elim (fun _ => (u : Λ) * P (Sum.inr (Sum.inl ())))
      (Matrix.vecMul (P ∘ Sum.inr ∘ Sum.inr) ((g₀⁻¹ : GL (Fin S.jetData.rank) Λ) : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ) +
        ((u : Λ) * P (Sum.inr (Sum.inl ()))) ^ S.M • tx))

def InFormalFiber (x₀ : Fin S.jetData.rank → Λ) (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (t : Λ) : Prop :=
  ∃ lam : S.jetData.AlgebraPoint Λ σ, lam.coords = x₀ ∧
    ∀ i n n', S.jetData.degree i = (n, n' + 1) → ∑ l, σ (S.jetData.levelMap i l) * x₀ l = t * x₀ i

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
