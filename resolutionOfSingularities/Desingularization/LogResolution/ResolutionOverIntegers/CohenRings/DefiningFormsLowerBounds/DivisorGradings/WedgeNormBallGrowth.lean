import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FirstOrderTaylorExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SchwarzLemmaFormulation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionDistinguished
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartOfLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.WedgeNormLowerBound

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltRingNorm_sum_le (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*} (s : Finset ι)
    (f : ι → UntiltRing V ξ) (B : NNReal) (h : ∀ i ∈ s, untiltRingNorm V ξ (f i) ≤ B) : untiltRingNorm V ξ (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [(UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ 0).2 rfl]; exact bot_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (UntiltFieldNorm.untiltRingNorm_add_le_max V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem wedgeNorm_le_wedgeNorm_castSucc (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n m : ℕ}
    (v : Fin (m + 1) → Fin n → UntiltRing V ξ) :
    wedgeNorm V ξ v ≤ wedgeNorm V ξ (fun k : Fin m => v k.castSucc) := by
  unfold wedgeNorm
  refine Finset.sup_le fun s _ => ?_
  rw [Matrix.det_succ_column _ (Fin.last m)]
  refine untiltRingNorm_sum_le V hξ _ _ _ fun i _ => ?_
  rw [UntiltFieldNorm.untiltRingNorm_mul V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ, UntiltFieldNorm.untiltRingNorm_mul V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ]
  have h1 := UntiltFieldNorm.untiltRingNorm_le_one V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ ((-1 : UntiltRing V ξ) ^ ((i : ℕ) + (Fin.last m : ℕ)))
  have h2 := UntiltFieldNorm.untiltRingNorm_le_one V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ (Matrix.of (fun a b => v b (s a)) i (Fin.last m))
  have h3 : untiltRingNorm V ξ (Matrix.det ((Matrix.of fun a b => v b (s a)).submatrix i.succAbove (Fin.last m).succAbove)) ≤
      Finset.univ.sup fun s' : Fin m → Fin n => untiltRingNorm V ξ (Matrix.det (Matrix.of fun a b => v (Fin.castSucc b) (s' a))) := by
    have := Finset.le_sup (f := fun s' : Fin m → Fin n =>
      untiltRingNorm V ξ (Matrix.det (Matrix.of fun a b => v (Fin.castSucc b) (s' a)))) (Finset.mem_univ (s ∘ i.succAbove))
    convert this using 3
    ext a b
    simp [Fin.succAbove_last]
  calc untiltRingNorm V ξ ((-1) ^ ((i : ℕ) + (Fin.last m : ℕ))) * untiltRingNorm V ξ (Matrix.of (fun a b => v b (s a)) i (Fin.last m)) *
        untiltRingNorm V ξ (Matrix.det ((Matrix.of fun a b => v b (s a)).submatrix i.succAbove (Fin.last m).succAbove))
      ≤ 1 * 1 * Finset.univ.sup fun s' : Fin m → Fin n =>
          untiltRingNorm V ξ (Matrix.det (Matrix.of fun a b => v (Fin.castSucc b) (s' a))) := by gcongr
    _ = _ := by rw [one_mul, one_mul]

theorem wedgeNorm_le_wedgeNorm_castLE (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n : ℕ} :
    ∀ (c m : ℕ) (hm : m ≤ c) (v : Fin c → Fin n → UntiltRing V ξ),
    wedgeNorm V ξ v ≤ wedgeNorm V ξ (fun k : Fin m => v (Fin.castLE hm k)) := by
  intro c
  induction c with
  | zero =>
    intro m hm v
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    exact le_of_eq rfl
  | succ c ih =>
    intro m hm v
    rcases Nat.lt_or_ge c m with h | h
    · obtain rfl : m = c + 1 := le_antisymm hm h
      exact le_of_eq rfl
    · refine (wedgeNorm_le_wedgeNorm_castSucc V hξ v).trans ?_
      exact (ih m h _).trans (le_of_eq rfl)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}

theorem untiltRingNorm_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ) (n : ℕ) :
    untiltRingNorm V ξ (x ^ n) = untiltRingNorm V ξ x ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact UntiltFieldNorm.untiltRingNorm_one V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ
  | succ n ih => rw [pow_succ, UntiltFieldNorm.untiltRingNorm_mul V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ, ih, pow_succ]

theorem linearPartNorm_zero {n : ℕ} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    linearPartNorm V ξ (0 : MvPowerSeries (Fin n) (WittVector p O)) = 0 := by
  unfold linearPartNorm
  refine le_antisymm (Finset.sup_le fun i _ => ?_) bot_le
  rw [map_zero]
  exact le_of_eq (((ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _))

theorem exists_eq_teichmuller_add_mul (hU : MonicPolynomialsHaveRoots V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {N : ℕ} (x : Fin N → WittVector p O) :
    ∃ (b : Fin N → O) (q : Fin N → WittVector p O), ∀ i, x i = WittVector.teichmuller p (b i) + q i * ξ := by
  have hs := ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hU ξ hξ
  have : ∀ i, ∃ b q, x i = WittVector.teichmuller p b + q * ξ := by
    intro i
    obtain ⟨c, hc⟩ := hs (x i)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hc
    exact ⟨c, q, by rw [hq]; ring⟩
  choose b q h using this
  exact ⟨b, q, h⟩

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}

theorem seminorm_ne_zero_of_isUnitIn {P : UntiltPoint V Λ K t} {f : K} (hf : IsUnitIn P.R f) : P.seminorm f ≠ 0 := by
  have hc := ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos hf.1]
  intro h0
  have : P.η ⟨f, hf.1⟩ = 0 := (hc.2.2.2.2.1 _).1 (NNReal.coe_eq_zero.1 h0)
  exact (P.ker ⟨f, hf.1⟩).1 this hf

theorem ballGrowthGe_mono {π : IdealSheaf Λ K} {U : PointSpace Λ K} {fI : IdealSheaf Λ K} {P : UntiltPoint V Λ K t} {c c' : ℝ}
    (h : BallGrowthGe π U fI P c) (hc : c' ≤ c) : BallGrowthGe π U fI P c' := by
  intro r hr0 hr1 ε hε
  obtain ⟨Q, hQ, hv⟩ := h r hr0 hr1 ε hε
  refine ⟨Q, hQ, lt_of_le_of_lt ?_ hv⟩
  have : (0 : ℝ) ≤ r := r.2
  nlinarith

variable {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem seminorm_eq_untiltNorm_of_isChartLift (ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {P : UntiltPoint V Λ K t} {j : ch.S →+* WittVector p O}
    {τ₀ : Fin ch.n → O} (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift ch (AlgHom.id Λ K) P j τ₀)
    (hsp : Ideal.span {j (ch.C.definingEquation p)} = Ideal.span {P.ξ}) (a0 : ch.A) (s0 : ch.S)
    (hs : Ideal.Quotient.mk _ s0 = ch.fch.ι a0) :
    P.seminorm (a0 : K) = untiltNorm V (j (ch.C.definingEquation p)) (j s0) := by
  obtain ⟨h, he⟩ := hl.2.2 a0 s0 hs
  simp only [AlgHom.id_apply] at h he
  have hc := ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos h]
  change ((untiltFieldNorm V P.ξ (P.η ⟨_, h⟩) : NNReal) : ℝ) = _
  rw [← he, hc.2.2.2.2.2.1, hc.1, LogCoordinateNorm.untiltNorm_eq_of_span_eq V hsp]

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem range_fin_append_assoc {α : Type*} {a b c : ℕ} (L : Fin a → α) (Y : Fin b → α) (T : Fin c → α) :
    Set.range (Fin.append (Fin.append L Y) T) = Set.range (Fin.append L (Fin.append Y T)) := by
  rw [Fin.append_assoc]
  exact Function.Surjective.range_comp (fun x => ⟨Fin.cast (Nat.add_assoc _ _ _).symm x, by simp⟩) _

theorem exists_teichmullerEval_ballGrowthGe_wedgeNorm (hB : FrobeniusLiftBase Λ p κ red s t φ) (D : Fin (e + m) → Derivation ℤ Λ Λ) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.IsDualToCoordinates s t D)
    (hSchwarzLemmaOnChart : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.SchwarzLemmaOnChart Λ p κ red s t φ) (hPointwiseLowerBound : PointwiseLinearPartLowerBound Λ p κ red s t φ)
    (hU : IsAdmissibleUntiltField Λ κ V) (hUv : IsNormalVariety U) (ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (fI : IdealSheaf Λ K)
    (P : UntiltPoint V Λ K t) (j : ch.S →+* WittVector p O) (τ₀ : Fin ch.n → O)
    (J : ch.S →+* MvPowerSeries (Fin ch.n) (WittVector p O))
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift ch (AlgHom.id Λ K) P j τ₀) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap ch.C j J)
    (hsp : Ideal.span {j (ch.C.definingEquation p)} = Ideal.span {P.ξ})
    (hxu : IsUnitIn P.R (((∏ i, ch.xA i ^ ch.C.α i : ch.A)) : K))
    {N a c jj : ℕ} (hjj : jj < c) (hn : ch.n + jj = e + m + N + 1 + jj)
    (Lt : Fin (e + m) → ch.S) (Yt : Fin N → ch.S) (Tt : Fin jj → ch.S) (yv : Fin N → ch.A)
    (hLt : ∀ i, Ideal.Quotient.mk _ (Lt i) = ch.fch.ι (algebraMap Λ ch.A (Fin.append s t i)))
    (hYt : ∀ i, Ideal.Quotient.mk _ (Yt i) = ch.fch.ι (yv i))
    (hK : ∀ v : Fin ch.n → ch.S ⧸ Ideal.span {ch.C.definingEquation p},
      (Ideal.Quotient.mk (Ideal.span {ch.C.definingEquation p}) ch.C.monomial) ^ a • v ∈
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivSpanSubmodule (ch.C.definingEquation p) (ch.C.logDerivation Fact.out) (Fin.append Lt (Fin.append Yt Tt)))
    (G : Fin c → MvPolynomial (Fin N) Λ)
    (hv0 : ∀ k : Fin c, k.val < jj → MvPolynomial.aeval yv (G k) = 0)
    (hvP : ∀ k, P.seminorm ((MvPolynomial.aeval yv (G k) : ch.A) : K) = 0) :
    ∃ (jT : Λ →+* WittVector p O) (bst : Fin (e + m) → O) (bs : Fin N → O) (q : Fin c → WittVector p O),
      IsDistinguished V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) ∧
      (∀ i, jT (Fin.append s t i) = WittVector.teichmuller p (bst i)) ∧
      (∀ G' : MvPolynomial (Fin N) Λ, (untiltNorm V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) (teichmullerEval jT bs G') : ℝ) =
        P.seminorm ((MvPolynomial.aeval yv G' : ch.A) : K)) ∧
      (∀ k, teichmullerEval jT bs (G k) = q k * MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) ∧
      (MvPolynomial.aeval yv (G ⟨jj, hjj⟩) = 0 →
        wedgeNorm V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p)))
          (fun k => gradientVector V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) (teichmullerEval jT bs) D (G k) (q k)) = 0) ∧
      ∀ a0 : ch.A, a0 = MvPolynomial.aeval yv (G ⟨jj, hjj⟩) →
        (∀ R ∈ spec ch.A, fI R = spanIn R {(a0 : K)}) →
        BallGrowthGe π U fI P (P.seminorm (((∏ i, ch.xA i ^ ch.C.α i : ch.A)) : K) ^ (a + 1) *
          (wedgeNorm V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p)))
            (fun k => gradientVector V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) (teichmullerEval jT bs) D (G k) (q k)) : ℝ)) := by
  classical
  set ξ := MvPowerSeries.constantCoeff (J (ch.C.definingEquation p)) with hξdef
  have hξ : ξ = j (ch.C.definingEquation p) := hGG.1 _
  have hDξ : IsDistinguished V ξ := hξ ▸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (isDistinguishedSubTeichmuller V) ch.C j τ₀ hl.2.1
  have hN := ChartDistanceProperties.untiltNormIsValuation V ξ hDξ
  have hUntiltFieldIsValued : UntiltFieldIsValued V := hU.2.2.1
  set mkS := Ideal.Quotient.mk (Ideal.span {ch.C.definingEquation p}) with hmkS
  set mkξ := Ideal.Quotient.mk (Ideal.span {ξ}) with hmkξ
  have hFE : FormalEtaleLiftExists.{u} p := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness.formalEtaleLiftExists_of_formalEtaleLiftBijective p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting.formallyEtaleAdicLifting p Fact.out)
  obtain ⟨lam, hlam, hlamt⟩ := hFE Λ (e + m) (Fin.append s t) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasisPair_append_of_frobeniusLiftBase hB) ch.S ch.C.completionIdeal _
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.formalEtaleTarget_completionIdeal_definingEquation ch.C) (ch.fch.ι.comp (algebraMap Λ ch.A)) Lt hLt
  have hlamA : ∀ x : Λ, mkS (lam x) = ch.fch.ι (algebraMap Λ ch.A x) := fun x => RingHom.congr_fun hlam x
  set evS : MvPolynomial (Fin N) Λ →+* ch.S := MvPolynomial.eval₂Hom lam Yt with hevS
  have hevA : ∀ G' : MvPolynomial (Fin N) Λ, mkS (evS G') = ch.fch.ι (MvPolynomial.aeval yv G') := by
    intro G'
    have : mkS.comp evS = ch.fch.ι.comp (MvPolynomial.aeval yv).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x; simp [hevS, hlamA]
      · intro i; simp [hevS, hYt]
    exact RingHom.congr_fun this G'
  have hval0 : ∀ (a0 : ch.A) (s0 : ch.S), mkS s0 = ch.fch.ι a0 → P.seminorm (a0 : K) = untiltNorm V ξ (j s0) := by
    intro a0 s0 hs
    rw [seminorm_eq_untiltNorm_of_isChartLift ch hl hsp a0 s0 hs, hξ]
  obtain ⟨bst, qL, hbst⟩ := exists_eq_teichmuller_add_mul hU.1 hDξ (fun i => j (Lt i))
  obtain ⟨bs, qY, hbs⟩ := exists_eq_teichmuller_add_mul hU.1 hDξ (fun i => j (Yt i))
  obtain ⟨bT, qT, hbT⟩ := exists_eq_teichmuller_add_mul hU.1 hDξ (fun l => j (Tt l))
  replace hbst : ∀ i, j (Lt i) = WittVector.teichmuller p (bst i) + qL i * ξ := hbst
  replace hbs : ∀ i, j (Yt i) = WittVector.teichmuller p (bs i) + qY i * ξ := hbs
  replace hbT : ∀ l, j (Tt l) = WittVector.teichmuller p (bT l) + qT l * ξ := hbT
  obtain ⟨jT, ⟨hjT1, hjT2⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.existsUniqueTeichmullerLiftBase hB O V ξ hDξ (mkξ.comp (j.comp lam)) bst (by
    intro i
    simp only [RingHom.comp_apply, hlamt, hbst i, map_add, map_mul, hmkξ, Ideal.Quotient.mk_singleton_self,
      mul_zero, add_zero])
  have hjT : ∀ x, mkξ (jT x) = mkξ (j (lam x)) := fun x => RingHom.congr_fun hjT1 x
  have hTeich : ∀ G' : MvPolynomial (Fin N) Λ, mkξ (teichmullerEval jT bs G') = mkξ (j (evS G')) := by
    intro G'
    have : mkξ.comp (teichmullerEval jT bs) = mkξ.comp (j.comp evS) := by
      apply MvPolynomial.ringHom_ext
      · intro x; simp [teichmullerEval, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.teichmullerEvalHom, hevS, hjT]
      · intro i
        simp [teichmullerEval, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.teichmullerEvalHom, hevS, hbs i, hmkξ, Ideal.Quotient.mk_singleton_self]
    exact RingHom.congr_fun this G'
  have hval : ∀ G' : MvPolynomial (Fin N) Λ, (untiltNorm V ξ (teichmullerEval jT bs G') : ℝ) =
      P.seminorm ((MvPolynomial.aeval yv G' : ch.A) : K) := by
    intro G'
    rw [hval0 _ (evS G') (hevA G')]
    congr 1
    exact hN.2.2.2.2.2.2.1 _ _ (Ideal.Quotient.eq.1 (hTeich G'))
  have hq : ∀ k, ∃ qk, teichmullerEval jT bs (G k) = qk * ξ := by
    intro k
    have h0 : untiltNorm V ξ (teichmullerEval jT bs (G k)) = 0 := by
      have := hval (G k); rw [hvP k] at this; exact_mod_cast this
    obtain ⟨qk, hqk⟩ := Ideal.mem_span_singleton'.1 ((hN.2.2.2.2.1 _).1 h0)
    exact ⟨qk, hqk.symm⟩
  choose q hq using hq
  have hkerJ : ∀ s0 : ch.S, mkS s0 = 0 → J s0 ∈ Ideal.span {J (ch.C.definingEquation p)} := by
    intro s0 hs0
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hs0)
    rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hNN : ∀ v : Fin ch.n → ch.S ⧸ Ideal.span {ch.C.definingEquation p},
      (Ideal.Quotient.mk (Ideal.span {ch.C.definingEquation p}) ch.C.monomial) ^ a • v ∈
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivSpanSubmodule (ch.C.definingEquation p) (ch.C.logDerivation Fact.out) (Fin.append (Fin.append Lt Yt) Tt) := by
    intro v
    have h := hK v
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivSpanSubmodule at h ⊢
    have hr : (Set.range fun k => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivVector (ch.C.definingEquation p) (ch.C.logDerivation Fact.out)
        (Fin.append (Fin.append Lt Yt) Tt k)) = Set.range fun k => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivVector (ch.C.definingEquation p) (ch.C.logDerivation Fact.out)
        (Fin.append Lt (Fin.append Yt Tt) k) := by
      show Set.range (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivVector (ch.C.definingEquation p) (ch.C.logDerivation Fact.out) ∘ _) =
        Set.range (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.derivVector (ch.C.definingEquation p) (ch.C.logDerivation Fact.out) ∘ _)
      rw [Set.range_comp, Set.range_comp, range_fin_append_assoc]
    rwa [hr]
  have hEt : ∀ i, MvPowerSeries.constantCoeff (J (Fin.append Lt Yt i)) =
      WittVector.teichmuller p (Fin.append bst bs i) + Fin.append qL qY i * j (ch.C.definingEquation p) := by
    intro i
    rw [hGG.1, ← hξ]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hbst i
    · simp only [Fin.append_right]; exact hbs i
  obtain ⟨ψ, hψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.cotangentMatrixCokernelBound p Λ K O V π U ch (e + m + N) jj a (Fin.append Lt Yt) Tt j τ₀ J
    (Fin.append bst bs) (Fin.append qL qY) bT qT hUntiltFieldIsValued hl.2.1 hGG hNN hEt
    (fun l => by rw [hGG.1, ← hξ]; exact hbT l)
  set cc := (Ideal.Quotient.mk (Ideal.span {ξ}) (j ch.C.monomial)) ^ (a + 1) with hcc
  have hxα : mkS ch.C.monomial = ch.fch.ι (∏ i, ch.xA i ^ ch.C.α i) := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow, ch.hx] <;> rfl
  have hvx : P.seminorm (((∏ i, ch.xA i ^ ch.C.α i : ch.A)) : K) = untiltNorm V ξ (j ch.C.monomial) :=
    hval0 _ _ hxα
  have hncc : (untiltRingNorm V ξ cc : ℝ) = P.seminorm (((∏ i, ch.xA i ^ ch.C.α i : ch.A)) : K) ^ (a + 1) := by
    rw [hcc, untiltRingNorm_pow hDξ, UntiltFieldNorm.untiltRingNorm_mk V ξ (ChartDistanceProperties.untiltNormIsValuation V) hDξ, hvx]; push_cast; rfl
  have hcc0 : cc ≠ 0 := by
    intro h0
    have : (untiltRingNorm V ξ cc : ℝ) = 0 := by
      rw [h0, (UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ (ChartDistanceProperties.untiltNormIsValuation V) hDξ 0).2 rfl]; rfl
    rw [hncc] at this
    exact seminorm_ne_zero_of_isUnitIn hxu (pow_eq_zero_iff (Nat.succ_ne_zero a) |>.1 this)
  set JY : MvPolynomial (Fin N) Λ →+* MvPowerSeries (Fin ch.n) (WittVector p O) := J.comp evS with hJY
  have hJYC : ∀ x, JY (MvPolynomial.C x) = (J.comp lam) x := fun x => by simp [hJY, hevS]
  have hxp : (fun i => JY (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.polynomialCoordinates s t N i)) = fun i => J (Fin.append Lt Yt i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.polynomialCoordinates, Fin.append_left, hJYC, hlamt]
    · simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.polynomialCoordinates, Fin.append_right, hJY, hevS]
  have hxp1 : ∀ i, JY (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.polynomialCoordinates s t N (Fin.castAdd N i)) = (J.comp lam) (Fin.append s t i) := by
    intro i
    simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.polynomialCoordinates, Fin.append_left, hJYC]
  have hbsn : (fun i => Fin.append bst bs (Fin.natAdd (e + m) i)) = bs := by
    funext i; simp [Fin.append_right]
  have h0 : ∀ x, MvPowerSeries.constantCoeff ((J.comp lam) x) - jT x ∈ Ideal.span {ξ} := by
    intro x
    rw [RingHom.comp_apply, hGG.1, ← Ideal.Quotient.eq, ← hmkξ, hjT]
  have hLB' : ∀ (g : MvPowerSeries (Fin ch.n) (WittVector p O)) (qg : WittVector p O),
      g - JY (G ⟨jj, hjj⟩) ∈ Ideal.span {J (ch.C.definingEquation p)} → MvPowerSeries.constantCoeff g = qg * ξ →
      untiltRingNorm V ξ cc * wedgeNorm V ξ (fun k : Fin (jj + 1) =>
          gradientVector V ξ (teichmullerEval jT bs) D (G (Fin.castLE hjj k)) (q (Fin.castLE hjj k)))
        ≤ linearPartNorm V ξ (g - algebraMap (WittVector p O) (MvPowerSeries (Fin ch.n) (WittVector p O)) qg * J (ch.C.definingEquation p)) := by
    intro g qg hg hg0
    have h := hPointwiseLowerBound hB D hD O V ch.n N jj c jj hjj (J (ch.C.definingEquation p)) jT (Fin.append bst bs) JY (Fin.append qL qY) bT
      (fun l => J (Tt l)) qT G q g qg ψ cc hUntiltFieldIsValued hDξ hn
      (fun i => by rw [Fin.append_left]; exact hjT2 i)
      (fun i => by rw [congrFun hxp i, hEt i, ← hξ])
      (fun x => by simp only [hxp1, hJYC]; exact taylor_first_order_mem_span_C_sup_sq s t D (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasisPair_append_of_frobeniusLiftBase hB) hD V hDξ jT (J.comp lam) h0 x)
      (fun l => by rw [hGG.1]; exact hbT l)
      (fun k => by rw [hbsn]; exact hq k)
      (fun k hk => hkerJ (evS (G k)) (by rw [hevA, hv0 k hk, map_zero]))
      hg hg0 (by rw [hxp]; exact hψ) hcc0
    rwa [hbsn] at h
  have hmono := wedgeNorm_le_wedgeNorm_castLE V hDξ c (jj + 1) hjj (fun k => gradientVector V ξ (teichmullerEval jT bs) D (G k) (q k))
  refine ⟨jT, bst, bs, q, hDξ, hjT2, hval, hq, ?_, ?_⟩
  · intro hz
    have h1 := hLB' 0 0 (by
      have := hkerJ (evS (G ⟨jj, hjj⟩)) (by rw [hevA, hz, map_zero])
      rw [zero_sub, Ideal.neg_mem_iff]; exact this) (by simp)
    simp only [map_zero, zero_mul, sub_zero] at h1
    rw [linearPartNorm_zero hDξ] at h1
    have hpos : untiltRingNorm V ξ cc ≠ 0 := fun h => hcc0 ((UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ (ChartDistanceProperties.untiltNormIsValuation V) hDξ cc).1 h)
    have h2 : wedgeNorm V ξ (fun k : Fin (jj + 1) => gradientVector V ξ (teichmullerEval jT bs) D (G (Fin.castLE hjj k))
        (q (Fin.castLE hjj k))) = 0 := by
      have := le_antisymm h1 bot_le
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpos
      · exact h
    exact le_antisymm (hmono.trans (le_of_eq h2)) bot_le
  · intro a0 ha0 hfI
    obtain ⟨f0, hf0⟩ := Ideal.Quotient.mk_surjective (ch.fch.ι a0)
    have hP0 : P.seminorm (a0 : K) = 0 := by rw [ha0]; exact hvP _
    have hjf : j f0 ∈ Ideal.span {ξ} := by
      have : untiltNorm V ξ (j f0) = 0 := by
        have h1 := hval0 a0 f0 hf0
        rw [hP0] at h1
        exact_mod_cast h1.symm
      exact (hN.2.2.2.2.1 _).1 this
    obtain ⟨qf, hqf⟩ := Ideal.mem_span_singleton'.1 hjf
    have hg : J f0 - JY (G ⟨jj, hjj⟩) ∈ Ideal.span {J (ch.C.definingEquation p)} := by
      rw [hJY, RingHom.comp_apply, ← map_sub]
      exact hkerJ _ (by rw [map_sub, hf0, hevA, ← ha0, sub_self])
    have h1 := hLB' (J f0) qf hg (by rw [hGG.1, ← hqf])
    have hEll := hSchwarzLemmaOnChart hB K O V π U fI ch P j τ₀ J f0 a0 qf
      (linearPartNorm V (j (ch.C.definingEquation p)) (J f0 - algebraMap (WittVector p O) (MvPowerSeries (Fin ch.n) (WittVector p O)) qf *
        J (ch.C.definingEquation p))) hU hUv hl hGG hf0.symm hfI (by rw [← hqf, hξ]) le_rfl
    rw [← hξ] at hEll
    refine ballGrowthGe_mono hEll ?_
    rw [← hncc]
    have h2 : (untiltRingNorm V ξ cc : ℝ) * (wedgeNorm V ξ (fun k => gradientVector V ξ (teichmullerEval jT bs) D (G k) (q k)) : ℝ) ≤
        (untiltRingNorm V ξ cc : ℝ) * (wedgeNorm V ξ (fun k : Fin (jj + 1) => gradientVector V ξ (teichmullerEval jT bs) D (G (Fin.castLE hjj k))
          (q (Fin.castLE hjj k))) : ℝ) := by
      gcongr
    refine h2.trans ?_
    exact_mod_cast h1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.WedgeNormLowerBound
