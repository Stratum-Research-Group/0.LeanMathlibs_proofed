import LargeCharacteristic.Mixed.LogStage.Stage
import LargeCharacteristic.Mixed.GoodSet
import LargeCharacteristic.BlowUp.Cartier
import LargeCharacteristic.CharZero.PhaseTwoPlusTFacts
import LargeCharacteristic.Excellent.Stage.Chain

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace LargeCharacteristic.Mixed

variable {X : Scheme.{u}}

private theorem logPhaseTwo_mem_basicOpen_iff {U : X.Opens} (hU : IsAffineOpen U) (y : U)
    (s : Γ(X, U)) : (y : X) ∈ X.basicOpen s ↔ s ∉ (hU.primeIdealOf y).asIdeal := by
  let := X.presheaf.algebra_section_stalk y
  have := hU.isLocalization_stalk y
  rw [Scheme.mem_basicOpen X s y y.2]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ (hU.primeIdealOf y).asIdeal s

private theorem logPhaseTwo_exists_point {V : X.Opens} (hV : IsAffineOpen V)
    (x : Ideal Γ(X, V)) [hx : x.IsPrime] : ∃ y : V, (hV.primeIdealOf y).asIdeal = x := by
  let P : Spec Γ(X, V) := (⟨x, hx⟩ : PrimeSpectrum Γ(X, V))
  have hmem : hV.fromSpec P ∈ (V : Set X) := by
    have h : hV.fromSpec P ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
    rwa [hV.range_fromSpec] at h
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h1 := hV.fromSpec_primeIdealOf ⟨_, hmem⟩
  have h2 : hV.primeIdealOf ⟨_, hmem⟩ = P :=
    hV.fromSpec.isOpenEmbedding.injective h1
  rw [h2]

private theorem logPhaseTwo_homog {R : Type*} [CommRing R] {r : ℕ} (st : AffineStage R r) (c : R) :
    ((algebraMap R st.algebra c : st.algebra) : Laurent R r).IsHomogeneousOfDegree 0 := by
  intro m hm
  show (algebraMap R (Laurent R r) c).coeff m = 0
  simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single, Ne.symm hm]

private theorem logPhaseTwo_S8 (Kb : X.IdealSheafData) (hKb : IsEffectiveCartier Kb) (st : Stage X)
    (U : X.affineOpens) : (st.affine U).S8 (Kb.ideal U) := by
  intro q hq
  have := hq.1
  obtain ⟨x, hx⟩ := logPhaseTwo_exists_point U.2
    (q.comap (algebraMap Γ(X, U) (st.affine U).algebra))
  obtain ⟨s, hxs, f', hKf, -⟩ :=
    LargeCharacteristic.BlowUp.IsEffectiveCartier.exists_basicOpen hKb U (x : X) x.2
  have hsq : s ∉ q.comap (algebraMap Γ(X, U) (st.affine U).algebra) := by
    rw [← hx]
    exact (logPhaseTwo_mem_basicOpen_iff U.2 x s).mp hxs
  have inst := U.2.isLocalization_basicOpen s
  have hmap : (Kb.ideal U).map (algebraMap Γ(X, U) Γ(X, X.basicOpen s)) =
      Kb.ideal (X.affineBasicOpen s) := Kb.map_ideal_basicOpen U s
  have hf' : f' ∈ (Kb.ideal U).map (algebraMap Γ(X, U) Γ(X, X.basicOpen s)) := by
    rw [hmap, hKf]
    exact Ideal.mem_span_singleton_self f'
  obtain ⟨⟨⟨g₀, hg₀mem⟩, ⟨_, n, rfl⟩⟩, hg₀⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) Γ(X, X.basicOpen s)).mp hf'
  have hunit : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen s) (s ^ n)) :=
    IsLocalization.map_units Γ(X, X.basicOpen s) (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
  have hKg : Kb.ideal (X.affineBasicOpen s) =
      Ideal.span {algebraMap Γ(X, U) Γ(X, X.basicOpen s) g₀} := by
    have hg₀' : (show Γ(X, X.basicOpen s) from f') *
        algebraMap Γ(X, U) Γ(X, X.basicOpen s) (s ^ n) =
        algebraMap Γ(X, U) Γ(X, X.basicOpen s) g₀ := hg₀
    rw [hKf, ← hg₀']
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  refine ⟨g₀, hg₀mem, fun a ha => ?_⟩
  have ha' : algebraMap Γ(X, U) Γ(X, X.basicOpen s) a ∈
      Ideal.span {algebraMap Γ(X, U) Γ(X, X.basicOpen s) g₀} := by
    rw [← hKg, ← hmap]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
  obtain ⟨⟨c₀, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) c
  have hspec := IsLocalization.mk'_spec Γ(X, X.basicOpen s) c₀
    (⟨s ^ m, m, rfl⟩ : Submonoid.powers s)
  have key : algebraMap Γ(X, U) Γ(X, X.basicOpen s) (s ^ m * a) =
      algebraMap Γ(X, U) Γ(X, X.basicOpen s) (c₀ * g₀) := by
    simp only [map_mul]
    linear_combination (-(algebraMap Γ(X, U) Γ(X, X.basicOpen s) (s ^ m))) * hc +
      algebraMap Γ(X, U) Γ(X, X.basicOpen s) g₀ * hspec
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers s) Γ(X, X.basicOpen s)).mp key
  refine ⟨0, algebraMap Γ(X, U) (st.affine U).algebra (s ^ k * s ^ m),
    algebraMap Γ(X, U) (st.affine U).algebra (s ^ k * c₀), logPhaseTwo_homog _ _,
    logPhaseTwo_homog _ _, ?_, ?_⟩
  · intro hmem
    apply hsq
    rw [Ideal.mem_comap]
    have hpow : algebraMap Γ(X, U) (st.affine U).algebra s ^ (k + m) ∈ q := by
      rw [← map_pow, pow_add]
      exact hmem
    exact hq.1.mem_of_pow_mem _ hpow
  · rw [← map_mul, ← map_mul]
    congr 1
    linear_combination hk

theorem logPhaseTwo_isPhaseTwo {d : ℕ} (hX : ExcellentHypotheses d X) (U₀ : X.Opens)
    (Kb : X.IdealSheafData) (hKb : IsEffectiveCartier Kb) (hsupp : ∀ x, x ∈ Kb.support ↔ x ∉ U₀)
    (st : Stage X) (hst : IsLogPhaseTwo st (U₀ : Set X) (goodSetBad U₀)) :
    st.IsPhaseTwo (U₀ : Set X) Kb := by
  have hrad : goodSetBad U₀ = Kb.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    unfold goodSetBad
    congr 1
    ext x
    exact (hsupp x).symm
  intro U
  obtain ⟨h1, h2, h3, h4, h6, h7⟩ := hst U
  refine ⟨h1, h2, h3, h4, h6, ?_, logPhaseTwo_S8 Kb hKb st U⟩
  intro q hq hτ hle
  have := hq.1
  apply h7 q hq hτ
  rw [hrad]
  exact (Ideal.IsPrime.radical_le_iff inferInstance).mpr hle

end LargeCharacteristic.Mixed

namespace LargeCharacteristic.AffineStage.StageFiltration

open LaurentPolynomial

variable {R : Type u} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)

set_option maxHeartbeats 2000000 in
open Classical in

private theorem phaseTwoMixed_plusTLocal_main (M j : ℕ) (hM : 1 ≤ M)
    (qp : Ideal D.plus) [qp.IsPrime] (hT : D.plusT ∈ qp)
    (hreg : IsRegularLocalRing (Localization.AtPrime (qp.comap D.includeBase)))
    {e : ℕ} (t : Fin e → st.algebra) (a : Fin e → ℕ)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) =
      maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)))
    (hdim : ringKrullDim (Localization.AtPrime (qp.comap D.includeBase)) = ((e : ℕ∞) : WithBot ℕ∞))
    (hFF : ∀ i : ℤ, (D.FF i).map
        (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y})
    (ι : ∀ j', st.tauElem j' ∈ qp.comap D.includeBase → Fin e)
    (hι : ∀ j' (hj' : st.tauElem j' ∈ qp.comap D.includeBase),
      t (ι j' hj') = st.tauElem j' ∧ a (ι j' hj') = D.eps j')
    (hιinj : ∀ j₁ j₂ (h₁ : st.tauElem j₁ ∈ qp.comap D.includeBase)
      (h₂ : st.tauElem j₂ ∈ qp.comap D.includeBase), ι j₁ h₁ = ι j₂ h₂ → j₁ = j₂)
    (hPolyQuot : ∀ (O : Type u) [CommRing O] [IsRegularLocalRing O] {e : ℕ} (t : Fin e → O),
      Ideal.span (Set.range t) = maximalIdeal O → ringKrullDim O = ((e : ℕ∞) : WithBot ℕ∞) →
      ∀ (a : Fin e → ℕ), ∃ φ : MvPolynomial {i // 0 < a i} (O ⧸ Ideal.span (t '' {i | 0 < a i})) ≃+*
        (plusTLocal_adjoin t a ⧸ Ideal.span {(⟨LaurentPolynomial.T 1, plusTLocal_adjoin_T_mem t a⟩ :
          plusTLocal_adjoin t a)}),
        (∀ x : O, φ (MvPolynomial.C (Ideal.Quotient.mk _ x)) =
          Ideal.Quotient.mk _ (algebraMap O (plusTLocal_adjoin t a) x)) ∧
        ∀ i : {i // 0 < a i}, φ (MvPolynomial.X i) =
          Ideal.Quotient.mk _ (⟨_, plusTLocal_adjoin_gen_mem t a i⟩ : plusTLocal_adjoin t a))
    (hLocPoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {a : ℕ} (t : Fin a → A),
      Ideal.span (Set.range t) = maximalIdeal A → ((a : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A →
      ∀ {s : ℕ} (Q : Ideal (MvPolynomial (Fin s) A)) [Q.IsPrime],
      Q.comap MvPolynomial.C = maximalIdeal A →
      IsRegularLocalRing (Localization.AtPrime Q) ∧
        ∀ (α : Fin a → Localization.AtPrime Q) (β : Fin s → Localization.AtPrime Q),
          ∑ i, α i * algebraMap (MvPolynomial (Fin s) A) (Localization.AtPrime Q) (MvPolynomial.C (t i)) +
              ∑ k ∈ Finset.univ.filter (fun k => MvPolynomial.X k ∈ Q),
                β k * algebraMap (MvPolynomial (Fin s) A) (Localization.AtPrime Q) (MvPolynomial.X k) ∈
            maximalIdeal (Localization.AtPrime Q) ^ 2 →
          (∀ i, α i ∈ maximalIdeal (Localization.AtPrime Q)) ∧
            ∀ k, MvPolynomial.X k ∈ Q → β k ∈ maximalIdeal (Localization.AtPrime Q)) :
    IsRegularLocalRing (Localization.AtPrime qp ⧸
        Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}) ∧
      ∀ α : Fin r → Localization.AtPrime qp ⧸
          Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT},
        (∑ j' ∈ Finset.univ.filter
            (fun j' => D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp),
          α j' * Ideal.Quotient.mk _ (algebraMap D.plus (Localization.AtPrime qp)
            (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))))) ∈
          ((maximalIdeal (Localization.AtPrime qp)).map
            (Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}))) ^ 2 →
        ∀ j', D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp →
          α j' ∈ (maximalIdeal (Localization.AtPrime qp)).map
            (Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT})) := by
  have := hreg
  obtain ⟨φ, hφC, hφX⟩ := hPolyQuot (Localization.AtPrime (qp.comap D.includeBase)) (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) hspan hdim a
  let _ := (D.plusTLocal_psiA (qp.comap D.includeBase) t a hFF).toAlgebra
  have := D.plusTLocal_isLocalization (qp.comap D.includeBase) t a hFF
  have hdisj : Disjoint (((qp.comap D.includeBase).primeCompl.map D.includeBase : Submonoid D.plus) :
      Set D.plus) (qp : Set D.plus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    exact hs h
  have hTalg : algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) D.plusT = ⟨LaurentPolynomial.T 1, plusTLocal_adjoin_T_mem _ a⟩ :=
    D.plusTLocal_psiA_plusT (qp.comap D.includeBase) t a hFF
  have hTeq : Ideal.span {(⟨LaurentPolynomial.T 1, plusTLocal_adjoin_T_mem _ a⟩ : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a)} = (Ideal.span {algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) D.plusT}) :=
    (congrArg (fun z => Ideal.span ({z} : Set _)) hTalg).symm
  have hφC' : ∀ o : Localization.AtPrime (qp.comap D.includeBase), (φ.trans (Ideal.quotEquivOfEq hTeq)) (MvPolynomial.C (Ideal.Quotient.mk _ o)) =
      Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) D.plusT}) (algebraMap (Localization.AtPrime (qp.comap D.includeBase)) (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) o) := fun o =>
    (RingEquiv.trans_apply _ _ _).trans
      ((congrArg (Ideal.quotEquivOfEq hTeq) (hφC o)).trans (Ideal.quotEquivOfEq_mk hTeq _))
  have hφX' : ∀ i : {i // 0 < a i}, (φ.trans (Ideal.quotEquivOfEq hTeq)) (MvPolynomial.X i) =
      Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) D.plusT}) (⟨_, plusTLocal_adjoin_gen_mem _ a i⟩ : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) := fun i =>
    (RingEquiv.trans_apply _ _ _).trans
      ((congrArg (Ideal.quotEquivOfEq hTeq) (hφX i)).trans (Ideal.quotEquivOfEq_mk hTeq _))
  have hAbloc : IsLocalRing (Localization.AtPrime (qp.comap D.includeBase) ⧸ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) '' {i | 0 < a i})) := quotientParameters_isLocalRing _ hspan a
  have hOnoeth : IsNoetherianRing (Localization.AtPrime (qp.comap D.includeBase)) := hreg.toIsNoetherian
  have hAbnoeth : IsNoetherianRing (Localization.AtPrime (qp.comap D.includeBase) ⧸ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) '' {i | 0 < a i})) := Ideal.Quotient.isNoetherianRing _
  obtain ⟨hregq, hind⟩ := plusTLocal_abstract qp ((qp.comap D.includeBase).primeCompl.map D.includeBase)
    hdisj (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) hspan a (A := plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) (D.plusTLocal_comap_maximalIdeal qp t a hFF) D.plusT hT
    (fun i => (⟨_, plusTLocal_adjoin_gen_mem _ a i⟩ : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a)) (φ.trans (Ideal.quotEquivOfEq hTeq)) hφC' hφX'
    (fun Q _ hQ => hLocPoly (Localization.AtPrime (qp.comap D.includeBase) ⧸ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) '' {i | 0 < a i})) _ (quotientParameters_span _ hspan a)
      (quotientParameters_dim _ hspan hdim a) Q hQ)
  refine ⟨hregq, fun α hα j₀ hj₀ => hind (Finset.univ.filter (fun j' => D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp))
    (fun j' => D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')))
    (fun j' hj' => ι j' (D.plusTLocal_tau_mem qp t a hspan hFF M j hM j' (Finset.mem_filter.1 hj').2))
    (fun j₁ _ j₂ _ h => hιinj j₁ j₂ _ _ h) (fun j' hj' => ?_) α hα j₀
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩)⟩
  have hq' := D.plusTLocal_tau_mem qp t a hspan hFF M j hM j' (Finset.mem_filter.1 hj').2
  obtain ⟨hιt, hιa⟩ := hι j' hq'
  have hval : ((algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))) : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) : LaurentPolynomial (Localization.AtPrime (qp.comap D.includeBase))) =
      LaurentPolynomial.C (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t (ι j' hq'))) * T (-(a (ι j' hq') : ℤ)) := by
    change ((D.plusTLocal_psiA (qp.comap D.includeBase) t a hFF (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))) : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) :
      LaurentPolynomial (Localization.AtPrime (qp.comap D.includeBase))) = _
    rw [plusTLocal_psiA_tau, hιt, hιa]
  refine ⟨(Finset.mem_filter.1 hj').2, fun h0 => Subtype.ext ?_, fun hpos => Subtype.ext hval⟩
  rw [hval, h0, Nat.cast_zero, neg_zero, T_zero, mul_one, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]

end LargeCharacteristic.AffineStage.StageFiltration

namespace LargeCharacteristic.CharZero.PhaseTwoPlusT

variable {R : Type*} [CommRing R] {r : ℕ} {n : ℕ} (χ : (Fin r → ℤ) →+ ZMod n)

open Classical in

private theorem phaseTwoMixed_regular_core (st : AffineStage R r) [NeZero n]
    (hS1 : st.S1) (M j : ℕ) (hM : 1 ≤ M)
    (hA : IsNoetherianRing ((st.chiStageFiltration χ hS1).next M j hM).algebra)
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime] (hqph : IsHomogeneousIdealOf qp)
    (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp)
    (hreg : IsRegularLocalRing
      (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)))
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ)
    (ι : ∀ k', st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase) → Fin e)
    (ht : ∀ i, ((t i : st.algebra) : Laurent R r).IsHomogeneousOfDegree (d i) ∧
      t i ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hspan : Ideal.span (Set.range fun i => algebraMap st.algebra
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (t i)) =
      IsLocalRing.maximalIdeal
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)))
    (hdim : ringKrullDim (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)) =
      ((e : ℕ∞) : WithBot ℕ∞))
    (hιτ : ∀ k' (hk : st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)),
      t (ι k' hk) = st.tauElem k')
    (hιinj : ∀ k₁ k₂ (h₁ : st.tauElem k₁ ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase))
      (h₂ : st.tauElem k₂ ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)),
      ι k₁ h₁ = ι k₂ h₂ → k₁ = k₂)
    (hFF : ∀ i : ℤ, ((st.chiStageFiltration χ hS1).FF i).map (algebraMap st.algebra
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * ((chiLevel χ (d k) : ℕ) : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime
          (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (t k) ^ b k = y}) :
    IsRegularLocalRing
        (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) ∧
      ∀ a : Fin (r + 1) →
          Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)),
        (∑ i ∈ Finset.univ.filter (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈
            (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))),
          a i * algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra
            (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
            (((st.chiStageFiltration χ hS1).next M j hM).tauElem i)) ∈
          IsLocalRing.maximalIdeal
            (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) ^ 2 →
        ∀ i, ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈
            (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) →
          a i ∈ IsLocalRing.maximalIdeal
            (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) := by
  have hOq' : IsNoetherianRing (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    IsLocalization.isNoetherianRing (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)).primeCompl _ hA
  have hntR : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply (inferInstance : ((qp.comap (st.chiStageFiltration χ hS1).includeBase)).IsPrime).ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : st.algebra) = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [h1]
    exact Ideal.zero_mem _
  have hιa : ∀ k' (hk : st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)),
      chiLevel χ (d (ι k' hk)) = (st.chiStageFiltration χ hS1).eps k' := by
    intro k' hk
    have hd : d (ι k' hk) = Pi.single k' 1 := by
      by_contra hne
      have h1 := (ht (ι k' hk)).1 (Pi.single k' 1) (Ne.symm hne)
      rw [hιτ k' hk] at h1
      have h2 : ((st.tauElem k' : st.algebra) : Laurent R r).coeff (Pi.single k' 1) = 1 := by
        show (Laurent.monomial (Pi.single k' 1) (1 : R)).coeff (Pi.single k' 1) = 1
        simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
      rw [h2] at h1
      exact one_ne_zero h1
    rw [hd]
    rfl
  obtain ⟨hregT, hindT⟩ := AffineStage.StageFiltration.phaseTwoMixed_plusTLocal_main (st.chiStageFiltration χ hS1) M j hM qp hT
    hreg t (fun k => chiLevel χ (d k)) hspan hdim hFF ι (fun k' hk => ⟨hιτ k' hk, hιa k' hk⟩) hιinj
    (fun O _ _ _ t ht hdim a => laurentAdjoinQuotient_equiv t a ht hdim _ rfl)
    (fun A _ _ _ _ t ht hdim _ Q _ hQ =>
      PhaseTwoLocal.isRegularLocalRing_localization_mvPolynomial t ht hdim Q hQ)
  obtain ⟨φ, hφ⟩ := PhaseTwoLocal.exists_quotientEquiv_of_plusT_mem (st.chiStageFiltration χ hS1)
    (fun x l i hx hxi => chiFiltration_mem_of_congr χ st x l i hx hxi) M j hM qp hqph hT
  have := hregT
  have hregS : IsRegularLocalRing ((Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) ⧸ Ideal.span
      {algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))}) :=
    IsRegularLocalRing.of_ringEquiv φ.symm
  have hlastmem : ((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r) ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    rw [Ideal.mem_comap, toPlus_tauElem_last (st.chiStageFiltration χ hS1)]
    exact Ideal.pow_mem_of_mem _ hT _ (by have := (st.chiStageFiltration χ hS1).one_le_nu; omega)
  have hS : algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _ _).2 hlastmem
  have hSnz : algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r)) ∈
      nonZeroDivisors (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    IsLocalization.map_nonZeroDivisors_le (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)).primeCompl (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
      ⟨_, tauElem_last_mem_nonZeroDivisors, rfl⟩
  let σ := (Fintype.equivFin {k' : Fin r //
    (st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')) ∈ qp}).symm
  have hzm : ∀ i, algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _ _).2
      (Ideal.mem_comap.2 (σ i).2)
  have hTm : Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp) (st.chiStageFiltration χ hS1).plusT)} ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime qp) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ qp _).2 hT
  have hmapeq := map_maximalIdeal_quotient_eq
    (Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp) (st.chiStageFiltration χ hS1).plusT)}) hTm
  rw [hmapeq] at hindT
  have hz := indep_transfer φ
    (fun i => Ideal.Quotient.mk (Ideal.span {(algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
        (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r)))})
      (algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1))))
    (fun k' => Ideal.Quotient.mk (Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp)
        (st.chiStageFiltration χ hS1).plusT)})
      (algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp)
        ((st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')))))
    (fun k' => (st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')) ∈ qp) σ
    (fun i => hφ _) hindT
  obtain ⟨hreg', hind5⟩ := PhaseTwoLocal.isRegularLocalRing_of_quotient
    (algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))) hS hSnz
    (fun i => algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1))) hzm hz
  refine ⟨hreg', fun a ha i hi => indep_split
    (fun i => algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem i))
    (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _ (fun i => by simp) hlastmem
    (σ.trans (Equiv.subtypeEquivRight fun k' => Ideal.mem_comap.symm)) ?_ a ha i hi⟩
  intro a₀ a' h
  simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe] at h
  exact hind5 a₀ a' h

end LargeCharacteristic.CharZero.PhaseTwoPlusT

namespace LargeCharacteristic.CharZero

open Classical in

private theorem phaseTwoMixed_regular_of_plusT_mem {R : Type*} [CommRing R] {r : ℕ} (st : AffineStage R r) {n : ℕ}
    (χ : (Fin r → ℤ) →+ ZMod n) [NeZero n] [IsNoetherianRing R] (hn : 2 ≤ n) (hχ : Function.Surjective χ)
    (hS1 : st.S1) (hS2 : st.S2) (hS3 : st.S3) (hS6 : st.S6) (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j)
    (q' : Ideal ((st.chiStageFiltration χ hS1).next M j hM).algebra) [q'.IsPrime]
    (hq' : ((st.chiStageFiltration χ hS1).next M j hM).IsPoint q')
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime]
    (hover : qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM) = q')
    (hq : st.IsPoint (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp) :
    IsRegularLocalRing (Localization.AtPrime q') ∧
      (∀ a : Fin (r + 1) → Localization.AtPrime q',
        (∑ i ∈ Finset.univ.filter
            (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ q'),
          a i * algebraMap _ (Localization.AtPrime q')
            (((st.chiStageFiltration χ hS1).next M j hM).tauElem i)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime q') ^ 2 →
        ∀ i, ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ q' →
          a i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q')) ∧
      ((degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index ≠ 0 →
        0 < (degreeGroup q').index ∧
          (degreeGroup q').index <
            (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index) := by
  classical
  have hBB : IsNoetherianRing st.algebra := by
    have : Algebra.FiniteType R st.algebra := ⟨(Subalgebra.fg_top _).2 hS1⟩
    exact Algebra.FiniteType.isNoetherianRing R st.algebra
  have hA : IsNoetherianRing ((st.chiStageFiltration χ hS1).next M j hM).algebra := by
    have : Algebra.FiniteType R ((st.chiStageFiltration χ hS1).next M j hM).algebra :=
      ⟨(Subalgebra.fg_top _).2 ((st.chiStageFiltration χ hS1).next_S1 hS1 M j hM)⟩
    exact Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨Q, -, -, hQh, -, huniq⟩ :=
    (st.chiStageFiltration χ hS1).exists_plus_prime hM q' hq'.2.1
  have hqph : IsHomogeneousIdealOf qp := (huniq qp inferInstance hover) ▸ hQh
  obtain ⟨hreg, hind⟩ := hS6 _ hq
  have hχ0 := PhaseTwoPlusT.chi_eq_zero_of_plusT_mem χ st hS1 qp hT
  obtain ⟨e, t, d, ι, ht, hspan, hdim, hιτ, hιinj⟩ :=
    PhaseTwoLocal.exists_homogeneous_regular_system st _ hq.2.1 hreg hind
  have hfr : Module.finrank
      (IsLocalRing.ResidueField
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)))
      (IsLocalRing.CotangentSpace
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase))) = e := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace _).1 hreg
    rw [hdim] at h1
    exact_mod_cast h1
  have hFF := fun i =>
    st.chiFiltration_map_eq_span_monomials χ hS1 _ hq hreg hχ0 t d ht hspan hfr i
  subst hover
  obtain ⟨h1, h2⟩ := PhaseTwoPlusT.phaseTwoMixed_regular_core χ st hS1 M j hM hA qp hqph hT hreg
    t d ι ht hspan hdim hιτ hιinj hFF
  exact ⟨h1, h2, fun hfin =>
    PhaseTwoPlusT.index_lt_of_plusT_mem χ st hn hS1 M j hM hj qp hT hq' t d ht hFF hfin⟩

end LargeCharacteristic.CharZero

namespace LargeCharacteristic.Mixed

variable {X : Scheme.{u}}

section PhaseTwoMixedChain

variable {d : ℕ} {U₀ : Set X} {II : X.IdealSheafData}

private theorem phaseTwoMixed_exists_filtration (_hX : ExcellentHypotheses d X) (st : Stage X)
    (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n] (χ : (Fin st.r → ℤ) →+ ZMod n) :
    ∃ F : st.Filtration, ∀ U : X.affineOpens,
      F.D U = (st.affine U).chiStageFiltration χ (hst U).1 := by
  classical
  refine ⟨{ D := fun U => (st.affine U).chiStageFiltration χ (hst U).1
            N := n
            nu := n
            eps := fun j => chiLevel χ (Pi.single j 1)
            one_le_nu := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
            N_eq := fun _ => rfl
            nu_eq := fun _ => rfl
            eps_eq := fun _ => rfl
            map_plusIdeal := ?_ }, fun _ => rfl⟩
  intro U g v
  obtain ⟨φ, hφ, hloc⟩ := st.affine_basicOpen U g
  refine (AffineStage.StageFiltration.plusIdeal_map_of_isLocalization _ _ _ g
    (U.2.isLocalization_basicOpen g) φ hφ (fun l => ((st.J l).map_ideal_basicOpen U g).symm)
    (fun i => (st.affine U).chiFiltration_map_of_isLocalization χ _ _ φ hφ g hloc i) v).symm

private theorem phaseTwoMixed_next_isPhaseTwo (hX : ExcellentHypotheses d X)
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM) :
    (st.next F M j hM).IsPhaseTwo U₀ II := by
  classical
  intro U
  have hl := hlink U
  have hχ0 : χ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hχ 1
    rw [h0, AddMonoidHom.zero_apply] at hx
    have : (1 : ZMod n) ≠ 0 := by
      have : Fact (1 < n) := ⟨by omega⟩
      exact one_ne_zero
    exact this hx.symm
  have hN : IsNoetherianRing Γ(X, U) := Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := hst U
  rw [Stage.affine_next]
  rw [hF U] at hl ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact AffineStage.StageFiltration.next_S1 _ h1 M j hM
  · exact AffineStage.StageFiltration.next_S2 _ hM hl
  · exact AffineStage.StageFiltration.next_S3 _ h3 hM hl
  · refine AffineStage.StageFiltration.next_S4 _ _ ?_ h4 ?_ M j hM
    · rintro x ⟨y, -, rfl⟩
      exact (U.2.primeIdealOf y).isPrime
    · intro x hx i
      obtain ⟨y, hyU, rfl⟩ := hx
      have _ := (U.2.primeIdealOf y).isPrime
      exact (st.affine U).chiFiltration_trivial_of_S4 χ _ h4 hχ0 _ ⟨y, hyU, rfl⟩ i
  · intro q' hqp hq'
    obtain ⟨Q, hQp, hQc, -, -, -⟩ :=
      @AffineStage.StageFiltration.exists_plus_prime _ _ _ _ _ M j hM q' hqp hq'.2.1
    have hQpt := (@AffineStage.StageFiltration.isPoint_next_iff _ _ _ _ _ M j hM hl q' hqp Q hQp hQc).1 hq'
    by_cases hT : ((st.affine U).chiStageFiltration χ (hst U).1).plusT ∈ Q
    · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_mem _ hM hl Q hQpt hT
      obtain ⟨hreg, hind, -⟩ := @CharZero.phaseTwoMixed_regular_of_plusT_mem _ _ _ (st.affine U) _ χ _
        hN hn hχ (hst U).1 h2 h3 h6 M j hM hj q' hqp hq' Q hQp hQc hqpt hT
      exact ⟨hreg, hind⟩
    · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_notMem _ hM hl Q hQpt hT
      obtain ⟨hreg, hind, -⟩ := @AffineStage.regular_of_plusT_notMem _ _ _ (st.affine U) _ χ _ hN hn hχ
        (hst U).1 h2 h3 h6 M j hM q' hqp hq' Q hQp hQc hqpt hT
      exact ⟨hreg, hind⟩
  · exact AffineStage.StageFiltration.next_S7 _ _ h7 hM hl
  · exact AffineStage.StageFiltration.next_S8 _ _ h8 hM hl

private theorem phaseTwoMixed_next_indexSet_nonempty (hX : ExcellentHypotheses d X)
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (hne : st.indexSet.Nonempty) : (st.next F M j hM).indexSet.Nonempty := by
  classical
  obtain ⟨-, U, q, hq, -⟩ := hne
  have hN : IsNoetherianRing Γ(X, U) := Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
  have hR : IsReduced Γ(X, U) := by
    have : AlgebraicGeometry.IsReduced X := hX.2.1
    infer_instance
  obtain ⟨q₀, hq₀, -, -, -, htop⟩ :=
    (st.affine U).exists_minimal_point (hst U).1 (hst U).2.1 (hst U).2.2.1 q hq
  have hχne : ¬ ∀ m ∈ degreeGroup q₀, χ m = 0 := by
    intro hall
    obtain ⟨x, hx⟩ := hχ 1
    have h0 := hall x (by rw [htop]; trivial)
    rw [hx] at h0
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero h0
  have hFF : ¬ (F.D U).FF 1 ≤ q₀ := by
    rw [hF U]
    intro hle
    have _ := hq₀.1
    have htop' := (st.affine U).chiFiltration_map_eq_top χ q₀ hq₀ hχne 1
    have hle' : ((st.affine U).chiFiltration χ 1).map
        (algebraMap (st.affine U).algebra (Localization.AtPrime q₀)) ≤
        IsLocalRing.maximalIdeal (Localization.AtPrime q₀) := by
      rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => (IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime q₀) q₀ x).2 (hle hx)
    rw [htop'] at hle'
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle')
  obtain ⟨q', hq'⟩ := (F.D U).exists_next_point hM (hlink U) q₀ hq₀ hFF
  have hA := st.affine_next F M j hM U
  have hex : ∃ q'' : Ideal ((st.next F M j hM).affine U).algebra,
      ((st.next F M j hM).affine U).IsPoint q'' := by
    rw [hA]
    exact ⟨q', hq'⟩
  obtain ⟨q'', hq''⟩ := hex
  exact ⟨_, U, q'', hq'', rfl⟩

private theorem phaseTwoMixed_next_point (hX : ExcellentHypotheses d X)
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (U : X.affineOpens) (q' : Ideal ((st.next F M j hM).affine U).algebra)
    (hq' : ((st.next F M j hM).affine U).IsPoint q') :
    ∃ q : Ideal (st.affine U).algebra, (st.affine U).IsPoint q ∧
      ((degreeGroup q').index < (degreeGroup q).index ∨
        (degreeGroup q' = (degreeGroup q).comap (initHom st.r) ∧
          ¬ ∀ x ∈ degreeGroup q, χ x = 0)) := by
  classical
  have hl := hlink U
  have hN : IsNoetherianRing Γ(X, U) := Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
  have h2 := (hst U).2.1
  have h3 := (hst U).2.2.1
  have h6 := (hst U).2.2.2.2.1
  have hA := st.affine_next F M j hM U
  generalize (st.next F M j hM).affine U = A at q' hq' hA
  subst hA
  generalize hD : F.D U = D' at q' hq' hl
  rw [hF U] at hD
  subst hD
  have hqp := hq'.1
  obtain ⟨Q, hQp, hQc, -, -, -⟩ :=
    @AffineStage.StageFiltration.exists_plus_prime _ _ _ _ _ M j hM q' hqp hq'.2.1
  have hQpt := (@AffineStage.StageFiltration.isPoint_next_iff _ _ _ _ _ M j hM hl q' hqp Q hQp
    hQc).1 hq'
  by_cases hT : ((st.affine U).chiStageFiltration χ (hst U).1).plusT ∈ Q
  · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_mem _ hM hl Q hQpt hT
    obtain ⟨-, -, hidx⟩ := @CharZero.phaseTwoMixed_regular_of_plusT_mem _ _ _ (st.affine U) _ χ _
      hN hn hχ (hst U).1 h2 h3 h6 M j hM hj q' hqp hq' Q hQp hQc hqpt hT
    refine ⟨_, hqpt, Or.inl (hidx ((st.affine U).degreeGroup_index_ne_zero h2 _ hqpt)).2⟩
  · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_notMem _ hM hl Q hQpt hT
    obtain ⟨-, -, hdeg⟩ := @AffineStage.regular_of_plusT_notMem _ _ _ (st.affine U) _ χ _ hN hn hχ
      (hst U).1 h2 h3 h6 M j hM q' hqp hq' Q hQp hQc hqpt hT
    obtain ⟨x, hx, hχx⟩ := (st.affine U).chi_ne_zero_of_plusT_notMem χ (hst U).1 M j hM hj q' hq' Q
      hQc hT
    refine ⟨_, hqpt, Or.inr ⟨?_, fun hall => hχx (hall x hx)⟩⟩
    ext v
    exact hdeg v

private theorem phaseTwoMixed_next_progress (hX : ExcellentHypotheses d X)
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (m : ℕ) (hm : IsGreatest st.indexSet m) (M₀ : AddSubgroup (Fin st.r → ℤ))
    (hM₀ : M₀ ∈ st.groupsOfIndex m) (hχ₀ : ∀ x ∈ M₀, χ x = 0) :
    PhaseTwoProgress (st.next F M j hM) st := by
  classical
  have hst' := phaseTwoMixed_next_isPhaseTwo hX h st hst hn χ hχ F hF M j hM hj hlink
  obtain ⟨-, -, hfinG⟩ := Excellent.indexSet_finite hX st hst
  obtain ⟨hfin', -, -⟩ := Excellent.indexSet_finite hX _ hst'
  have hne' := phaseTwoMixed_next_indexSet_nonempty hX h st hst hn χ hχ F hF M j hM hj hlink
    ⟨m, hm.1⟩
  have hm' : IsGreatest (st.next F M j hM).indexSet (sSup (st.next F M j hM).indexSet) :=
    ⟨hne'.csSup_mem hfin', fun x hx => le_csSup hfin'.bddAbove hx⟩
  refine ⟨m, _, hm, hm', ?_⟩
  set m' := sSup (st.next F M j hM).indexSet
  have hkey := phaseTwoMixed_next_point hX h st hst hn χ hχ F hF M j hM hj hlink
  have hci : ∀ G : AddSubgroup (Fin st.r → ℤ), (G.comap (initHom st.r)).index = G.index :=
    fun G => G.index_comap_of_surjective (initHom_surjective st.r)
  obtain ⟨U, q', hq', hidx⟩ := hm'.1
  obtain ⟨q, hq, hcase⟩ := hkey U q' hq'
  have hqm : (degreeGroup q).index ≤ m := hm.2 ⟨U, q, hq, rfl⟩
  rcases hcase with hlt | ⟨hcomap, -⟩
  · exact Or.inl (by omega)
  · have hle : m' ≤ m := by
      rw [← hidx]
      exact ((congrArg AddSubgroup.index hcomap).trans (hci _)).trans_le hqm
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hsub : (st.next F M j hM).groupsOfIndex m' ⊆
          (fun G => G.comap (initHom st.r)) '' (st.groupsOfIndex m \ {M₀}) := by
        rintro G ⟨U', q'', hq'', rfl, hGi⟩
        obtain ⟨q₂, hq₂, hc₂⟩ := hkey U' q'' hq''
        have hq₂m : (degreeGroup q₂).index ≤ m := hm.2 ⟨U', q₂, hq₂, rfl⟩
        rcases hc₂ with hlt₂ | ⟨hcomap₂, hχ₂⟩
        · omega
        · refine ⟨degreeGroup q₂, ⟨⟨U', q₂, hq₂, rfl, ?_⟩, ?_⟩, hcomap₂.symm⟩
          · exact (hci _).symm.trans ((congrArg AddSubgroup.index hcomap₂).symm.trans (hGi.trans heq))
          · intro hmem
            apply hχ₂
            rw [Set.mem_singleton_iff] at hmem
            rw [hmem]
            exact hχ₀
      have hfinM : (st.groupsOfIndex m).Finite := hfinG m
      have hfinD : (st.groupsOfIndex m \ {M₀}).Finite := hfinM.subset Set.sdiff_subset
      calc ((st.next F M j hM).groupsOfIndex m').ncard
          ≤ ((fun G => G.comap (initHom st.r)) '' (st.groupsOfIndex m \ {M₀})).ncard :=
            Set.ncard_le_ncard hsub (hfinD.image _)
        _ ≤ (st.groupsOfIndex m \ {M₀}).ncard := Set.ncard_image_le hfinD
        _ < (st.groupsOfIndex m).ncard := Set.ncard_sdiff_singleton_lt_of_mem hM₀ hfinM

private theorem phaseTwoMixed_step (hX : ExcellentHypotheses d X) (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseTwo U₀ II) (hfree : ¬ ∀ U : X.affineOpens, (st.affine U).IsFree) :
    ∃ st' : Stage X, st'.IsPhaseTwo U₀ II ∧ PhaseTwoProgress st' st := by
  classical
  obtain ⟨hfinI, h0, -⟩ := Excellent.indexSet_finite hX st hst
  simp only [AffineStage.IsFree, not_forall] at hfree
  obtain ⟨U, q, hq, hne⟩ := hfree
  have hne' : st.indexSet.Nonempty := ⟨_, U, q, hq, rfl⟩
  have hm : IsGreatest st.indexSet (sSup st.indexSet) :=
    ⟨hne'.csSup_mem hfinI, fun x hx => le_csSup hfinI.bddAbove hx⟩
  set m := sSup st.indexSet with hmdef
  obtain ⟨U', q', hq', hindex⟩ := hm.1
  have hqi : (degreeGroup q).index ∈ st.indexSet := ⟨U, q, hq, rfl⟩
  have hqi0 : (degreeGroup q).index ≠ 0 := fun h => h0 (h ▸ hqi)
  have hqi1 : (degreeGroup q).index ≠ 1 := fun h => hne (AddSubgroup.index_eq_one.1 h)
  have hm2 : 2 ≤ m := le_trans (by omega) (hm.2 hqi)
  have hM₀ : degreeGroup q' ≠ ⊤ := by
    intro h
    rw [h, AddSubgroup.index_top] at hindex
    omega
  obtain ⟨n, hn, χ, hχ, hχ₀⟩ := exists_chi_of_ne_top (degreeGroup q') hM₀ (by omega)
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨F, hF⟩ := phaseTwoMixed_exists_filtration hX st hst χ
  have _ : CompactSpace X := hX.1
  obtain ⟨M, j, hM, hj, hlink⟩ := st.exists_link F fun U => ⟨(hst U).1, (hst U).2.1⟩
  exact ⟨st.next F M j hM,
    phaseTwoMixed_next_isPhaseTwo hX h st hst hn χ hχ F hF M j hM hj hlink,
    phaseTwoMixed_next_progress hX h st hst hn χ hχ F hF M j hM hj hlink m hm
      (degreeGroup q') ⟨U', q', hq', rfl, hindex⟩ hχ₀⟩

private theorem phaseTwoMixed_reaches_last (hX : ExcellentHypotheses d X) (h : StageHypotheses U₀ II)
    (st : Stage X) (hst : st.IsPhaseTwo U₀ II) : ∃ st' : Stage X, st'.IsLast U₀ II := by
  classical
  let μ : Stage X → Lex (ℕ × ℕ) := fun s =>
    toLex (sSup s.indexSet, (s.groupsOfIndex (sSup s.indexSet)).ncard)
  suffices H : ∀ n : Lex (ℕ × ℕ), ∀ s : Stage X, μ s = n → s.IsPhaseTwo U₀ II →
      ∃ st' : Stage X, st'.IsLast U₀ II from H _ st rfl hst
  intro n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    intro s hs hs2
    by_cases hfree : ∀ U : X.affineOpens, (s.affine U).IsFree
    · exact ⟨s, hs2, hfree⟩
    · obtain ⟨s', hs'2, m, m', hm, hm', hlt⟩ := phaseTwoMixed_step hX h s hs2 hfree
      refine ih (μ s') ?_ s' rfl hs'2
      rw [← hs]
      have e1 : sSup s.indexSet = m := hm.csSup_eq
      have e2 : sSup s'.indexSet = m' := hm'.csSup_eq
      simp only [μ, e1, e2, Prod.Lex.toLex_lt_toLex]
      rcases hlt with hlt | ⟨rfl, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, hlt⟩

end PhaseTwoMixedChain

theorem phaseTwo_reaches_last_excellent {d : ℕ} (hX : ExcellentHypotheses d X) {U₀ : Set X}
    {II : X.IdealSheafData} (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) :
    ∃ st' : Stage X, st'.IsLast U₀ II :=
  phaseTwoMixed_reaches_last hX h st hst

theorem phaseTwo_mem_support_inverseImageIdeal {Y : Scheme.{u}} (I : X.IdealSheafData)
    (f : Y ⟶ X) (y : Y) : y ∈ (inverseImageIdeal I f).support ↔ f.base y ∈ I.support := by
  rw [inverseImageIdeal, Scheme.IdealSheafData.support_comap]
  rfl

theorem phaseTwo_inverseImageIdeal_comp {T Y : Scheme.{u}} (I : X.IdealSheafData) (g : T ⟶ Y)
    (f : Y ⟶ X) : inverseImageIdeal I (g ≫ f) = inverseImageIdeal (inverseImageIdeal I f) g := by
  simp only [inverseImageIdeal, Scheme.IdealSheafData.comap_comp]

end LargeCharacteristic.Mixed

end
