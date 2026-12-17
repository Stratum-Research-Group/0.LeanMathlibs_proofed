import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.ResidueTranscendenceBasis
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartAtSncPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentClass
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.ChartOverFiniteTypeIntAlgebra
section

open IsLocalRing MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.formallyEtale_ringEquiv {S S' : Type*} [CommRing S] [CommRing S'] (e : S ≃+* S') : (e : S →+* S').FormallyEtale := by
  letI := (e : S →+* S').toAlgebra
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.finitePresentation_ringEquiv {S S' : Type*} [CommRing S] [CommRing S'] (e : S ≃+* S') : (e : S →+* S').FinitePresentation :=
  RingHom.FinitePresentation.of_surjective _ e.surjective (by
    rw [show RingHom.ker (e : S →+* S') = ⊥ from (RingHom.injective_iff_ker_eq_bot _).1 e.injective]
    exact Submodule.fg_bot)

end

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.exists_chart_trivialEquation_of_finiteType_int (k : Type u) [CommRing k] [IsNoetherianRing k] [Algebra.FiniteType ℤ k]
    (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K j) (W U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K)
    (R : Subalgebra k K) (hW : F.IsBlowupModel W) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace U W) (hRU : R ∈ U)
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R) (h1 : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R) (hp0 : (F.p : K) = 0) :
    ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U, R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A ∧ c.C.g = 0 ∧ (Int.castRingHom c.S).FiniteType ∧
      ∃ (_ : IsLocalRing R) (h : ∀ l ∈ c.C.xs, ((c.σ (c.C.coord l) : c.A) : K) ∈ R)
        (hm : ∀ l : c.C.xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R),
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun l : c.C.xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩) := by
  classical
  have : Algebra.EssFiniteType ℤ k := inferInstance
  have : Fact F.p.Prime := ⟨F.p_prime⟩
  obtain ⟨A0, hA0, hRA0, hA0U⟩ := hU.2 R hRU
  have hRpt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R := ⟨A0, hA0, hRA0⟩
  have hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hRpt).1
  have : IsLocalRing R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 hloc
  have hpR : (F.p : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R := by
    obtain ⟨J, -, rfl⟩ := hW
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hU.1 hRU
    exact Submodule.subset_span ⟨R0, hR0, hdom, F.pπ R0 hR0⟩
  obtain ⟨m, x, α, g1, hα, hnon, hdim, hpi, hpg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_monomial_generator_of_isStrictNormalCrossingsPrincipal hRpt hs h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.pullback_apply_subset F.var F.idl R) F.p hpR
  have hmaxR : maximalIdeal R = Ideal.span (Set.range x) := by
    ext a; rw [IsLocalRing.mem_maximalIdeal, ← SetLike.mem_coe (x := a) (p := Ideal.span _), hnon]
  have hxm : ∀ i, x i ∈ maximalIdeal R := fun i => hmaxR ▸ Ideal.subset_span ⟨i, rfl⟩
  have hpm : (F.p : R) ∈ maximalIdeal R := by
    rw [hpg]
    obtain ⟨i, hi⟩ := hα
    refine Ideal.mul_mem_right _ _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine Ideal.mul_mem_right _ _ ?_
    exact Ideal.pow_mem_of_mem _ (hxm i) _ (Nat.pos_of_ne_zero hi)
  obtain ⟨d, w, hws⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.exists_residue_transcendence_basis_of_essFiniteType hRpt F.p hpm
  set m0 : K := ((∏ i, x i ^ α i : R) : K) with hm0def
  obtain ⟨hc, hcA0, hcU, hcoh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_away_pullback_eq_spanIn_singleton F hW hU hA0 hA0U hRA0 (∏ i, x i ^ α i : R).2 hpi
  have hc0 : hc ≠ 0 := hcU.2.1
  have hRA1 : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A0 hc) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hcA0 hc0 hRA0 hcU
  set T : Set K := Set.range (fun i => (x i : K)) ∪ Set.range (fun j => (w j : K)) ∪ {(g1 : K)}
  have hTf : T.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_singleton _)
  have hTR : T ⊆ R := by
    rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | h)
    · exact (x i).2
    · exact (w j).2
    · rw [Set.mem_singleton_iff.1 h]; exact g1.2
  obtain ⟨ht, htA1, htU, hTA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isUnitIn_subset_away hRA1 hTf hTR
  set A := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A0 hc) ht
  have ht0 : ht ≠ 0 := htU.2.1
  have hRA : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn htA1 ht0 hRA1 htU
  have hA1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A0 hc) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA0 hcA0 hc0).1
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA1 htA1 ht0).1
  obtain ⟨hAN, hAfr, -, hAft⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isNoetherianRing_and_isIntegrallyClosed_of_isNormalAffineChart hA
  have hAR : A ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRA
  obtain ⟨q, hq, hqU, -, hqloc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec hAR hRA
  letI : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  let xA : Fin m → A := fun i => ⟨x i, hTA (Or.inl (Or.inl ⟨i, rfl⟩))⟩
  let wA : Fin d → A := fun j => ⟨w j, hTA (Or.inl (Or.inr ⟨j, rfl⟩))⟩
  let g1A : A := ⟨g1, hTA (Or.inr rfl)⟩
  have hpA : (F.p : A) = 0 := by
    apply Subtype.ext
    push_cast
    exact hp0
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := k) inferInstance inferInstance
  have hxq : ∀ i, xA i ∈ q := fun i => (hqU _).2 (fun hu =>
    (IsLocalRing.mem_maximalIdeal _ |>.1 (hxm i)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_coe_iff (x i)).1 hu))
  have hmaxA : q.map (algebraMap A R) = Ideal.span (Set.range fun i => algebraMap A R (xA i)) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal, hmaxR]
    rfl
  letI : Algebra (ULift.{u} ℤ) A := ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom).toAlgebra
  have : Algebra.FiniteType (ULift.{u} ℤ) A := by
    rw [← RingHom.finiteType_algebraMap]
    have h := (RingHom.finiteType_algebraMap (A := ℤ) (B := A)).mpr inferInstance
    rw [show algebraMap ℤ A = (algebraMap (ULift.{u} ℤ) A).comp (algebraMap ℤ (ULift.{u} ℤ)) from
      Subsingleton.elim _ _] at h
    exact RingHom.FiniteType.of_comp_finiteType h
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  obtain ⟨h2, hh2q, B, _, _, hBl, S, _, τ0, hτe0, hτf0, σ, hσs, hσk, hσx⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.exists_etale_coords_localization_of_charP (Λ := ULift.{u} ℤ) (A := A) F.p q R xA wA hpA hxq hmaxA hdim
      (fun a => ⟨a.down, by rw [show ((a.down : ℤ) : ULift.{u} ℤ) = a from ULift.ext (by simp)]; simp⟩)
      (fun inst => hws inst)
  let eP : MvPolynomial (Fin (m + d)) ℤ ≃+* MvPolynomial (Fin (m + d)) (ULift.{u} ℤ) :=
    MvPolynomial.mapEquiv _ ULift.ringEquiv.symm
  set τ : MvPolynomial (Fin (m + d)) ℤ →+* S := τ0.comp eP.toRingHom with hτdef
  have hτe : τ.FormallyEtale := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.formallyEtale_ringEquiv eP).comp hτe0
  have hτf : τ.FinitePresentation := hτf0.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.finitePresentation_ringEquiv eP)
  have hσx : ∀ i, σ (τ (X (Fin.castAdd d i))) = algebraMap A B (xA i) := fun i => by
    rw [← hσx i]; simp [τ, eP]
  have hh2U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (h2 : K) := by
    by_contra hn; exact hh2q ((hqU h2).2 hn)
  have h20 : (h2 : K) ≠ 0 := hh2U.2.1
  set A' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (h2 : K)
  have hRA' : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn h2.2 h20 hRA hh2U
  have hA' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA h2.2 h20).1
  letI : Algebra A A' := (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A (h2 : K))).toRingHom.toAlgebra
  have : IsLocalization.Away h2 A' := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.isLocalization_away h2.2 h20
  let e : B ≃ₐ[A] A' := IsLocalization.algEquiv (Submonoid.powers h2) B A'
  let α' : Fin (m + d) → ℕ := Fin.append α (fun _ => 0)
  let C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart (m + d) S :=
    { xs := Finset.univ.filter (fun i => α' i ≠ 0)
      τ := τ
      etale := hτe
      eft := (RingHom.FiniteType.of_finitePresentation hτf).essFiniteType
      α := α'
      α_pos := fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2
      α_zero := fun i hi => by simpa using hi
      g := 0 }
  have hCt : ∀ i, C.coord i = τ (X i) := fun i => by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord, C]
  have hprod : (∏ i, C.coord i ^ C.α i) = ∏ i : Fin m, τ (X (Fin.castAdd d i)) ^ α i := by
    have hα1 : ∀ i : Fin m, C.α (Fin.castAdd d i) = α i := fun i => by simp [C, α']
    have hα2 : ∀ i : Fin d, C.α (Fin.natAdd m i) = 0 := fun i => by simp [C, α']
    rw [Fin.prod_univ_add]
    simp only [hCt, hα1, hα2, pow_zero, Finset.prod_const_one, mul_one]
  have hFFeq : C.equation F.p = (F.p : S) := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, C]
  have hsubU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ⊆ U := fun R' hR' => by
    have h1' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away h2.2 h20 hR').1
    have h2' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away htA1 ht0 h1').1
    exact hA0U (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hcA0 hc0 h2').1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart.mk (m + d) S C A' hA' hsubU (e.toRingHom.comp σ) (e.surjective.comp hσs) ?_ ?_, hRA', rfl, ?_, ?_⟩
  · have hk : RingHom.ker (e.toRingEquiv.toRingHom.comp σ) = RingHom.ker σ := by
      ext a; simp [RingHom.mem_ker]
    rw [hk, hσk, hFFeq]
  · intro R' hR'
    have hR'1 : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A0 hc) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away htA1 ht0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away h2.2 h20 hR').1).1
    rw [hcoh R' hR'1, hprod]
    congr 2
    have : σ (∏ i : Fin m, τ (X (Fin.castAdd d i)) ^ α i) = algebraMap A B (∏ i, xA i ^ α i) := by
      simp [map_prod, map_pow, hσx]
    show m0 = ((e (σ _) : A') : K)
    rw [this, AlgEquiv.commutes]
    simp [hm0def, xA]
    rfl
  · have hP : (Int.castRingHom (MvPolynomial (Fin (m + d)) ℤ)).FiniteType := by
      rw [show Int.castRingHom (MvPolynomial (Fin (m + d)) ℤ) = algebraMap ℤ _ from Subsingleton.elim _ _]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    rw [show Int.castRingHom S = τ.comp (Int.castRingHom _) from Subsingleton.elim _ _]
    exact (RingHom.FiniteType.of_finitePresentation hτf).comp hP
  · have hxs : ∀ l ∈ C.xs, ∃ i : Fin m, l = Fin.castAdd d i := by
      intro l hl
      have hl' : α' l ≠ 0 := (Finset.mem_filter.1 hl).2
      refine Fin.addCases (motive := fun l => α' l ≠ 0 → ∃ i : Fin m, l = Fin.castAdd d i)
        (fun i _ => ⟨i, rfl⟩) (fun j hj => absurd (by simp [α']) hj) l hl'
    have hval : ∀ i : Fin m, (((e.toRingHom.comp σ) (C.coord (Fin.castAdd d i)) : A') : K) = (x i : K) := by
      intro i
      rw [hCt, RingHom.comp_apply, hσx i]
      show ((e (algebraMap A B (xA i)) : A') : K) = _
      rw [AlgEquiv.commutes]
      rfl
    have hRN : IsNoetherianRing R := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hRpt).2.2.2.1
    obtain ⟨-, hx, hli⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.isRegularLocalRing_of_span_eq_maximalIdeal x hmaxR.symm hdim
    have hmem : ∀ l ∈ C.xs, (((e.toRingHom.comp σ) (C.coord l) : A') : K) ∈ R := by
      intro l hl
      obtain ⟨i, rfl⟩ := hxs l hl
      rw [hval]; exact (x i).2
    choose ι hι using fun l : C.xs => hxs l l.2
    have hel : ∀ l : C.xs, (⟨_, hmem l l.2⟩ : R) = x (ι l) := fun l => by
      apply Subtype.ext
      show (((e.toRingHom.comp σ) (C.coord (l : Fin (m + d))) : A') : K) = _
      rw [hι l, hval]
    refine ⟨inferInstance, hmem, fun l => (hel l) ▸ hx (ι l), ?_⟩
    have hinj : Function.Injective ι := by
      intro l l' h
      apply Subtype.ext
      rw [hι l, hι l', h]
    convert hli.comp ι hinj using 1
    funext l
    simp only [Function.comp_apply]
    congr 1
    exact Subtype.ext (hel l)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.ChartOverFiniteTypeIntAlgebra
