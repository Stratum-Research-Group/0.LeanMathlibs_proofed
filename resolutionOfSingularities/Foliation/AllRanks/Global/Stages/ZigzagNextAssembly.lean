import Foliation.AllRanks.Global.Stages.NodeTransformLift

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Basic

theorem le_normE (C : Subalgebra k E) : C ≤ normE C := by
  intro x hx
  refine ⟨?_, ?_⟩
  · show x ∈ integralClosure C E
    rw [mem_integralClosure_iff]
    exact isIntegral_algebraMap (x := (⟨x, hx⟩ : C))
  · exact IntermediateField.subset_adjoin k _ hx

variable (K : IntermediateField k E)

theorem le_fibreProductNormalization (C C' : Subalgebra k E) (σ : E ≃ₐ[K] E) : C ≤ fibreProductNormalization K C C' σ :=
  fun _ hx => le_normE _ (Algebra.subset_adjoin (Set.mem_union_left _ hx))

theorem autImage_le_fibreProductNormalization (C C' : Subalgebra k E) (σ : E ≃ₐ[K] E) : autImage K σ C' ≤ fibreProductNormalization K C C' σ :=
  fun _ hx => le_normE _ (Algebra.subset_adjoin (Set.mem_union_right _ hx))

theorem mem_autImage_of_mem (σ : E ≃ₐ[K] E) (C : Subalgebra k E) {x : E} (hx : x ∈ C) : σ x ∈ autImage K σ C :=
  Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩

theorem mem_stageDatumChart {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (m : D.M) : D.π m ∈ stageDatumChart k D :=
  le_normE _ (Algebra.subset_adjoin ⟨m, rfl⟩)

theorem localizedHom_algebraMap {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (h : D.M) (hh : D.π h ≠ 0) (f : D.M) :
    localizedHom D h hh (algebraMap D.M (Localization.Away h) f) = D.π f :=
  IsLocalization.Away.lift_eq h _ f

theorem mul_localizedHom_invSelf {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (h : D.M) (hh : D.π h ≠ 0) :
    D.π h * localizedHom D h hh (IsLocalization.Away.invSelf h) = 1 := by
  have := congrArg (localizedHom D h hh) (IsLocalization.Away.mul_invSelf (S := Localization.Away h) h)
  rwa [_root_.map_mul, _root_.map_one, localizedHom_algebraMap] at this

theorem stageDatumPointed_ok {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (τ : E →+* E) (B'' : Subalgebra k E)
    (h : ∀ m, τ (D.π m) ∈ B'') (Q'' : Ideal B'') [Q''.IsPrime] (hD : D.Δ.IsLieDatum) (hR : D.Δ.ideal ≤ RingHom.ker D.π) :
    (stageDatumPointed D τ B'' h Q'').IsDatumWithIdealInKer := by
  refine ⟨hD, fun r hr => ?_⟩
  have h0 : D.π r = 0 := RingHom.mem_ker.mp (hR hr)
  show r ∈ RingHom.ker (stageDatumPointed D τ B'' h Q'').π
  rw [RingHom.mem_ker]
  show algebraMap B'' (Localization.AtPrime Q'') ⟨τ (D.π r), h r⟩ = 0
  have : (⟨τ (D.π r), h r⟩ : B'') = 0 := Subtype.ext (by simp [h0])
  rw [this, _root_.map_zero]

end Basic

theorem isNodeTransform_of_piece {A A' : Type u} [CommRing A] [CommRing A'] {n : ℕ} (B : Subalgebra k E)
    (j : Subalgebra k E → Set E) (D : StageDatum E A n) (Dn : StageDatum E A' n) (v : List ℚ) (w N : ℕ) (ph t : E)
    (τ : E →+* E) {B0 B1 B2 : Subalgebra k E} (Q0 : Ideal B0) (Q1 : Ideal B1) (Q2 : Ideal B2) [Q0.IsPrime]
    [Q1.IsPrime] [Q2.IsPrime] (hB : B0 ≤ B1) (hQ : Q0 = Q1.comap (Subalgebra.inclusion hB).toRingHom)
    (hB2 : B1 ≤ B2) (hQ12 : Q1 = Q2.comap (Subalgebra.inclusion hB2).toRingHom)
    (h0 : ∀ m, τ (D.π m) ∈ B0) (hn : ∀ m, τ (Dn.π m) ∈ B2)
    (hpc : ∃ (h : D.M) (hh : D.π h ≠ 0) (Dh : Fin D.Δ.rank → IntDerivation (Localization.Away h)),
      D.Δ.CompatibleDerivations (algebraMap D.M (Localization.Away h)) Dh ∧
      (IsRootChartPiece B j D h hh Dh v w N Dn ph t ∨ IsTrivialPiece B j D h hh Dh v w N Dn ph t)) :
    ∃ ht : τ t ∈ B2, IsNodeTransform ((localizationAtPrimeInclusion Q1 Q2 hB2 hQ12).comp (localizationAtPrimeInclusion Q0 Q1 hB hQ)) n v w N (stageDatumPointed D τ B0 h0 Q0)
      (algebraMap B2 (Localization.AtPrime Q2) ⟨τ t, ht⟩) (stageDatumPointed Dn τ B2 hn Q2) := by
  obtain ⟨h, hh, Dh, hcomp, hk⟩ := hpc
  have hι : ∀ f : D.M, ((localizationAtPrimeInclusion Q1 Q2 hB2 hQ12).comp (localizationAtPrimeInclusion Q0 Q1 hB hQ)) ((stageDatumPointed D τ B0 h0 Q0).π f) =
      algebraMap B2 (Localization.AtPrime Q2) ⟨τ (D.π f), hB2 (hB (h0 f))⟩ := by
    intro f
    show ((localizationAtPrimeInclusion Q1 Q2 hB2 hQ12).comp (localizationAtPrimeInclusion Q0 Q1 hB hQ)) (algebraMap B0 _ ⟨τ (D.π f), h0 f⟩) = _
    simp only [RingHom.comp_apply, localizationAtPrimeInclusion, Localization.localRingHom_to_map]
    rfl
  have hπn : ∀ m, (stageDatumPointed Dn τ B2 hn Q2).π m = algebraMap B2 (Localization.AtPrime Q2) ⟨τ (Dn.π m), hn m⟩ :=
    fun m => rfl
  have hunit : ∀ m : Dn.M, Dn.π m = localizedHom D h hh (IsLocalization.Away.invSelf h) →
      IsUnit (((localizationAtPrimeInclusion Q1 Q2 hB2 hQ12).comp (localizationAtPrimeInclusion Q0 Q1 hB hQ)) ((stageDatumPointed D τ B0 h0 Q0).π h)) := by
    intro m hm
    rw [hι]
    apply IsUnit.map
    refine IsUnit.of_mul_eq_one ⟨_, hn m⟩ (Subtype.ext ?_)
    show τ (D.π h) * τ (Dn.π m) = 1
    rw [hm, ← _root_.map_mul, mul_localizedHom_invSelf, _root_.map_one]
  rcases hk with ⟨ci, -, hHyp, hw, hN, -, Dt, D1, π1, hext, hcd, hπ1, hst, -, ⟨ε, hr, hact, hR, hπε⟩, -, -⟩ |
      ⟨-, ht1, hlt, D1, π1, hc1, hπ1, hs1, ⟨ε, hr, hact, hR, hπε⟩, -, -⟩
  · have htm : τ t ∈ B2 := by rw [← hst, ← hπε]; exact hn _
    refine ⟨htm, Or.inl ?_⟩
    refine ⟨rfl, h, Dh, ?_, hcomp, v, ci, equivInvariantPair_refl _, ?_, hw, hN, Dt, D1, ε, hr, ?_, ?_, hact, hR, ?_, ?_⟩
    · exact hunit (ε (algebraMap (Localization.Away h) ci.chartRing (IsLocalization.Away.invSelf h))) (by rw [hπε, hπ1])
    · exact hHyp
    · exact hext
    · exact hcd
    · intro f
      refine (hπn _).trans (Eq.trans ?_ (hι f).symm)
      congr 1
      apply Subtype.ext
      exact congrArg τ ((hπε _).trans ((hπ1 _).trans (localizedHom_algebraMap D h hh f)))
    · refine (hπn _).trans ?_
      congr 1
      apply Subtype.ext
      exact congrArg τ ((hπε _).trans hst)
  · have htm : τ t ∈ B2 := by rw [ht1, _root_.map_one]; exact B2.one_mem
    refine ⟨htm, Or.inr ⟨rfl, h, Dh,
      hunit (ε (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) (1 : Localization.Away h))
        (IsLocalization.Away.invSelf h))) (by rw [hπε, hπ1]),
      hcomp, fun P hP hRP => ⟨0, 0, rfl, by simp only [List.replicate_zero, List.nil_append]; exact hlt P hP hRP⟩, 1, isUnit_one, D1, ε, hr, hc1, hact, hR,
      ?_, ?_⟩⟩
    · intro f
      refine (hπn _).trans (Eq.trans ?_ (hι f).symm)
      congr 1
      apply Subtype.ext
      exact congrArg τ ((hπε _).trans ((hπ1 _).trans (localizedHom_algebraMap D h hh f)))
    · refine (hπn _).trans ?_
      congr 1
      apply Subtype.ext
      exact congrArg τ ((hπε _).trans (hs1.trans ht1.symm))

theorem zigzagNextStage_of_pieces_node_moves (Good : CoverGoodness k E) (hG : PiecesJoinOverFibreProduct Good) (hNd : NodeTransformExists.{u}) (hMv : MoveTransformsJoin.{u}) :
    ZigzagNextStage Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx w N hw hN hcov he hJs a a' c1 c1' Dn Dn' hpa hpa'
    hpc hpc' hSt hSt' σ P'' hP''
  obtain ⟨ph, t, hPa⟩ := hpc
  obtain ⟨ph', t', hPa'⟩ := hpc'
  obtain ⟨B0, Q0, hQ0, h0, h0', Z, B1, Q1, hQ1, hB, hQ, ht, htne, ⟨la, hla, hlaQ, hlat⟩, hgen, hroots⟩ :=
    hG K F X π V Y CS P Yi sys v j e N' c hctx w N hw hN hcov he hJs a a' c1 c1' Dn Dn' hpa hpa' ph t ph' t'
      hPa hPa' hSt hSt' σ P'' hP''
  letI := hQ0
  letI := hQ1
  have hmax : sys.IsMaxValue K v := hctx.2.2.2.2.2.2.2.2.1
  have hcons := hasSameZigzagInvariants_of_zigzag Z
  have hu0 : InvariantLexLe ((sys.datum a).Δ.invariantAt (stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0).pointIdeal) v := by
    refine hmax.2 a _ (isPrime_q (stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0)) ?_
    intro m hm
    show (stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0).π m ∈ IsLocalRing.maximalIdeal _
    have h1 : (stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0).π m = 0 := by
      show algebraMap B0 _ ⟨(RingHom.id E) ((sys.datum a).π m), h0 m⟩ = 0
      have : (⟨(RingHom.id E) ((sys.datum a).π m), h0 m⟩ : B0) = 0 :=
        Subtype.ext (by simp [RingHom.mem_ker.mp hm])
      rw [this, _root_.map_zero]
    rw [h1]
    exact Ideal.zero_mem _
  obtain ⟨U, hU, hlift⟩ := zigzag_lift_weightedTransforms B1 Q1 (localizationAtPrimeInclusion Q0 Q1 hB hQ) hNd hMv n v w N hw hN hcov ⟨t, ht⟩ htne _ hgen _ hu0 Z
    (idealOnClass_map_eq_of_hasSameZigzagInvariants n v (hasSameZigzagInvariants_symm hcons) N) (equivInvariantPair_symm hcons.1)
  obtain ⟨B2, Q2, hQ2, hB2, hQ12, hnorm, hfib, hpset, het, het', hr⟩ := hroots U hU
  letI := hQ2
  have hn1 : ∀ m, (RingHom.id E) (Dn.π m) ∈ B2 := fun m => hfib (le_fibreProductNormalization K _ _ σ (mem_stageDatumChart Dn m))
  have hn2 : ∀ m, (σ.toAlgHom.toRingHom) (Dn'.π m) ∈ B2 :=
    fun m => hfib (autImage_le_fibreProductNormalization K _ _ σ (mem_autImage_of_mem K σ _ (mem_stageDatumChart Dn' m)))
  obtain ⟨hty, htr⟩ := isNodeTransform_of_piece (sys.chart K a) j (sys.datum a) Dn v w N ph t (RingHom.id E) Q0 Q1 Q2 hB hQ hB2 hQ12
    h0 hn1 hPa
  obtain ⟨hty', htr'⟩ := isNodeTransform_of_piece (sys.chart K a') j (sys.datum a') Dn' v w N ph' t' σ.toAlgHom.toRingHom Q0 Q1 Q2
    hB hQ hB2 hQ12 h0' hn2 hPa'
  refine ⟨B2, Q2, hQ2, hfib, hnorm, hpset, het, het', hn1, hn2, ?_⟩
  have hlaQ2 : (⟨la, hB2 hla⟩ : B2) ∉ Q2 := by
    intro hm
    apply hlaQ
    refine ⟨⟨la, hla⟩, ?_, rfl⟩
    show (⟨la, hla⟩ : B1) ∈ Q1
    rw [hQ12]
    exact hm
  refine hlift B2 Q2 hB2 hQ12 hnorm hr _ _ _ _ ⟨1, isUnit_one, ?_⟩
    ⟨algebraMap B2 (Localization.AtPrime Q2) ⟨la, hB2 hla⟩,
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q2) Q2 _).mpr hlaQ2, ?_⟩
    (stageDatumPointed_ok Dn _ B2 hn1 Q2 hSt.1 hSt.2.2.2.2.2.2.1) (stageDatumPointed_ok Dn' _ B2 hn2 Q2 hSt'.1 hSt'.2.2.2.2.2.2.1) htr htr'
  · rw [one_mul]; rfl
  · rw [← _root_.map_mul]
    congr 1
    apply Subtype.ext
    show σ t' = la * t
    exact hlat

end Foliation.AllRanks.Global.Stages

end
