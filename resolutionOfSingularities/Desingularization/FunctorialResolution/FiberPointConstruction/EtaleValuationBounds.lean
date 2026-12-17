import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.GoodPointsFromValuationData
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.AdicLiftOfPoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrobeniusTwistedEtaleCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.SmoothPairIndependence.EvaluationNorms
namespace Desingularization.FunctorialResolution.FiberPointConstruction.EtaleValuationBounds
universe u

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.exists_valuation_bound_of_etale_pair {k : Type u} [Field k] [PerfectField k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K]
    [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m)
    (hI : S.groupoidIdeal ≤ S.jetData.basisChangeIdeal k)
    {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k B] [Algebra.FiniteType k B]
    (a b : A →ₐ[k] B) (φa φb : K →+* KB) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB)
    (bca : @_root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData A K _ _ _ B KB _ _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (a : A →+* B)) φa Q QB)
    (bcb : @_root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData A K _ _ _ B KB _ _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (b : A →+* B)) φb Q QB)
    (l : ℕ) (β : Fin l → B) (hβa : (MvPolynomial.eval₂Hom (a : A →+* B) β).Etale)
    (hβb : (MvPolynomial.eval₂Hom (b : A →+* B) β).Etale)
    (D : Subalgebra B KB) {κ : Type u} [Field κ] [Algebra k κ] (η : D →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (ht0 : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t)
    (ht1 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t < 1) (hIY : ∀ x ∈ Q.baseIdeal.map a, t ∣ η (algebraMap B D x))
    (δ : ℕ × ℕ → KB) (hδ0 : δ 0 = 1) (N : ℕ × ℕ → _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (hN : ∀ ν, N ν ≠ 0) (hN1 : N 0 = 1)
    (hDa : ∀ ν x, x ∈ Q.piece ν → δ ν * φa x ∈ D) (hDb : ∀ ν x, x ∈ Q.piece ν → δ ν * φb x ∈ D)
    (P₁ P₂ : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))
    (hP₁ : ∀ ν x (hx : x ∈ Q.piece ν), P₁.eval (Q.generator hx) * N ν = η ⟨δ ν * φa x, hDa ν x hx⟩)
    (hP₂ : ∀ ν x (hx : x ∈ Q.piece ν), P₂.eval (Q.generator hx) * N ν = η ⟨δ ν * φb x, hDb ν x hx⟩)
    (hG₁ : S.IsGoodPoint P₁ t) (hG₂ : S.IsGoodPoint P₂ t) :
    ∃ ε : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.IsPointOf (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.separablePart k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal) ε ∧ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource ε = S.sectionAt P₁ ∧
      IsUnit (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget ε S.f) ∧ (∀ c, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget ε c - S.sectionAt P₂ c ∈ Ideal.span {t ^ m}) ∧
      (∀ j, S.jetVectorAt P₁ j - ∑ s, S.jetVectorAt P₂ s * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s j ∈ Ideal.span {t ^ m}) := by
  obtain ⟨p, e, hp, hc, rfl⟩ : ∃ p e, Fact p.Prime ∧ CharP k p ∧ q = p ^ e :=
    ⟨S.p, S.e, S.p_prime, S.charP, S.q_eq⟩
  haveI := hp; haveI := hc; haveI := S.finiteType
  haveI : IsLocalRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isLocalRing_evaluationRing
  have hm0 : 0 < m := by
    obtain ⟨h1, h2, _⟩ := S.consts
    have := S.m_eq
    omega
  have hIa : Q.baseIdeal.map a = QB.baseIdeal := bca.2.1.symm
  have hIS : Q.baseIdeal.map a = Q.baseIdeal.map b := hIa.trans bcb.2.1
  have hφa : φa.comp (algebraMap A K) = (algebraMap B KB).comp (a : A →+* B) := bca.1
  have hφb : φb.comp (algebraMap A K) = (algebraMap B KB).comp (b : A →+* B) := bcb.1
  have hQBM : ∀ ν, QB.piece ν = Submodule.span B (φa '' (Q.piece ν : Set K)) := by
    letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (a : A →+* B)
    exact (_root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties A K B KB φa Q QB bca).2.1
  let g : B →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := η.comp (algebraMap B D)
  have hg : (Q.baseIdeal.map a) ^ m ≤ (Ideal.span {t ^ m}).comap g :=
    _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.pow_le_comap_span_pow g _ t (fun x hx => hIY x hx) m
  let ρm : B ⧸ (Q.baseIdeal.map a) ^ m →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ ⧸ Ideal.span {t ^ m} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp g) (fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (hg hx))
  have hρm : ∀ x : B, ρm (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (g x) := fun x => rfl
  have hlift : ∀ y : B ⧸ (Q.baseIdeal.map a) ^ m, Ideal.Quotient.mk (Ideal.span {t ^ m}) (g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ y)) = ρm y := by
    intro y
    rw [← hρm]
    congr 1
    exact Function.surjInv_eq (f := Ideal.Quotient.mk ((Q.baseIdeal.map a) ^ m)) Ideal.Quotient.mk_surjective y
  have hIa' : Q.baseIdeal ^ m ≤ ((Q.baseIdeal.map a) ^ m).comap a := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  have hIb' : Q.baseIdeal ^ m ≤ ((Q.baseIdeal.map a) ^ m).comap b := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hIS]
  let aM : A ⧸ Q.baseIdeal ^ m →ₐ[k] B ⧸ (Q.baseIdeal.map a) ^ m := Ideal.quotientMapₐ _ a hIa'
  let bM : A ⧸ Q.baseIdeal ^ m →ₐ[k] B ⧸ (Q.baseIdeal.map a) ^ m := Ideal.quotientMapₐ _ b hIb'
  have haM : ∀ x : A, aM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a x) := fun x => rfl
  have hbM : ∀ x : A, bM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b x) := fun x => rfl
  obtain ⟨aT, bT, can, -, -, haTe, hbTe, hca, hcb, hcβ, -, hbija, hbijb⟩ :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.frobenius_twisted_etale_charts k p e m hm0 S.m_le_q A Q.baseIdeal S.ideal_isPrime S.dim S.liftedCoordinates S.liftedCoordinates_etale S.truncatedJetMap S.truncatedJetMap_pow B a b hIS l β hβa hβb
      aM bM haM hbM
  obtain ⟨xT, hxT, hsrc, htgt, hrel⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.jet_transition_point_exists k p e m hm0 S.m_le_q A K Q S.truncatedJetMap
    S.truncatedJetMap_pow S.jetData S.jetElements S.isJetOf S.presented B KB a b φa φb QB bca bcb l β aT bT can aM bM haM hbM
    hca hcb hbija hbijb
  haveI : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isNoetherianRing_twistedAlgebra p e _ l β
  have ht0' : t ≠ 0 := by rintro rfl; rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero] at ht0; exact lt_irrefl _ ht0
  have hAd : IsAdicComplete (Ideal.span {t}) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) := (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one ht0' ht1).2
  have hev : ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (φ : K →+* KB) (c : A →ₐ[k] B),
      φ.comp (algebraMap A K) = (algebraMap B KB).comp c → ∀ (hD : ∀ ν x, x ∈ Q.piece ν → δ ν * φ x ∈ D),
      (∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨δ ν * φ x, hD ν x hx⟩) →
      ∀ x : A, P.eval (algebraMap A Q.bigradedAlgebra x) = g (c x) := by
    intro P φ c hφ hD hP x
    have hx := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.algebraMap_mem_degreeZero Q x
    have h1 := hP 0 _ hx
    rw [hN1, mul_one] at h1
    rw [_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.algebraMap_reesAlgebra_eq_el Q x hx, h1]
    show η _ = η _
    congr 1
    apply Subtype.ext
    show δ 0 * φ (algebraMap A K x) = algebraMap B KB (c x)
    rw [hδ0, one_mul]
    exact RingHom.congr_fun hφ x
  have hσ : (Ideal.Quotient.mk (Ideal.span {t ^ m})).comp (S.sectionAt P₁) =
      (ρm.comp (can : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →+* B ⧸ (Q.baseIdeal.map a) ^ m)).comp
        (aT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) := by
    refine RingHom.ext fun c => ?_
    show Ideal.Quotient.mk _ (P₁.eval (algebraMap A Q.bigradedAlgebra (S.jetLift c))) = ρm (can (aT c))
    have h1 : can (aT c) = aM (S.truncatedJetMap c) := AlgHom.congr_fun hca c
    rw [h1, ← S.jetLift_spec c, haM, hρm, hev P₁ φa a hφa hDa hP₁]
  have hβO : ∀ i, Ideal.Quotient.mk (Ideal.span {t ^ m}) (g (β i)) =
      ρm ((can : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →+* B ⧸ (Q.baseIdeal.map a) ^ m) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra.coordinate k (Q.baseIdeal.map a) (p ^ e) l β i)) := by
    intro i
    show _ = ρm (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra.coordinate k (Q.baseIdeal.map a) (p ^ e) l β i))
    rw [hcβ i]; rfl
  obtain ⟨ε, hεI, hεs, hεt, hεm⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.adic_lift_of_points k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) S.jetData.rank S.groupoidIdeal
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) l (aT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β)
    (bT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra.coordinate k (Q.baseIdeal.map a) (p ^ e) l β) haTe hbTe
    xT (le_trans hI hxT) hsrc htgt (B ⧸ (Q.baseIdeal.map a) ^ m)
    (can : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →+* B ⧸ (Q.baseIdeal.map a) ^ m) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) t hAd m hm0 ρm (S.sectionAt P₁)
    (fun i => g (β i)) hσ hβO
  have htg : ∀ c, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget ε c - S.sectionAt P₂ c ∈ Ideal.span {t ^ m} := by
    intro c
    rw [← Ideal.Quotient.eq]
    have h1 := RingHom.congr_fun hεt c
    rw [RingHom.comp_apply] at h1
    rw [h1]
    show ρm (can (bT c)) = Ideal.Quotient.mk _ (P₂.eval (algebraMap A Q.bigradedAlgebra (S.jetLift c)))
    have h2 : can (bT c) = bM (S.truncatedJetMap c) := AlgHom.congr_fun hcb c
    rw [h2, ← S.jetLift_spec c, hbM, hρm, hev P₂ φb b hφb hDb hP₂]
  have hunit : IsUnit (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget ε S.f) := by
    have hu : IsUnit (S.sectionAt P₂ S.f) := hG₂.2.2.1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (htg S.f)
    have hnu : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget ε S.f - S.sectionAt P₂ S.f ∈ nonunits (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) := by
      rw [mem_nonunits_iff, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one, ← hc, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.evaluationNorm_pow]
      have h1 := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one c
      have h2 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t ^ m < 1 := pow_lt_one₀ (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg t) ht1 hm0.ne'
      have h4 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t ^ m < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg t) m) h1) h2
      exact h4.ne
    by_contra hnot
    have h5 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget ε S.f + -(_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget ε S.f - S.sectionAt P₂ S.f) ∈ nonunits (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) :=
      IsLocalRing.nonunits_add hnot (fun h => hnu (by simpa using h.neg))
    apply h5
    simpa using hu
  have hmat : ∀ s j, Ideal.Quotient.mk (Ideal.span {t ^ m}) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s j) = ρm (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s j)) := by
    intro s j
    have := congrFun (congrFun hεm s) j
    simpa [Matrix.map_apply] using this
  have hmat0 : ∀ s j, S.jetData.degree s ≠ S.jetData.degree j → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s j ∈ Ideal.span {t ^ m} := by
    intro s j hsj
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmat]
    have h0 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s j = 0 := by
      have hm : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.genericMatrix k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) S.jetData.rank s j ∈ S.jetData.basisChangeIdeal k :=
        Ideal.subset_span (Or.inl ⟨s, j, hsj, rfl⟩)
      exact (RingHom.mem_ker).1 (hxT hm)
    rw [h0, map_zero, map_zero]
  have hDQB : ∀ ν z, z ∈ QB.piece ν → ∃ hz : δ ν * z ∈ D, N ν ∣ η ⟨δ ν * z, hz⟩ := by
    intro ν z hz
    rw [hQBM ν] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨hDa ν x hx, ⟨P₁.eval (Q.generator hx), by rw [← hP₁ ν x hx, mul_comm]⟩⟩
    | zero => exact ⟨by rw [mul_zero]; exact D.zero_mem, by
        have : (⟨δ ν * 0, by rw [mul_zero]; exact D.zero_mem⟩ : D) = 0 := Subtype.ext (by simp)
        rw [this, map_zero]; exact dvd_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨hxD, hxd⟩ := hx
      obtain ⟨hyD, hyd⟩ := hy
      refine ⟨by rw [mul_add]; exact D.add_mem hxD hyD, ?_⟩
      have : (⟨δ ν * (x + y), by rw [mul_add]; exact D.add_mem hxD hyD⟩ : D) = ⟨_, hxD⟩ + ⟨_, hyD⟩ :=
        Subtype.ext (by simp [mul_add])
      rw [this, map_add]; exact dvd_add hxd hyd
    | smul c x _ hx =>
      obtain ⟨hxD, hxd⟩ := hx
      have hm : δ ν * (c • x) = c • (δ ν * x) := by rw [mul_smul_comm]
      refine ⟨by rw [hm]; exact D.smul_mem hxD c, ?_⟩
      have : (⟨δ ν * (c • x), by rw [hm]; exact D.smul_mem hxD c⟩ : D) = algebraMap B D c * ⟨_, hxD⟩ :=
        Subtype.ext (by show δ ν * (c • x) = algebraMap B KB c * (δ ν * x); rw [Algebra.smul_def]; ring)
      rw [this, map_mul]; exact Dvd.dvd.mul_left hxd _
  have hsm : ∀ ν, ∀ z ∈ (Q.baseIdeal.map a) ^ m • QB.piece ν, ∃ hz : δ ν * z ∈ D, t ^ m * N ν ∣ η ⟨δ ν * z, hz⟩ := by
    intro ν z hz
    refine Submodule.smul_induction_on hz (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · obtain ⟨hyD, hdy⟩ := hDQB ν y hy
      have hm : δ ν * (x • y) = x • (δ ν * y) := by rw [mul_smul_comm]
      refine ⟨by rw [hm]; exact D.smul_mem hyD x, ?_⟩
      have : (⟨δ ν * (x • y), by rw [hm]; exact D.smul_mem hyD x⟩ : D) = algebraMap B D x * ⟨_, hyD⟩ := by
        apply Subtype.ext; show δ ν * (x • y) = algebraMap B KB x * (δ ν * y); rw [Algebra.smul_def]; ring
      rw [this, map_mul]
      exact mul_dvd_mul (Ideal.mem_span_singleton.1 (hg hx)) hdy
    · obtain ⟨hxD, hx⟩ := hx
      obtain ⟨hyD, hy⟩ := hy
      refine ⟨by rw [mul_add]; exact D.add_mem hxD hyD, ?_⟩
      have : (⟨δ ν * (x + y), by rw [mul_add]; exact D.add_mem hxD hyD⟩ : D) = ⟨_, hxD⟩ + ⟨_, hyD⟩ :=
        Subtype.ext (by simp [mul_add])
      rw [this, map_add]; exact dvd_add hx hy
  refine ⟨ε, hεI, hεs, hunit, htg, fun j => ?_⟩
  have hwm := S.isJetOf.1
  have e₁ : S.jetVectorAt P₁ j * N (S.jetData.degree j) = η ⟨δ (S.jetData.degree j) * φa (S.jetElements j), hDa _ _ (hwm j)⟩ := hP₁ _ _ (hwm j)
  have hDb' : ∀ s : {s // S.jetData.degree s = S.jetData.degree j}, δ (S.jetData.degree j) * φb (S.jetElements s.1) ∈ D := fun s => by
    have h := hDb _ _ (hwm s.1); rwa [s.2] at h
  have transp : ∀ (ν ν' : ℕ × ℕ) (_ : ν = ν') (x : K) (hx : x ∈ Q.piece ν) (hx' : δ ν' * φb x ∈ D),
      P₂.eval (Q.generator hx) * N ν' = η ⟨δ ν' * φb x, hx'⟩ := by
    intro ν ν' hνν x hx hx'; subst hνν; exact hP₂ ν x hx
  have e₂ : ∀ s : {s // S.jetData.degree s = S.jetData.degree j},
      S.jetVectorAt P₂ s.1 * N (S.jetData.degree j) = η ⟨δ (S.jetData.degree j) * φb (S.jetElements s.1), hDb' s⟩ := fun s =>
    transp _ _ s.2 _ (hwm s.1) (hDb' s)
  obtain ⟨hzD, hzdvd⟩ := hsm (S.jetData.degree j) _ (hrel j)
  have hzeq : (⟨_, hzD⟩ : D) = ⟨δ (S.jetData.degree j) * φa (S.jetElements j), hDa _ _ (hwm j)⟩ - ∑ s : {s // S.jetData.degree s = S.jetData.degree j},
      algebraMap B D (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) *
        ⟨δ (S.jetData.degree j) * φb (S.jetElements s.1), hDb' s⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, AddSubmonoidClass.coe_finsetSum]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hzeq, map_sub, map_sum] at hzdvd
  simp only [map_mul] at hzdvd
  have hA : S.jetVectorAt P₁ j * N (S.jetData.degree j) - ∑ s : {s // S.jetData.degree s = S.jetData.degree j},
      g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) * (S.jetVectorAt P₂ s.1 * N (S.jetData.degree j)) ∈ Ideal.span {t ^ m * N (S.jetData.degree j)} := by
    have hs : ∑ s : {s // S.jetData.degree s = S.jetData.degree j}, g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) * (S.jetVectorAt P₂ s.1 * N (S.jetData.degree j)) =
        ∑ s : {s // S.jetData.degree s = S.jetData.degree j}, g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) *
          η ⟨δ (S.jetData.degree j) * φb (S.jetElements s.1), hDb' s⟩ :=
      Finset.sum_congr rfl (fun s _ => by rw [e₂ s])
    rw [hs, e₁]
    exact Ideal.mem_span_singleton.2 hzdvd
  have hB : ∑ s : {s // S.jetData.degree s = S.jetData.degree j}, (S.jetVectorAt P₂ s.1 * N (S.jetData.degree j)) *
      (g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) - _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s.1 j) ∈ Ideal.span {t ^ m * N (S.jetData.degree j)} := by
    refine Ideal.sum_mem _ (fun s _ => ?_)
    have hd : g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) - _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s.1 j ∈ Ideal.span {t ^ m} := by
      rw [← Ideal.Quotient.eq, hlift, hmat]
    rw [Ideal.mem_span_singleton, mul_comm (t ^ m) (N (S.jetData.degree j))]
    exact mul_dvd_mul (dvd_mul_left _ _) (Ideal.mem_span_singleton.1 hd)
  have hC : ∑ s : {s // ¬ S.jetData.degree s = S.jetData.degree j}, N (S.jetData.degree j) * (S.jetVectorAt P₂ s.1 * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s.1 j) ∈
      Ideal.span {t ^ m * N (S.jetData.degree j)} := by
    refine Ideal.sum_mem _ (fun s _ => ?_)
    have hd := Ideal.mem_span_singleton.1 (hmat0 s.1 j s.2)
    rw [Ideal.mem_span_singleton, mul_comm (t ^ m) (N (S.jetData.degree j))]
    exact mul_dvd_mul (dvd_refl _) (Dvd.dvd.mul_left hd _)
  have h1 : ∑ s : {s // S.jetData.degree s = S.jetData.degree j}, N (S.jetData.degree j) * (S.jetVectorAt P₂ s.1 * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s.1 j) =
      ∑ s : {s // S.jetData.degree s = S.jetData.degree j}, g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) * (S.jetVectorAt P₂ s.1 * N (S.jetData.degree j)) -
      ∑ s : {s // S.jetData.degree s = S.jetData.degree j}, (S.jetVectorAt P₂ s.1 * N (S.jetData.degree j)) *
        (g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) - _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s.1 j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun s _ => by ring)
  have key : N (S.jetData.degree j) * (S.jetVectorAt P₁ j - ∑ s, S.jetVectorAt P₂ s * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s j) =
      (S.jetVectorAt P₁ j * N (S.jetData.degree j) - ∑ s : {s // S.jetData.degree s = S.jetData.degree j},
        g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) * (S.jetVectorAt P₂ s.1 * N (S.jetData.degree j))) +
      ∑ s : {s // S.jetData.degree s = S.jetData.degree j}, (S.jetVectorAt P₂ s.1 * N (S.jetData.degree j)) *
        (g (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 j))) - _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s.1 j) -
      ∑ s : {s // ¬ S.jetData.degree s = S.jetData.degree j}, N (S.jetData.degree j) * (S.jetVectorAt P₂ s.1 * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s.1 j) := by
    rw [mul_sub, Finset.mul_sum, ← Fintype.sum_subtype_add_sum_subtype (fun s => S.jetData.degree s = S.jetData.degree j)
      (fun s => N (S.jetData.degree j) * (S.jetVectorAt P₂ s * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s j)), h1]
    ring
  have hmem : N (S.jetData.degree j) * (S.jetVectorAt P₁ j - ∑ s, S.jetVectorAt P₂ s * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s j) ∈ Ideal.span {t ^ m * N (S.jetData.degree j)} := by
    rw [key]; exact Ideal.sub_mem _ (Ideal.add_mem _ hA hB) hC
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hmem
  refine Ideal.mem_span_singleton.2 ⟨c, mul_left_cancel₀ (hN (S.jetData.degree j)) ?_⟩
  rw [hc]; ring

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.EtaleValuationBounds
