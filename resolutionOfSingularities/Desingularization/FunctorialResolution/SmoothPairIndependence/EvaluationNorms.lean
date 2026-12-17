import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidFoundations
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrameGroupoidConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusPowerLifts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeTransport
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeGroupoid
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TruncatedReesAlgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusBases
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.EtaleFrobeniusLift
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.BireesAlgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.ChartEmbedding
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange.FittingBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals.ChartFittingIdeals
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.JetBasisBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ResidueRelativeDimension.ResidueRelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.GradingTwist.GradingTwist
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.DifferentialRank
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJets.AdaptedJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbeddingData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.PieceRelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition.DimensionDecomposition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes

noncomputable section

theorem fg_adjoin_frobenius_powers {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) {C : Type u} [CommRing C]
    [Algebra k C] [hC : Algebra.FiniteType k C] (l : ℕ) (β : Fin l → C) :
    (Algebra.adjoin k (Set.range (fun x : C => x ^ (p ^ e)) ∪ Set.range β)).FG := by
  rcases subsingleton_or_nontrivial C with hsub | hnt
  · refine ⟨∅, ?_⟩
    ext x
    simp only [Finset.coe_empty, Algebra.adjoin_empty]
    rw [Subsingleton.elim x 0]
    simp only [zero_mem]
  · haveI : CharP C p := charP_of_injective_algebraMap (algebraMap k C).injective p
    obtain ⟨s, hs⟩ := hC.out
    classical
    refine ⟨s.image (fun x : C => x ^ (p ^ e)) ∪ Finset.univ.image β, ?_⟩
    have key : ∀ x : C, x ^ (p ^ e) ∈ Algebra.adjoin k ((s.image (fun x : C => x ^ (p ^ e)) : Finset C) : Set C) := by
      intro x
      have hx : x ∈ Algebra.adjoin k (s : Set C) := by rw [hs]; trivial
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin (by simp only [Finset.coe_image]; exact ⟨y, hy, rfl⟩)
      | algebraMap r => rw [← map_pow]; exact Subalgebra.algebraMap_mem _ _
      | add y z _ _ hy hz => rw [add_pow_char_pow]; exact add_mem hy hz
      | mul y z _ _ hy hz => rw [mul_pow]; exact mul_mem hy hz
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
        Set.mem_image] at hx
      rcases hx with ⟨y, _, rfl⟩ | ⟨i, rfl⟩
      · exact Algebra.subset_adjoin (Or.inl ⟨y, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    · rw [Algebra.adjoin_le_iff]
      rintro x (⟨y, rfl⟩ | ⟨i, rfl⟩)
      · exact Algebra.adjoin_mono (by simp only [Finset.coe_union]; exact Set.subset_union_left) (key y)
      · exact Algebra.subset_adjoin (by simp)

theorem isNoetherianRing_twistedAlgebra {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) {B : Type u} [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] (IY : Ideal B) (l : ℕ) (β : Fin l → B) :
    IsNoetherianRing (powerAdjoinSubalgebra k IY (p ^ e) l β) := by
  have hfg := fg_adjoin_frobenius_powers (k := k) (C := B ⧸ IY) p e l (fun i => Ideal.Quotient.mk IY (β i))
  haveI : Algebra.FiniteType k (powerAdjoinSubalgebra k IY (p ^ e) l β) := (Subalgebra.fg_iff_finiteType _).mp hfg
  exact Algebra.FiniteType.isNoetherianRing k _

theorem pow_le_comap_span_pow {B O : Type u} [CommRing B] [CommRing O] (g : B →+* O) (I : Ideal B) (t : O)
    (h : ∀ x ∈ I, t ∣ g x) (m : ℕ) : I ^ m ≤ (Ideal.span {t ^ m}).comap g := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul, pow_succ]
    exact mul_dvd_mul (Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp (ih hx))) (h y hy)

theorem algebraMap_reesAlgebra_eq_el {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (a : A)
    (h : algebraMap A K a ∈ Q.piece 0) : algebraMap A Q.bigradedAlgebra a = Q.generator h := by
  apply Subtype.ext
  simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.coe_algebraMap]

theorem algebraMap_mem_degreeZero {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (a : A) :
    algebraMap A K a ∈ Q.piece 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Q.2

theorem isLocalRing_evaluationRing {κ : Type u} [Field κ] : IsLocalRing (HahnRing κ) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_
  intro x
  by_cases hx : IsUnit x
  · exact Or.inl hx
  · right
    rw [HahnNorm.isUnit_iff_hahnNorm_eq_one] at hx ⊢
    have h1 : hahnNorm x < 1 := lt_of_le_of_ne (HahnNorm.hahnNorm_le_one x) hx
    apply le_antisymm (HahnNorm.hahnNorm_le_one _)
    have h2 := HahnNorm.hahnNorm_add_le_max (1 - x) x
    rw [sub_add_cancel, HahnNorm.hahnNorm_one] at h2
    rcases le_max_iff.mp h2 with h | h
    · exact h
    · exact absurd h (not_le.mpr h1)

theorem evaluationNorm_pow {κ : Type u} [Field κ] (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simp [HahnNorm.hahnNorm_one]
  | succ n ih => rw [pow_succ, HahnNorm.hahnNorm_mul, ih, pow_succ]

theorem exists_epsilon_of_smooth_pair {k : Type u} [Field k] [PerfectField k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K]
    [Algebra A K] [IsLocalization (nonZeroDivisors A) K] {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m)
    (hI : S.groupoidIdeal ≤ S.jetData.basisChangeIdeal k) (𝔠 : Ideal A) (hQ : IsReesData Q 𝔠 Q.baseIdeal)
    {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    [IsLocalization (nonZeroDivisors B) KB]
    (a b : A →ₐ[k] B) (ha : (a : A →+* B).Smooth) (hb : (b : A →+* B).Smooth) (hIS : Q.baseIdeal.map a = Q.baseIdeal.map b)
    (h𝔠 : 𝔠.map a = 𝔠.map b)
    (φa φb : K →+* KB) (hφa : φa.comp (algebraMap A K) = (algebraMap B KB).comp a)
    (hφb : φb.comp (algebraMap A K) = (algebraMap B KB).comp b)
    (l : ℕ) (β : Fin l → B) (hβa : (MvPolynomial.eval₂Hom (a : A →+* B) β).Etale)
    (hβb : (MvPolynomial.eval₂Hom (b : A →+* B) β).Etale)
    (D : Subalgebra B KB) {κ : Type u} [Field κ] [Algebra k κ] (η : D →+* HahnRing κ) (t : HahnRing κ) (ht0 : 0 < hahnNorm t)
    (ht1 : hahnNorm t < 1)
    (hIY : ∀ x ∈ Q.baseIdeal.map a, t ∣ η (algebraMap B D x))
    (N : ℕ × ℕ → HahnRing κ) (hN : ∀ ν, N ν ≠ 0) (hN1 : N 0 = 1)
    (hDa : ∀ ν x, x ∈ Q.piece ν → φa x ∈ D) (hDb : ∀ ν x, x ∈ Q.piece ν → φb x ∈ D)
    (QB : BigradedData B KB) (hQB : IsReesData QB (𝔠.map a) (Q.baseIdeal.map a))
    (hDQB : ∀ ν z, z ∈ QB.piece ν → ∃ hz : z ∈ D, N ν ∣ η ⟨z, hz⟩)
    (P₁ P₂ : Q.FibrePoint (HahnRing κ)) (hP₁ : ∀ ν x (hx : x ∈ Q.piece ν), P₁.eval (Q.generator hx) * N ν = η ⟨φa x, hDa ν x hx⟩)
    (hP₂ : ∀ ν x (hx : x ∈ Q.piece ν), P₂.eval (Q.generator hx) * N ν = η ⟨φb x, hDb ν x hx⟩) (hG₁ : S.IsGoodPoint P₁ t)
    (hG₂ : S.IsGoodPoint P₂ t) :
    ∃ ε : FrameGroupoidRing k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank →+* HahnRing κ, IsPointOf (separablePart k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal) ε ∧ pointSource ε = S.sectionAt P₁ ∧
      IsUnit (pointTarget ε S.f) ∧ (∀ c, pointTarget ε c - S.sectionAt P₂ c ∈ Ideal.span {t ^ m}) ∧
      (∀ j, S.jetVectorAt P₁ j - ∑ s, S.jetVectorAt P₂ s * pointMatrix ε s j ∈ Ideal.span {t ^ m}) := by
  classical
  obtain ⟨p, e, hp, hch, hq⟩ : ∃ p e : ℕ, Fact p.Prime ∧ CharP k p ∧ q = p ^ e :=
    ⟨S.p, S.e, S.p_prime, S.charP, S.q_eq⟩
  subst hq
  have hm0 : 0 < m := by
    have h1 := S.consts
    have h2 := S.innerBound_le
    have h3 := S.m_eq
    unfold AdmissibleExponents at h1
    omega
  have hmq : m ≤ p ^ e := S.m_le_q
  haveI : Algebra.FiniteType k A := S.finiteType
  haveI : IsReduced A := S.isReduced
  have hprime : Q.baseIdeal.IsPrime := S.ideal_isPrime
  obtain ⟨_, _, hF3, hF4, _⟩ := frame_groupoid_foundations
  unfold FrobeniusTwistedEtaleCharts at hF3
  unfold AdicLiftOfPoints at hF4
  have hleA : Q.baseIdeal ^ m ≤ (Ideal.map a Q.baseIdeal ^ m).comap a := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  have hleB : Q.baseIdeal ^ m ≤ (Ideal.map a Q.baseIdeal ^ m).comap b := by
    rw [hIS, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  let aM : A ⧸ Q.baseIdeal ^ m →ₐ[k] B ⧸ Ideal.map a Q.baseIdeal ^ m := Ideal.quotientMapₐ _ a hleA
  let bM : A ⧸ Q.baseIdeal ^ m →ₐ[k] B ⧸ Ideal.map a Q.baseIdeal ^ m := Ideal.quotientMapₐ _ b hleB
  have haM : ∀ x : A, aM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a x) := fun x => rfl
  have hbM : ∀ x : A, bM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b x) := fun x => rfl
  obtain ⟨aT, bT, can, haT, hbT, haTe, hbTe, hcaT, hcbT, hcan, hcanp, hbija, hbijb⟩ :=
    hF3 k p e m hm0 hmq A Q.baseIdeal hprime S.dim S.liftedCoordinates S.liftedCoordinates_etale
      S.truncatedJetMap S.truncatedJetMap_pow B a b hIS l β hβa hβb aM bM haM hbM
  obtain ⟨xT, hxT, hxTs, hxTt, hxTrel⟩ :=
    Rees.exists_jet_transition_for_smooth_pair k p e m hm0 hmq A K Q 𝔠 hQ hprime S.truncatedJetMap
      S.truncatedJetMap_pow S.jetData S.jetElements S.isJetOf S.presented B KB a b ha hb hIS h𝔠 φa φb hφa hφb
      QB hQB l β aT bT can aM bM haM hbM hcaT hcbT hbija hbijb
  haveI : IsNoetherianRing (powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β) :=
    isNoetherianRing_twistedAlgebra (k := k) p e (Ideal.map a Q.baseIdeal) l β
  have hxTI : IsPointOf S.groupoidIdeal xT := le_trans hI hxT
  have ht0' : t ≠ 0 := by
    rintro rfl
    rw [HahnNorm.hahnNorm_zero] at ht0
    exact lt_irrefl _ ht0
  haveI := HahnNorm.isHausdorff_of_hahnNorm_lt_one ht0' ht1
  haveI := HahnNorm.isPrecomplete_of_hahnNorm_lt_one ht0' ht1
  have hcomp : IsAdicComplete (Ideal.span {t}) (HahnRing κ) := {}
  set g : B →+* HahnRing κ := η.comp (algebraMap B D) with hg
  have hgpow : Ideal.map a Q.baseIdeal ^ m ≤ (Ideal.span {t ^ m}).comap g :=
    pow_le_comap_span_pow g _ t hIY m
  let ρm : B ⧸ Ideal.map a Q.baseIdeal ^ m →+* HahnRing κ ⧸ Ideal.span {t ^ m} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp g) (fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hgpow hx)
  have hρm : ∀ y : B, ρm (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (g y) := fun y => rfl
  have hsec : ∀ (P : Q.FibrePoint (HahnRing κ)) (φ : K →+* KB) (c : A →ₐ[k] B)
      (hφc : φ.comp (algebraMap A K) = (algebraMap B KB).comp c)
      (hD : ∀ ν x, x ∈ Q.piece ν → φ x ∈ D)
      (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨φ x, hD ν x hx⟩) (x : A),
      P.eval (algebraMap A Q.bigradedAlgebra x) = g (c x) := by
    intro P φ c hφc hD hP x
    rw [algebraMap_reesAlgebra_eq_el Q x (algebraMap_mem_degreeZero Q x)]
    have h := hP 0 (algebraMap A K x) (algebraMap_mem_degreeZero Q x)
    rw [hN1, mul_one] at h
    rw [h, hg, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    exact RingHom.congr_fun hφc x

  have h1 : (Ideal.Quotient.mk (Ideal.span {t ^ m})).comp (S.sectionAt P₁) =
      (ρm.comp (can : ↥(powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β) →+* B ⧸ Ideal.map a Q.baseIdeal ^ m)).comp (aT : ↥(powerSubalgebra k Q.baseIdeal (p ^ e)) →+* ↥(powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β)) := by
    ext c
    have e1 := AlgHom.congr_fun hcaT c
    simp only [AlgHom.comp_apply] at e1
    simp only [RingHom.comp_apply, RingHom.coe_coe, e1]
    rw [← S.jetLift_spec c, haM, hρm]
    unfold JetSetup.sectionAt
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hsec P₁ φa a hφa hDa hP₁]
  have h2 : ∀ i, Ideal.Quotient.mk (Ideal.span {t ^ m}) (g (β i)) =
      ρm (can (powerAdjoinSubalgebra.coordinate k (Ideal.map a Q.baseIdeal) (p ^ e) l β i)) := by
    intro i
    rw [hcan i, hρm]
  obtain ⟨ε, hεpt, hεs, hεt, hεM⟩ := hF4 k _ S.jetData.rank S.groupoidIdeal _ l (aT : ↥(powerSubalgebra k Q.baseIdeal (p ^ e)) →+* ↥(powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β)) (bT : ↥(powerSubalgebra k Q.baseIdeal (p ^ e)) →+* ↥(powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β))
    (powerAdjoinSubalgebra.coordinate k (Ideal.map a Q.baseIdeal) (p ^ e) l β) haTe hbTe xT hxTI hxTs hxTt
    (B ⧸ Ideal.map a Q.baseIdeal ^ m) (can : ↥(powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β) →+* B ⧸ Ideal.map a Q.baseIdeal ^ m) (HahnRing κ) t hcomp m hm0 ρm (S.sectionAt P₁)
    (fun i => g (β i)) h1 h2

  have htgt : ∀ c, Ideal.Quotient.mk (Ideal.span {t ^ m}) (pointTarget ε c) =
      Ideal.Quotient.mk (Ideal.span {t ^ m}) (S.sectionAt P₂ c) := by
    intro c
    have e0 := RingHom.congr_fun hεt c
    simp only [RingHom.comp_apply] at e0
    rw [e0]
    have e1 := AlgHom.congr_fun hcbT c
    simp only [AlgHom.comp_apply] at e1
    simp only [RingHom.coe_coe, e1]
    rw [← S.jetLift_spec c, hbM, hρm]
    unfold JetSetup.sectionAt
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hsec P₂ φb b hφb hDb hP₂]
  have htm : hahnNorm (t ^ m) < 1 := by
    rw [evaluationNorm_pow]
    exact pow_lt_one₀ (HahnNorm.hahnNorm_nonneg t) ht1 hm0.ne'
  refine ⟨ε, hεpt, hεs, ?_, fun c => Ideal.Quotient.eq.mp (htgt c), ?_⟩
  · have hG := hG₂
    unfold JetSetup.IsGoodPoint at hG
    have hu : IsUnit (S.sectionAt P₂ S.f) := hG.2.2.1
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp (htgt S.f))
    rw [HahnNorm.isUnit_iff_hahnNorm_eq_one] at hu ⊢
    have hd : hahnNorm (z * t ^ m) < 1 := by
      rw [HahnNorm.hahnNorm_mul]
      calc hahnNorm z * hahnNorm (t ^ m) ≤ 1 * hahnNorm (t ^ m) :=
            mul_le_mul_of_nonneg_right (HahnNorm.hahnNorm_le_one z) (HahnNorm.hahnNorm_nonneg _)
        _ < 1 := by rw [one_mul]; exact htm
    have heq : pointTarget ε S.f = S.sectionAt P₂ S.f + z * t ^ m := by rw [hz]; ring
    apply le_antisymm (HahnNorm.hahnNorm_le_one _)
    rw [heq]
    have h3 := HahnNorm.hahnNorm_add_le_max (S.sectionAt P₂ S.f + z * t ^ m) (-(z * t ^ m))
    rw [add_neg_cancel_right, hu, HahnNorm.hahnNorm_neg] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr hd)

  · intro j
    have hpts := Rees.points_of_jetBasisChangeIdeal_iff
    unfold Rees.PointsOfJetBasisChangeIdealIff at hpts
    obtain ⟨εT, -, -, hεTM⟩ := (hpts k _ S.jetData _ xT).mp hxT
    have hdeg : ∀ s l, pointMatrix xT s l ≠ 0 → S.jetData.degree s = S.jetData.degree l := by
      intro s l h
      rw [← hεTM] at h
      exact εT.5 s l h
    have hM : ∀ s l, Ideal.Quotient.mk (Ideal.span {t ^ m}) (pointMatrix ε s l) =
        ρm (can (pointMatrix xT s l)) := by
      intro s l
      have := congrArg (fun M => M s l) hεM
      simpa using this
    have hql : ∀ y : B ⧸ Ideal.map a Q.baseIdeal ^ m,
        Ideal.Quotient.mk _ (quotientLift (Ideal.map a Q.baseIdeal ^ m) y) = y := by
      intro y
      unfold quotientLift
      exact Function.surjInv_eq _ y
    have hlift : ∀ y, ρm y = Ideal.Quotient.mk _ (g (quotientLift (Ideal.map a Q.baseIdeal ^ m) y)) := by
      intro y
      conv_lhs => rw [← hql y]
      exact hρm _
    have hmem : ∀ s, S.jetElements s ∈ Q.piece (S.jetData.degree s) := fun s =>
      (⟨_, rfl⟩ : ∃ h : S.jetElements s ∈ Q.piece (S.jetData.degree s),
        S.jetVectorAt P₁ s = P₁.eval (Q.generator h)).fst
    have hjv : ∀ (P : Q.FibrePoint (HahnRing κ)) s, S.jetVectorAt P s = P.eval (Q.generator (hmem s)) :=
      fun P s => rfl

    have hF2 : ∀ ν (z : KB), z ∈ Ideal.map a Q.baseIdeal ^ m • QB.piece ν →
        ∃ hz : z ∈ D, t ^ m * N ν ∣ η ⟨z, hz⟩ := by
      intro ν z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr y hy
        obtain ⟨hyD, hNy⟩ := hDQB ν y hy
        refine ⟨D.smul_mem hyD r, ?_⟩
        have hxy : (⟨r • y, D.smul_mem hyD r⟩ : D) = algebraMap B D r * ⟨y, hyD⟩ := by
          apply Subtype.ext
          simp [Algebra.smul_def]
        rw [hxy, map_mul]
        exact mul_dvd_mul (Ideal.mem_span_singleton.mp (hgpow hr)) hNy
      · rintro x y ⟨hxD, hx'⟩ ⟨hyD, hy'⟩
        refine ⟨add_mem hxD hyD, ?_⟩
        have hxy : (⟨x + y, add_mem hxD hyD⟩ : D) = ⟨x, hxD⟩ + ⟨y, hyD⟩ := rfl
        rw [hxy, map_add]
        exact dvd_add hx' hy'
    obtain ⟨hzD, hdiv⟩ := hF2 _ _ (hxTrel j)
    have hsplit : (⟨_, hzD⟩ : D) = ⟨φa (S.jetElements j), hDa _ _ (hmem j)⟩ -
        ∑ s : {s : Fin S.jetData.rank // S.jetData.degree s = S.jetData.degree j},
          algebraMap B D (quotientLift (Ideal.map a Q.baseIdeal ^ m) (can (pointMatrix xT s j))) *
            ⟨φb (S.jetElements s), hDb _ _ (hmem s)⟩ := by
      apply Subtype.ext
      simp
    rw [hsplit, map_sub, map_sum] at hdiv
    simp only [map_mul] at hdiv
    rw [← hP₁ _ _ (hmem j)] at hdiv
    have hsum : ∑ s : {s : Fin S.jetData.rank // S.jetData.degree s = S.jetData.degree j},
          η (algebraMap B D (quotientLift (Ideal.map a Q.baseIdeal ^ m) (can (pointMatrix xT s j)))) *
            η ⟨φb (S.jetElements s), hDb _ _ (hmem s)⟩ =
        (∑ s : {s : Fin S.jetData.rank // S.jetData.degree s = S.jetData.degree j},
          g (quotientLift (Ideal.map a Q.baseIdeal ^ m) (can (pointMatrix xT s j))) * S.jetVectorAt P₂ s) *
            N (S.jetData.degree j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have hNs : N (S.jetData.degree s) = N (S.jetData.degree j) := congrArg N s.2
      rw [← hP₂ _ _ (hmem s), hjv P₂ s, hNs]
      simp only [hg, RingHom.comp_apply]
      ring
    rw [hsum, ← hjv P₁ j, ← sub_mul] at hdiv
    have hX := (mul_dvd_mul_iff_right (hN _)).mp hdiv
    have hX' := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hX)
    rw [map_sub, map_sum] at hX'
    simp only [map_mul] at hX'
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
    simp only [map_mul]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun s => S.jetData.degree s = S.jetData.degree j)]
    have hzero : ∑ s : {s : Fin S.jetData.rank // ¬ S.jetData.degree s = S.jetData.degree j},
        Ideal.Quotient.mk (Ideal.span {t ^ m}) (S.jetVectorAt P₂ s) *
          Ideal.Quotient.mk (Ideal.span {t ^ m}) (pointMatrix ε s j) = 0 := by
      refine Finset.sum_eq_zero (fun s _ => ?_)
      have h0 : pointMatrix xT s j = 0 := by
        by_contra h
        exact s.2 (hdeg _ _ h)
      rw [hM, h0, map_zero, map_zero, mul_zero]
    rw [hzero, add_zero]
    have hsub : ∑ s : {s : Fin S.jetData.rank // S.jetData.degree s = S.jetData.degree j},
        Ideal.Quotient.mk (Ideal.span {t ^ m}) (S.jetVectorAt P₂ s) *
          Ideal.Quotient.mk (Ideal.span {t ^ m}) (pointMatrix ε s j) =
        ∑ s : {s : Fin S.jetData.rank // S.jetData.degree s = S.jetData.degree j},
          Ideal.Quotient.mk (Ideal.span {t ^ m}) (g (quotientLift (Ideal.map a Q.baseIdeal ^ m) (can (pointMatrix xT s j)))) *
            Ideal.Quotient.mk (Ideal.span {t ^ m}) (S.jetVectorAt P₂ s) := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [hM, hlift, mul_comm]
    rw [hsub]
    exact hX'

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
