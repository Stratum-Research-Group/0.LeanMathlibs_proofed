import Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.ReesLocalization
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension

namespace Desingularization.FunctorialResolution.SetupOverBase.BasisCharts

lemma finiteType_of_tower_away {k B R : Type u} [Field k] [CommRing B] [CommRing R] [Algebra k B] [Algebra B R]
    (hkB : Algebra.FiniteType k B) (hBR : Algebra.FiniteType B R) (t : R) :
    letI : Algebra k R := ((algebraMap B R).comp (algebraMap k B)).toAlgebra
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) t
    Algebra.FiniteType k[X] R := by
  letI : Algebra k R := ((algebraMap B R).comp (algebraMap k B)).toAlgebra
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) t
  haveI : IsScalarTower k B R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k R := Algebra.FiniteType.trans hkB hBR
  haveI : IsScalarTower k k[X] R := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap k R a = aeval t (Polynomial.C a)
    rw [Polynomial.aeval_C])
  exact Algebra.FiniteType.of_restrictScalars_finiteType k k[X] R

lemma finiteType_chart {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (hSS : Algebra.FiniteType A Q.bigradedAlgebra) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Algebra.FiniteType A (Q.Chart h₁ h₂) := by
  haveI : Algebra.FiniteType Q.bigradedAlgebra (Q.Chart h₁ h₂) := by
    unfold BigradedData.Chart
    infer_instance
  exact Algebra.FiniteType.trans hSS this

lemma chartConditions_of_mul_eq_zero (k : Type u) [Field k] {C KC : Type u} [CommRing C] [CommRing KC] [Algebra C KC] [Algebra k C]
    (QC : BigradedData C KC) {n n' : ℕ} {m₁ m₂ : KC} (h₁ : m₁ ∈ QC.piece (n + 1, 0)) (h₂ : m₂ ∈ QC.piece (0, n' + 1))
    (h0 : m₁ * m₂ = 0) (h h₃ : ℕ) :
    letI : Algebra k (QC.Chart h₁ h₂) := ((algebraMap C (QC.Chart h₁ h₂)).comp (algebraMap k C)).toAlgebra
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (QC.chartParameter h₁ h₂)
    Algebra.Smooth k[X] (Localization.Away (QC.chartParameter h₁ h₂)) ∧
    (∀ P : PrimeSpectrum (Localization.Away (QC.chartParameter h₁ h₂)),
      Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (QC.chartParameter h₁ h₂))
        P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (QC.chartParameter h₁ h₂)))) = 0) ∧
    QC.chartParameter h₁ h₂ ^ h ∈ fittingIdeal (QC.Chart h₁ h₂) (KaehlerDifferential k[X] (QC.Chart h₁ h₂)) 0 ∧
    ∀ F : GenericallySmoothFamily k (QC.Chart h₁ h₂), F.parameter = QC.chartParameter h₁ h₂ → AnnihilatesH1Cotangent F h₃ := by
  letI : Algebra k (QC.Chart h₁ h₂) := ((algebraMap C (QC.Chart h₁ h₂)).comp (algebraMap k C)).toAlgebra
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (QC.chartParameter h₁ h₂)
  have hg : QC.generator h₁ * QC.generator h₂ = 0 := by
    apply Subtype.ext
    show bigradedMonomial (n + 1, 0) m₁ * bigradedMonomial (0, n' + 1) m₂ = 0
    simp [bigradedMonomial, AddMonoidAlgebra.single_mul_single, h0]
  haveI : Subsingleton (QC.Chart h₁ h₂) := by
    unfold BigradedData.Chart
    rw [hg]
    exact IsLocalization.subsingleton (M := Submonoid.powers (0 : QC.bigradedAlgebra)) ⟨1, pow_one _⟩
  haveI : Subsingleton (Localization.Away (QC.chartParameter h₁ h₂)) :=
    (algebraMap (QC.Chart h₁ h₂) (Localization.Away (QC.chartParameter h₁ h₂))).codomain_trivial
  refine ⟨smooth_of_subsingleton, fun P => (false_of_primeSpectrum_of_subsingleton P).elim,
    mem_ideal_of_subsingleton _ _, fun F _ => ?_⟩
  intro x
  exact smul_eq_zero_of_subsingleton _ _

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma good_chart_of_idempotent (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {e : K} (he0 : e ∈ Q.piece 0)
    (hei : IsIdempotentElem e) {a : ℕ} (hrel : ∀ Qe : BigradedData A (Localization.Away e), IsRestriction Q e Qe → HasRelativeDimension k Qe a)
    {p p' : ℕ} {x x' : K} (hx : x ∈ Q.piece (p + 1, 0)) (hx' : x' ∈ Q.piece (0, p' + 1)) :
    SmoothOfDimension a k[X] (Localization.Away (Q.chartParameter (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)))
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.polynomialAlgebraOf (chartScalars k Q (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)) (chartCoordinate Q (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0))) := by
  have hR := DimensionDecomposition.restrictToIdempotent_isRestriction Q e
  have H := (DimensionDecomposition.hasRelativeDimension_iff_chart k
    (DimensionDecomposition.restrictToIdempotent Q e) a).1 (hrel _ hR)
  have g₁ : algebraMap K (Localization.Away e) (x * e) ∈
      (DimensionDecomposition.restrictToIdempotent Q e).piece (p + 1, 0) :=
    ⟨x * e, mul_idempotent_mem_piece Q hx he0, rfl⟩
  have g₂ : algebraMap K (Localization.Away e) (x' * e) ∈
      (DimensionDecomposition.restrictToIdempotent Q e).piece (0, p' + 1) :=
    ⟨x' * e, mul_idempotent_mem_piece Q hx' he0, rfl⟩
  have hy : x * e * e = x * e := by rw [mul_assoc, hei.eq]
  have H' := (DimensionDecomposition.chartSmoothOfDimension_restrict_iff Q e hei _ hR
    (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0) g₁ g₂ rfl rfl hy k a).2
    (H _ _ _ _ g₁ g₂)
  exact (good_away_chart_iff k Q a _ _).2 H'

variable {C KC : Type u} [CommRing C] [CommRing KC] [Algebra C KC] [Algebra A C]

def mapGenerators (Q : BigradedData A K) (φ : K →+* KC) (e : K) (ν : ℕ × ℕ) : Set KC := (fun x => φ (x * e)) '' (Q.piece ν : Set K)

lemma mapGenerators_subset (Q : BigradedData A K) (QC : BigradedData C KC) (φ : K →+* KC) (hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν)
    {e : K} (he0 : e ∈ Q.piece 0) (ν : ℕ × ℕ) : mapGenerators Q φ e ν ⊆ QC.piece ν := by
  rintro _ ⟨x, hx, rfl⟩
  exact hM ν _ (mul_idempotent_mem_piece Q hx he0)

private lemma coeff_mem_piece_of_mem (Q : BigradedData A K)
    {s : AddMonoidAlgebra K (ℕ × ℕ)} (hs : s ∈ Q.bigradedAlgebra) (μ : ℕ × ℕ) : s.coeff μ ∈ Q.piece μ := by
  classical
  induction hs using Algebra.adjoin_induction generalizing μ with
  | mem x hx =>
    obtain ⟨ν, y, hy, rfl⟩ := hx
    simp only [bigradedMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hy
    · exact zero_mem _
  | algebraMap a =>
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · rw [← h, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ a Q.one_mem_piece
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx μ) (hy μ)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Submodule.sum_mem _ fun a₁ _ => Submodule.sum_mem _ fun a₂ _ => ?_
    split_ifs with h
    · exact h ▸ Q.mul_mem_piece _ _ _ _ (hx a₁) (hy a₂)
    · exact zero_mem _

private lemma coe_one_tmul_eq_map (φ : K →+* KC) (Q : BigradedData A K) (QC : BigradedData C KC)
    (Φ : TensorProduct A C Q.bigradedAlgebra ≃ₐ[C] QC.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : C),
      ((Φ (b ⊗ₜ Q.generator hx) : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap C KC b * φ x))
    (s : Q.bigradedAlgebra) :
    ((Φ ((1 : C) ⊗ₜ s) : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)) =
      AddMonoidAlgebra.mapRingHom (ℕ × ℕ) φ (s : AddMonoidAlgebra K (ℕ × ℕ)) := by
  obtain ⟨s, hs⟩ := s
  show ((Φ ((1 : C) ⊗ₜ ⟨s, hs⟩) : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)) =
      AddMonoidAlgebra.mapRingHom (ℕ × ℕ) φ s
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨ν, y, hy, rfl⟩ := hx
    have h1 := hΦ ν y hy 1
    rw [map_one, one_mul] at h1
    refine h1.trans ?_
    simp only [bigradedMonomial, AddMonoidAlgebra.mapRingHom_single]
  | algebraMap a =>
    have h0 : algebraMap A K a ∈ Q.piece 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ a Q.one_mem_piece
    have e1 : (⟨algebraMap A _ a, Subalgebra.algebraMap_mem _ a⟩ : Q.bigradedAlgebra) = Q.generator h0 :=
      Subtype.ext (by simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.coe_algebraMap])
    rw [e1, hΦ, map_one, one_mul]
    simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.mapRingHom_single]
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, TensorProduct.tmul_add, map_add, Subalgebra.coe_add, ihx, ihy, map_add]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    have e2 : (1 : C) ⊗ₜ[A] ((⟨x, hx⟩ : Q.bigradedAlgebra) * ⟨y, hy⟩) =
        ((1 : C) ⊗ₜ ⟨x, hx⟩) * ((1 : C) ⊗ₜ ⟨y, hy⟩) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [e, e2, map_mul, Subalgebra.coe_mul, ihx, ihy, map_mul]

lemma mem_span_mapGenerators {𝔠 IS : Ideal A} (φ : K →+* KC)
    (hα : ∀ a, φ (algebraMap A K a) = algebraMap C KC (algebraMap A C a))
    {Q : BigradedData A K} (hQ : IsReesData Q 𝔠 IS) (QC : BigradedData C KC) (hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν)
    (Φ : TensorProduct A C Q.bigradedAlgebra ≃ₐ[C] QC.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : C),
      ((Φ (b ⊗ₜ Q.generator hx) : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap C KC b * φ x))
    (e : K) {ν : ℕ × ℕ} {z : KC} (hz : z ∈ QC.piece ν) (hze : z * φ e = z) : z ∈ Submodule.span C (mapGenerators Q φ e ν) := by
  obtain ⟨w, hw⟩ := Φ.surjective (QC.generator hz)
  have key : ∀ (w : TensorProduct A C Q.bigradedAlgebra) (μ : ℕ × ℕ),
      ((Φ w : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)).coeff μ * φ e ∈
        Submodule.span C (mapGenerators Q φ e μ) := by
    intro w μ
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b s =>
      have e1 : b ⊗ₜ[A] s = b • ((1 : C) ⊗ₜ[A] s) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e1, map_smul, Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        coe_one_tmul_eq_map φ Q QC Φ hΦ s, AddMonoidAlgebra.coeff_mapRingHom, smul_mul_assoc, ← map_mul]
      exact Submodule.smul_mem _ b (Submodule.subset_span ⟨_, coeff_mem_piece_of_mem Q s.2 μ, rfl⟩)
    | add x y hx hy =>
      rw [map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
      exact add_mem hx hy
  have h1 := key w ν
  have hc : ((QC.generator hz : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)).coeff ν = z := by
    simp [BigradedData.generator, bigradedMonomial]
  rw [hw, hc, hze] at h1
  exact h1

private lemma finrank_fibre_eq_of_formallyEtale {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    (P : PrimeSpectrum T) :
    Module.finrank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[T] Ω[T⁄R]) =
      Module.finrank (P.asIdeal.comap (algebraMap S T)).ResidueField
        ((P.asIdeal.comap (algebraMap S T)).ResidueField ⊗[S] Ω[S⁄R]) := by
  classical
  set p := P.asIdeal.comap (algebraMap S T) with hp
  letI : Algebra p.ResidueField P.asIdeal.ResidueField :=
    (Ideal.ResidueField.map p P.asIdeal (algebraMap S T) rfl).toAlgebra
  haveI : IsScalarTower S T P.asIdeal.ResidueField := inferInstance
  haveI : IsScalarTower S p.ResidueField P.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq (fun s => by
      show _ = Ideal.ResidueField.map p P.asIdeal (algebraMap S T) rfl (algebraMap S _ s)
      rw [Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply])
  have e1 := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl P.asIdeal.ResidueField P.asIdeal.ResidueField)
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm
  have e2 := TensorProduct.AlgebraTensorModule.cancelBaseChange S T P.asIdeal.ResidueField
    P.asIdeal.ResidueField Ω[S⁄R]
  have e3 := TensorProduct.AlgebraTensorModule.cancelBaseChange S p.ResidueField P.asIdeal.ResidueField
    P.asIdeal.ResidueField Ω[S⁄R]
  rw [e1.finrank_eq, e2.finrank_eq, ← e3.finrank_eq, Module.finrank_baseChange]

private lemma smooth_and_finrank_of_etale {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra.Etale S T] (D : ℕ)
    (hS : Algebra.Smooth R S)
    (hD : ∀ P : PrimeSpectrum S,
      Module.finrank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[S] Ω[S⁄R]) = D) :
    Algebra.Smooth R T ∧ ∀ P : PrimeSpectrum T,
      Module.finrank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[T] Ω[T⁄R]) = D := by
  refine ⟨Algebra.Smooth.comp R S T, fun P => ?_⟩
  rw [finrank_fibre_eq_of_formallyEtale (S := S) P]
  exact hD ⟨P.asIdeal.comap (algebraMap S T), inferInstance⟩

private lemma smooth_and_finrank_of_span {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (D : ℕ)
    (s : Set S) (hs : Ideal.span s = ⊤)
    (H : ∀ r ∈ s, Algebra.Smooth R (Localization.Away r) ∧ ∀ P : PrimeSpectrum (Localization.Away r),
      Module.finrank P.asIdeal.ResidueField
        (P.asIdeal.ResidueField ⊗[Localization.Away r] Ω[Localization.Away r⁄R]) = D) :
    Algebra.Smooth R S ∧ ∀ P : PrimeSpectrum S,
      Module.finrank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[S] Ω[S⁄R]) = D := by
  have key : ∀ (I J : Ideal S) [I.IsPrime] [J.IsPrime], I = J →
      Module.finrank I.ResidueField (I.ResidueField ⊗[S] Ω[S⁄R]) =
        Module.finrank J.ResidueField (J.ResidueField ⊗[S] Ω[S⁄R]) := by
    intro I J _ _ h
    subst h
    rfl
  refine ⟨?_, fun P => ?_⟩
  · rw [← RingHom.smooth_algebraMap]
    refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap R S) s hs (fun r => ?_)
    rw [← IsScalarTower.algebraMap_eq]
    exact RingHom.smooth_algebraMap.2 (H r r.2).1
  · have hcover : ∃ r ∈ s, r ∉ P.asIdeal := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      have hle : Ideal.span s ≤ P.asIdeal := Ideal.span_le.2 h
      rw [hs] at hle
      exact P.isPrime.ne_top (top_le_iff.1 hle)
    obtain ⟨r, hr, hrP⟩ := hcover
    have hdisj : Disjoint (Submonoid.powers r : Set S) P.asIdeal :=
      (Ideal.disjoint_powers_iff_notMem_of_isPrime r).mpr hrP
    haveI hP' : (P.asIdeal.map (algebraMap S (Localization.Away r))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers r) _ P.asIdeal P.isPrime hdisj
    have hc : (P.asIdeal.map (algebraMap S (Localization.Away r))).comap
        (algebraMap S (Localization.Away r)) = P.asIdeal :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers r) _ P.isPrime hdisj
    have h1 := (H r hr).2 ⟨_, hP'⟩
    haveI : Algebra.FormallyEtale S (Localization.Away r) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
    rw [finrank_fibre_eq_of_formallyEtale (R := R) (S := S) (T := Localization.Away r) ⟨_, hP'⟩] at h1
    rw [← key _ _ hc]
    exact h1

private lemma etale_of_smooth_of_subsingleton {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Smooth R S] [Subsingleton Ω[S⁄R]] : Algebra.Etale R S := by
  have : Algebra.FormallyUnramified R S := ⟨inferInstance⟩
  exact Algebra.Etale.iff_formallyUnramified_and_smooth.2 ⟨this, inferInstance⟩

private lemma etale_of_tensor_equiv {R S B₀ B₁ : Type u} [CommRing R] [CommRing S] [CommRing B₀] [CommRing B₁]
    [Algebra R S] [Algebra R B₀] [Algebra S B₁] [Algebra.Etale R S] (Φ : S ⊗[R] B₀ ≃ₐ[S] B₁) :
    letI : Algebra B₀ B₁ := (Φ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
    Algebra.Etale B₀ B₁ := by
  letI : Algebra B₀ B₁ := (Φ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
  let e : B₀ ⊗[R] S ≃+* B₁ :=
    (Algebra.TensorProduct.comm R B₀ S).toRingEquiv.trans Φ.toRingEquiv
  have he : ∀ b : B₀, e (algebraMap B₀ (B₀ ⊗[R] S) b) = algebraMap B₀ B₁ b := by
    intro b
    rfl
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) he)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
private lemma smooth_and_finrank_away_of_base (k : Type u) [Field k] [Algebra k A] [Algebra k C]
    [IsScalarTower k A C] (φ : K →+* KC)
    (Q : BigradedData A K) (QC : BigradedData C KC) (hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν)
    [Algebra Q.bigradedAlgebra QC.bigradedAlgebra] [Algebra.Etale Q.bigradedAlgebra QC.bigradedAlgebra]
    (hβgen : ∀ (ν : ℕ × ℕ) (z : K) (hz : z ∈ Q.piece ν),
      algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator hz) = QC.generator (hM ν z hz))
    (hβalg : ∀ c : A, algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (algebraMap A Q.bigradedAlgebra c) =
      algebraMap C QC.bigradedAlgebra (algebraMap A C c))
    {n n' : ℕ} {m₁ m₂ : KC} (h₁ : m₁ ∈ QC.piece (n + 1, 0)) (h₂ : m₂ ∈ QC.piece (0, n' + 1))
    {y₁ y₂ : K} (hy₁ : y₁ ∈ Q.piece (n + 1, 0)) (hy₂ : y₂ ∈ Q.piece (0, n' + 1))
    {g₁ g₂ : KC} (hg₁ : g₁ ∈ QC.piece (n + 1, 0)) (hg₂ : g₂ ∈ QC.piece (0, n' + 1))
    (hxg₁ : φ y₁ = g₁) (hxg₂ : φ y₂ = g₂) (a : ℕ)
    (r : Localization.Away (QC.chartParameter h₁ h₂))
    (hrdef : r = algebraMap QC.bigradedAlgebra (Localization.Away (QC.chartParameter h₁ h₂))
      (QC.generator hg₁ * QC.generator hg₂))
    (HQ : SmoothOfDimension a k[X] (Localization.Away (Q.chartParameter hy₁ hy₂))
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.polynomialAlgebraOf
        (chartScalars k Q hy₁ hy₂) (chartCoordinate Q hy₁ hy₂))) :
    letI := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.polynomialAlgebraOf
      (chartScalars k QC h₁ h₂) (chartCoordinate QC h₁ h₂)
    SmoothOfDimension a k[X] (Localization.Away r) inferInstance := by
  letI iY : Algebra k[X] (Localization.Away (QC.chartParameter h₁ h₂)) :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.polynomialAlgebraOf
      (chartScalars k QC h₁ h₂) (chartCoordinate QC h₁ h₂)
  letI iQ : Algebra k[X] (Localization.Away (Q.chartParameter hy₁ hy₂)) :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.polynomialAlgebraOf
      (chartScalars k Q hy₁ hy₂) (chartCoordinate Q hy₁ hy₂)
  have HQ' : Algebra.Smooth k[X] (Localization.Away (Q.chartParameter hy₁ hy₂)) ∧
      ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter hy₁ hy₂)),
        Module.finrank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[Localization.Away (Q.chartParameter hy₁ hy₂)]
          Ω[Localization.Away (Q.chartParameter hy₁ hy₂)⁄k[X]]) = a := HQ
  have e₁ : algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator hy₁) = QC.generator hg₁ :=
    (hβgen _ _ hy₁).trans (Subtype.ext (by simp [BigradedData.generator, bigradedMonomial, hxg₁]))
  have e₂ : algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator hy₂) = QC.generator hg₂ :=
    (hβgen _ _ hy₂).trans (Subtype.ext (by simp [BigradedData.generator, bigradedMonomial, hxg₂]))
  have e₃ : algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator (Q.piece_step 0 n' hy₂)) =
      QC.generator (QC.piece_step 0 n' hg₂) :=
    (hβgen _ _ _).trans (Subtype.ext (by simp [BigradedData.generator, bigradedMonomial, hxg₂]))
  have hr : IsUnit (algebraMap (Localization.Away (QC.chartParameter h₁ h₂)) (Localization.Away r) r) :=
    IsLocalization.Away.algebraMap_isUnit r
  have hι : ∀ z : QC.bigradedAlgebra, algebraMap QC.bigradedAlgebra (Localization.Away r) z =
      algebraMap (Localization.Away (QC.chartParameter h₁ h₂)) (Localization.Away r)
        (algebraMap (QC.Chart h₁ h₂) (Localization.Away (QC.chartParameter h₁ h₂))
          (algebraMap QC.bigradedAlgebra (QC.Chart h₁ h₂) z)) := fun z =>
    (IsScalarTower.algebraMap_apply QC.bigradedAlgebra (Localization.Away (QC.chartParameter h₁ h₂))
      (Localization.Away r) z).trans (congrArg _
        (IsScalarTower.algebraMap_apply QC.bigradedAlgebra (QC.Chart h₁ h₂)
          (Localization.Away (QC.chartParameter h₁ h₂)) z))
  have hu : IsUnit (((algebraMap QC.bigradedAlgebra (Localization.Away r)).comp
      (algebraMap Q.bigradedAlgebra QC.bigradedAlgebra)) (Q.generator hy₁ * Q.generator hy₂)) := by
    rw [RingHom.comp_apply, map_mul, e₁, e₂,
      IsScalarTower.algebraMap_apply QC.bigradedAlgebra (Localization.Away (QC.chartParameter h₁ h₂)), ← hrdef]
    exact hr
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : Q.Chart hy₁ hy₂ →+* Localization.Away r, ∀ z,
      ψ₀ (algebraMap Q.bigradedAlgebra (Q.Chart hy₁ hy₂) z) =
        algebraMap QC.bigradedAlgebra (Localization.Away r) (algebraMap Q.bigradedAlgebra QC.bigradedAlgebra z) :=
    ⟨IsLocalization.Away.lift _ hu, IsLocalization.Away.lift_eq _ hu⟩
  have c1 : ψ₀ (Q.chartParameter hy₁ hy₂) *
      algebraMap QC.bigradedAlgebra (Localization.Away r)
        (algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator hy₁ * Q.generator hy₂)) =
      algebraMap QC.bigradedAlgebra (Localization.Away r)
        (algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator (Q.piece_step 0 n' hy₂) * Q.generator hy₁)) := by
    rw [← hψ₀, ← hψ₀, ← map_mul, chartParameter_mul Q hy₁ hy₂]
  have c2 : algebraMap (Localization.Away (QC.chartParameter h₁ h₂)) (Localization.Away r)
        (algebraMap (QC.Chart h₁ h₂) (Localization.Away (QC.chartParameter h₁ h₂)) (QC.chartParameter h₁ h₂)) *
      algebraMap QC.bigradedAlgebra (Localization.Away r) (QC.generator h₁ * QC.generator h₂) =
      algebraMap QC.bigradedAlgebra (Localization.Away r) (QC.generator (QC.piece_step 0 n' h₂) * QC.generator h₁) := by
    rw [hι, hι, ← map_mul, ← map_mul, chartParameter_mul QC h₁ h₂]
  have hid : algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator (Q.piece_step 0 n' hy₂) * Q.generator hy₁) *
      (QC.generator h₁ * QC.generator h₂) =
      (QC.generator (QC.piece_step 0 n' h₂) * QC.generator h₁) *
        algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator hy₁ * Q.generator hy₂) := by
    rw [map_mul, map_mul, e₁, e₂, e₃]
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]
    congr 1
    ring
  have hv : IsUnit (algebraMap QC.bigradedAlgebra (Localization.Away r) (QC.generator h₁ * QC.generator h₂)) := by
    rw [hι]
    exact ((IsLocalization.Away.algebraMap_isUnit _).map _).map _
  have key : ψ₀ (Q.chartParameter hy₁ hy₂) =
      algebraMap (Localization.Away (QC.chartParameter h₁ h₂)) (Localization.Away r)
        (algebraMap (QC.Chart h₁ h₂) (Localization.Away (QC.chartParameter h₁ h₂)) (QC.chartParameter h₁ h₂)) := by
    have hu' : IsUnit (algebraMap QC.bigradedAlgebra (Localization.Away r)
        (algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator hy₁ * Q.generator hy₂))) := hu
    apply (hu'.mul hv).mul_right_cancel
    rw [← mul_assoc, c1, ← map_mul, hid, map_mul, ← c2]
    ring
  have hτ : IsUnit (ψ₀ (Q.chartParameter hy₁ hy₂)) := by
    rw [key]
    exact ((IsLocalization.Away.algebraMap_isUnit _).map _)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Localization.Away (Q.chartParameter hy₁ hy₂) →+* Localization.Away r, ∀ z,
      ψ (algebraMap (Q.Chart hy₁ hy₂) (Localization.Away (Q.chartParameter hy₁ hy₂)) z) = ψ₀ z :=
    ⟨IsLocalization.Away.lift _ hτ, IsLocalization.Away.lift_eq _ hτ⟩
  letI iψ : Algebra (Localization.Away (Q.chartParameter hy₁ hy₂)) (Localization.Away r) := ψ.toAlgebra
  haveI : IsScalarTower Q.bigradedAlgebra (Localization.Away (Q.chartParameter hy₁ hy₂)) (Localization.Away r) :=
    IsScalarTower.of_algebraMap_eq (fun z => by
      show _ = ψ _
      rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hy₁ hy₂)
        (Localization.Away (Q.chartParameter hy₁ hy₂)), hψ, hψ₀,
        IsScalarTower.algebraMap_apply Q.bigradedAlgebra QC.bigradedAlgebra (Localization.Away r)])
  haveI : Algebra.Etale QC.bigradedAlgebra (QC.Chart h₁ h₂) :=
    Algebra.Etale.of_isLocalizationAway (QC.generator h₁ * QC.generator h₂)
  haveI : Algebra.Etale (QC.Chart h₁ h₂) (Localization.Away (QC.chartParameter h₁ h₂)) :=
    Algebra.Etale.of_isLocalizationAway (QC.chartParameter h₁ h₂)
  haveI : Algebra.Etale (Localization.Away (QC.chartParameter h₁ h₂)) (Localization.Away r) :=
    Algebra.Etale.of_isLocalizationAway r
  haveI : Algebra.Etale QC.bigradedAlgebra (Localization.Away (QC.chartParameter h₁ h₂)) :=
    Algebra.Etale.comp _ (QC.Chart h₁ h₂) _
  haveI : Algebra.Etale QC.bigradedAlgebra (Localization.Away r) :=
    Algebra.Etale.comp _ (Localization.Away (QC.chartParameter h₁ h₂)) _
  haveI : Algebra.Etale Q.bigradedAlgebra (Localization.Away r) := Algebra.Etale.comp _ QC.bigradedAlgebra _
  haveI : Algebra.Etale Q.bigradedAlgebra (Q.Chart hy₁ hy₂) :=
    Algebra.Etale.of_isLocalizationAway (Q.generator hy₁ * Q.generator hy₂)
  haveI : Algebra.Etale (Q.Chart hy₁ hy₂) (Localization.Away (Q.chartParameter hy₁ hy₂)) :=
    Algebra.Etale.of_isLocalizationAway (Q.chartParameter hy₁ hy₂)
  haveI : Algebra.Etale Q.bigradedAlgebra (Localization.Away (Q.chartParameter hy₁ hy₂)) :=
    Algebra.Etale.comp _ (Q.Chart hy₁ hy₂) _
  haveI : Algebra.Etale (Localization.Away (Q.chartParameter hy₁ hy₂)) (Localization.Away r) :=
    Algebra.Etale.of_restrictScalars Q.bigradedAlgebra _ _
  have hsc : algebraMap k[X] (Localization.Away r) =
      (algebraMap (Localization.Away (Q.chartParameter hy₁ hy₂)) (Localization.Away r)).comp
        (algebraMap k[X] (Localization.Away (Q.chartParameter hy₁ hy₂))) := by
    rw [IsScalarTower.algebraMap_eq k[X] (Localization.Away (QC.chartParameter h₁ h₂)) (Localization.Away r)]
    apply Polynomial.ringHom_ext
    · intro c
      show algebraMap (Localization.Away (QC.chartParameter h₁ h₂)) (Localization.Away r)
          (Polynomial.eval₂ (chartScalars k QC h₁ h₂) (chartCoordinate QC h₁ h₂) (Polynomial.C c)) =
        ψ (Polynomial.eval₂ (chartScalars k Q hy₁ hy₂) (chartCoordinate Q hy₁ hy₂) (Polynomial.C c))
      rw [Polynomial.eval₂_C, Polynomial.eval₂_C, chartScalars.eq_1, chartScalars.eq_1]
      simp only [RingHom.comp_apply]
      rw [hψ, IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hy₁ hy₂), hψ₀, hβalg,
        ← IsScalarTower.algebraMap_apply k A C, hι,
        IsScalarTower.algebraMap_apply C QC.bigradedAlgebra (QC.Chart h₁ h₂)]
    · show algebraMap (Localization.Away (QC.chartParameter h₁ h₂)) (Localization.Away r)
          (Polynomial.eval₂ (chartScalars k QC h₁ h₂) (chartCoordinate QC h₁ h₂) Polynomial.X) =
        ψ (Polynomial.eval₂ (chartScalars k Q hy₁ hy₂) (chartCoordinate Q hy₁ hy₂) Polynomial.X)
      rw [Polynomial.eval₂_X, Polynomial.eval₂_X, chartCoordinate.eq_1, chartCoordinate.eq_1, hψ, key]
  haveI : IsScalarTower k[X] (Localization.Away (Q.chartParameter hy₁ hy₂)) (Localization.Away r) :=
    IsScalarTower.of_algebraMap_eq' hsc
  exact smooth_and_finrank_of_etale a HQ'.1 HQ'.2

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
lemma good_chart_of_smooth_localization (k : Type u) [Field k] [Algebra k A] [Algebra k C] [IsScalarTower k A C] [Algebra.Smooth A C]
    [Subsingleton (KaehlerDifferential A C)] (φ : K →+* KC)
    (hα : ∀ a, φ (algebraMap A K a) = algebraMap C KC (algebraMap A C a))
    (Q : BigradedData A K) (QC : BigradedData C KC) (hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν)
    (Φ : TensorProduct A C Q.bigradedAlgebra ≃ₐ[C] QC.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : C),
      ((Φ (b ⊗ₜ Q.generator hx) : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap C KC b * φ x))
    {e : K} (he0 : e ∈ Q.piece 0) (hei : IsIdempotentElem e) {a : ℕ}
    (hrel : ∀ Qe : BigradedData A (Localization.Away e), IsRestriction Q e Qe → HasRelativeDimension k Qe a)
    {n n' : ℕ} {m₁ m₂ : KC} (h₁ : m₁ ∈ QC.piece (n + 1, 0)) (h₂ : m₂ ∈ QC.piece (0, n' + 1))
    (hs₁ : m₁ ∈ Submodule.span C (mapGenerators Q φ e (n + 1, 0))) (hs₂ : m₂ ∈ Submodule.span C (mapGenerators Q φ e (0, n' + 1))) :
    SmoothOfDimension a k[X] (Localization.Away (QC.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.polynomialAlgebraOf (chartScalars k QC h₁ h₂) (chartCoordinate QC h₁ h₂)) := by
  letI iY : Algebra k[X] (Localization.Away (QC.chartParameter h₁ h₂)) :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.polynomialAlgebraOf
      (chartScalars k QC h₁ h₂) (chartCoordinate QC h₁ h₂)
  show Algebra.Smooth k[X] (Localization.Away (QC.chartParameter h₁ h₂)) ∧
    ∀ P : PrimeSpectrum (Localization.Away (QC.chartParameter h₁ h₂)),
      Module.finrank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[Localization.Away (QC.chartParameter h₁ h₂)]
        Ω[Localization.Away (QC.chartParameter h₁ h₂)⁄k[X]]) = a
  haveI : Algebra.Etale A C := etale_of_smooth_of_subsingleton
  letI iβ : Algebra Q.bigradedAlgebra QC.bigradedAlgebra :=
    (Φ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
  haveI hEtβ : Algebra.Etale Q.bigradedAlgebra QC.bigradedAlgebra := etale_of_tensor_equiv Φ
  have hβgen : ∀ (ν : ℕ × ℕ) (z : K) (hz : z ∈ Q.piece ν),
      algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (Q.generator hz) = QC.generator (hM ν z hz) := by
    intro ν z hz
    apply Subtype.ext
    have h1 := hΦ ν z hz 1
    rw [map_one, one_mul] at h1
    exact h1
  have hβalg : ∀ c : A, algebraMap Q.bigradedAlgebra QC.bigradedAlgebra (algebraMap A Q.bigradedAlgebra c) =
      algebraMap C QC.bigradedAlgebra (algebraMap A C c) := by
    intro c
    show Φ ((1 : C) ⊗ₜ[A] algebraMap A Q.bigradedAlgebra c) = _
    rw [← Φ.commutes]
    congr 1
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
  have hunit : IsUnit (algebraMap QC.bigradedAlgebra (Localization.Away (QC.chartParameter h₁ h₂))
      (QC.generator h₁ * QC.generator h₂)) := by
    rw [IsScalarTower.algebraMap_apply QC.bigradedAlgebra (QC.Chart h₁ h₂)
      (Localization.Away (QC.chartParameter h₁ h₂))]
    exact (IsLocalization.Away.algebraMap_isUnit _).map _
  have hG₁ := mapGenerators_subset Q QC φ hM he0 (n + 1, 0)
  have hG₂ := mapGenerators_subset Q QC φ hM he0 (0, n' + 1)
  refine smooth_and_finrank_of_span a _
    (span_chart_generators_eq_top QC _ _ hG₁ hG₂ h₁ h₂ hs₁ hs₂ _ hunit) ?_
  intro r hr
  obtain ⟨g₁, g₂, k₁, k₂, hr⟩ := hr
  obtain ⟨x, hx, hxg⟩ := id k₁
  obtain ⟨x', hx', hxg'⟩ := id k₂
  exact smooth_and_finrank_away_of_base k φ Q QC hM hβgen hβalg h₁ h₂ (mul_idempotent_mem_piece Q hx he0)
    (mul_idempotent_mem_piece Q hx' he0) (hG₁ k₁) (hG₂ k₂) hxg hxg' a r hr
    (good_chart_of_idempotent k Q he0 hei hrel hx hx')

end

end Desingularization.FunctorialResolution.SetupOverBase.BasisCharts
