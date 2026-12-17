import Desingularization.FunctorialResolution.BlowupChartFiniteness.RatiosInChart
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NormsOfPowers
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartFiniteness

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealOverlaps

private lemma bsl_pointLiesOver_comp {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) {X Y : Subalgebra A K} (hXY : X ≤ Y) (P₁ : Y →+* HahnRing κ)
    (h : PointLiesOver P P₁) : PointLiesOver P (P₁.comp (Subalgebra.inclusion hXY).toRingHom) := by
  unfold PointLiesOver at h ⊢
  exact ⟨fun f ν xa xb ha hb hf hne => h.1 (Subalgebra.inclusion hXY f) ν xa xb ha hb hf hne,
    fun f => h.2 (Subalgebra.inclusion hXY f)⟩

private lemma bsl_vbs_mono {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type}
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (d : ℕ) {X Y : Subalgebra A K} (hXY : X ≤ Y) {f : K} (hf : f ∈ valuationBoundedSet S Ach J d X) :
    f ∈ valuationBoundedSet S Ach J d Y := by
  obtain ⟨hfX, hfB⟩ := hf
  exact ⟨hXY hfX, fun κ _ _ hκ P t P₁ hP hO i₀ y hy =>
    hfB κ hκ P t (P₁.comp (Subalgebra.inclusion hXY).toRingHom) hP (bsl_pointLiesOver_comp P hXY P₁ hO) i₀ y hy⟩

private lemma bsl_span_subset {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type}
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (d : ℕ) {X Y : Subalgebra A K} (hXY : X ≤ Y) :
    (Submodule.span Y (valuationBoundedSet S Ach J d X) : Set K) ⊆ valuationBoundedSet S Ach J d Y := by
  intro z hz
  rw [SetLike.mem_coe] at hz
  induction hz using Submodule.span_induction with
  | mem w hw => exact bsl_vbs_mono S Ach J d hXY hw
  | zero => exact ⟨Y.zero_mem, (boundedValuationIdeal S Ach J d Y).zero_mem⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨Y.add_mem ha1 hb1, (boundedValuationIdeal S Ach J d Y).add_mem ha2 hb2⟩
  | smul r a _ ha =>
    obtain ⟨ha1, ha2⟩ := ha
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact ⟨Y.mul_mem r.2 ha1, (boundedValuationIdeal S Ach J d Y).mul_mem_left r ha2⟩

private lemma bsl_clear_denominators {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {X : Subalgebra A K} {x : K}
    (hx : x ∈ X) (hxu : IsUnit x) (I : Ideal X) {r : adjoinInverse X x}
    (hr : r ∈ I.map (Subalgebra.inclusion (le_localization X x)).toRingHom) :
    ∃ M : ℕ, ∃ hM : x ^ M * (r : K) ∈ X, (⟨_, hM⟩ : X) ∈ I := by
  have hr' : r ∈ Ideal.span ((Subalgebra.inclusion (le_localization X x)).toRingHom '' (I : Set X)) := hr
  clear hr
  have h1 : (r : K) ∈ Submodule.span (adjoinInverse X x) (Subtype.val '' (I : Set X)) := by
    induction hr' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, hi, rfl⟩ := hw
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      have h2 := Submodule.smul_mem _ c ha
      rw [Subalgebra.smul_def, smul_eq_mul] at h2
      rw [smul_eq_mul, Subalgebra.coe_mul]
      exact h2
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_span X hx hxu _ h1
  have key : ∀ w ∈ Submodule.span X (Subtype.val '' (I : Set X)), w ∈ X := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, _, rfl⟩ := hw
      exact i.2
    | zero => exact X.zero_mem
    | add a b _ _ ha hb => exact X.add_mem ha hb
    | smul c a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact X.mul_mem c.2 ha
  have h3 := (mem_span_image_val_iff' X (I : Set X) (key _ hM)).mp hM
  rw [Ideal.span_eq] at h3
  exact ⟨M, key _ hM, h3⟩

theorem boundedSet_localizes_on_generatorChart_of_attainment {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] (hft : Algebra.FiniteType k A) {Q : BigradedData A K} {q m : ℕ}
    [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m} {T6 : S.TubeCover} {hρ : IsRepresentation S.ρ}
    {F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)} {ι Λ : Type} [Fintype ι] [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField}
    {ci cj : Λ → ι} {hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} {J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ}
    (hP : JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d) (Xg : Subalgebra A K) (hcl : ∀ z : K, IsIntegral Xg z → z ∈ Xg)
    (hfg : Xg.FG) {s₀ : A} (hs₀ : s₀ ∈ Q.baseIdeal ^ (k₀ * d)) (hs₀n : s₀ ∈ nonZeroDivisors A) {t₀ : K} (ht₀ : t₀ ∈ Xg)
    (ht₀s : (⟨t₀, ht₀⟩ : Xg) ∈ Ideal.span {z : Xg | ∃ b ∈ Q.baseIdeal, (z : K) = algebraMap A K b})
    (hAtt : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ)
      (P₀ : Xg →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
      ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
        ∃ h : Xg, (h : K) ∈ valuationBoundedSet S Ach J d Xg ∧
          setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ hahnNorm (P₀ h))
    (hLift : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : Xg →+* HahnRing κ,
      (∀ a : k, η ⟨algebraMap A K (algebraMap k A a), Subalgebra.algebraMap_mem _ _⟩ = algebraMap k (HahnRing κ) a) →
      η ⟨algebraMap A K s₀, Subalgebra.algebraMap_mem _ _⟩ ≠ 0 → hahnNorm (η ⟨t₀, ht₀⟩) < 1 →
      ∃ P : Q.FibrePoint (HahnRing κ), S.IsGoodPoint P (η ⟨t₀, ht₀⟩) ∧ PointLiesOver P η)
    {x : K} (hx : x ∈ Xg) (hxK : x ∈ nonZeroDivisors K) :
    valuationBoundedSet S Ach J d (adjoinInverse Xg x) = (Submodule.span (adjoinInverse Xg x) (valuationBoundedSet S Ach J d Xg) : Set K) := by
  classical
  have hle : Xg ≤ adjoinInverse Xg x := le_localization Xg x
  have hxu : IsUnit x := ValuativeIdealOverlaps.isUnit_of_mem_nonZeroDivisors (A := A) hxK
  apply Set.Subset.antisymm
  swap
  · exact bsl_span_subset S Ach J d hle
  intro f hf
  obtain ⟨hfR, hfB⟩ := hf
  let ι₀ : Xg →+* adjoinInverse Xg x := (Subalgebra.inclusion hle).toRingHom
  letI : Algebra k (adjoinInverse Xg x) := ((algebraMap A (adjoinInverse Xg x)).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A (adjoinInverse Xg x) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hRfg : (adjoinInverse Xg x).FG := by
    show (Algebra.adjoin A ((Xg : Set K) ∪ {Ring.inverse x})).FG
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hfg.sup ⟨{Ring.inverse x}, by rw [Finset.coe_singleton]⟩
  haveI : Algebra.FiniteType A (adjoinInverse Xg x) := (Subalgebra.fg_iff_finiteType _).mp hRfg
  haveI hFT : Algebra.FiniteType k (adjoinInverse Xg x) := Algebra.FiniteType.trans hft inferInstance
  haveI : IsNoetherianRing (adjoinInverse Xg x) := Algebra.FiniteType.isNoetherianRing k _
  have hIC : IsIntegrallyClosed (adjoinInverse Xg x) :=
    isIntegrallyClosed_of_closed (localization_integrallyClosed hcl hx hxu)
  have hsK : IsUnit (algebraMap A K s₀) := isUnit_algebraMap_of_nonZeroDivisor hs₀n
  have hT : algebraMap A (adjoinInverse Xg x) s₀ ∈ nonZeroDivisors (adjoinInverse Xg x) := by
    have hR : ∀ z : adjoinInverse Xg x, z * algebraMap A (adjoinInverse Xg x) s₀ = 0 → z = 0 := by
      intro z hz
      apply Subtype.ext
      have h1 : (z : K) * algebraMap A K s₀ = 0 := congrArg Subtype.val hz
      rw [hsK.mul_left_eq_zero] at h1
      exact h1
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun z hz => hR z (by rw [mul_comm]; exact hz), hR⟩
  have hTB' : algebraMap A (adjoinInverse Xg x) s₀ ∈ boundedValuationIdeal S Ach J d (adjoinInverse Xg x) :=
    algebraMap_mem_valuativeIdeal_of_mem_pow hP _ hs₀
  have hTbb : algebraMap A (adjoinInverse Xg x) s₀ ∈ (boundedValuationIdeal S Ach J d Xg).map ι₀ :=
    Ideal.mem_map_of_mem ι₀ (algebraMap_mem_valuativeIdeal_of_mem_pow hP Xg hs₀)

  have hkey : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (φ : adjoinInverse Xg x →ₐ[k] HahnRing κ), φ (algebraMap A (adjoinInverse Xg x) s₀) ≠ 0 →
      ∀ a ∈ boundedValuationIdeal S Ach J d (adjoinInverse Xg x),
        ∃ w ∈ (boundedValuationIdeal S Ach J d Xg).map ι₀, hahnNorm (φ a) ≤ hahnNorm (φ w) := by
    intro κ _ _ hκ φ hφ0 a ha
    let η : Xg →+* HahnRing κ := (φ : adjoinInverse Xg x →+* HahnRing κ).comp ι₀
    by_cases ht : hahnNorm (η ⟨t₀, ht₀⟩) < 1
    · have hcompat : ∀ c : k, η ⟨algebraMap A K (algebraMap k A c), Subalgebra.algebraMap_mem _ _⟩ =
          algebraMap k (HahnRing κ) c := fun c => φ.commutes c
      obtain ⟨P, hgood, hover⟩ := hLift κ hκ η hcompat hφ0 ht
      obtain ⟨i₀, y', hy', h, hhV, hhle⟩ := hAtt κ hκ P _ η hgood hover
      have hxR : IsUnit (⟨x, hle hx⟩ : adjoinInverse Xg x) := by
        exact ⟨⟨⟨x, hle hx⟩, ⟨Ring.inverse x, inverse_mem_localization Xg x⟩,
          Subtype.ext (Ring.mul_inverse_cancel x hxu), Subtype.ext (Ring.inverse_mul_cancel x hxu)⟩, rfl⟩
      have hPx : IsUnit (η ⟨x, hx⟩) := hxR.map (φ : adjoinInverse Xg x →+* HahnRing κ)
      obtain ⟨P₁, hP₁, hover₁⟩ := exists_point_extension_to_localization P η hover hx hxu hPx
      have hP₁φ : P₁ = (φ : adjoinInverse Xg x →+* HahnRing κ) := by
        letI : Algebra Xg (adjoinInverse Xg x) := (Subalgebra.inclusion (le_localization Xg x)).toRingHom.toAlgebra
        haveI := localization_isLocalization hx hxu
        exact IsLocalization.ringHom_ext (Submonoid.powers (⟨x, hx⟩ : Xg)) (RingHom.ext fun z => hP₁ z)
      rw [hP₁φ] at hover₁
      have hbound := (mem_boundedValuationIdeal.mp ha) κ hκ P _ (φ : adjoinInverse Xg x →+* HahnRing κ) hgood hover₁ i₀ y' hy'
      obtain ⟨hh1, hh2⟩ := hhV
      exact ⟨ι₀ h, Ideal.mem_map_of_mem ι₀ hh2, hbound.trans hhle⟩
    · push Not at ht
      have hgen : ∃ z ∈ {z : Xg | ∃ b ∈ Q.baseIdeal, (z : K) = algebraMap A K b}, 1 ≤ hahnNorm (η z) := by
        by_contra hcon
        push Not at hcon
        have hall : ∀ w ∈ Ideal.span {z : Xg | ∃ b ∈ Q.baseIdeal, (z : K) = algebraMap A K b}, hahnNorm (η w) < 1 := by
          intro w hw
          induction hw using Submodule.span_induction with
          | mem w hw => exact hcon w hw
          | zero => rw [map_zero, hahnNorm_zero]; exact one_pos
          | add a b _ _ ha hb => rw [map_add]; exact (hahnNorm_add_le_max _ _).trans_lt (max_lt ha hb)
          | smul c a _ ha =>
            rw [smul_eq_mul, map_mul, hahnNorm_mul]
            exact (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)).trans_lt ha
        exact absurd (hall _ ht₀s) (not_lt.mpr ht)
      obtain ⟨z, ⟨b, hb, hzb⟩, hz1⟩ := hgen
      have hz1' : hahnNorm (η z) = 1 := le_antisymm (hahnNorm_le_one _) hz1
      have hw0 := algebraMap_mem_valuativeIdeal_of_mem_pow hP Xg (Ideal.pow_mem_pow hb (k₀ * d))
      refine ⟨ι₀ ⟨_, Xg.algebraMap_mem (b ^ (k₀ * d))⟩, Ideal.mem_map_of_mem ι₀ hw0, ?_⟩
      have heq : (⟨algebraMap A K (b ^ (k₀ * d)), Xg.algebraMap_mem _⟩ : Xg) = z ^ (k₀ * d) := by
        apply Subtype.ext
        show algebraMap A K (b ^ (k₀ * d)) = ((z ^ (k₀ * d) : Xg) : K)
        rw [map_pow, SubmonoidClass.coe_pow, hzb]
      have h2 : hahnNorm (φ (ι₀ ⟨_, Xg.algebraMap_mem (b ^ (k₀ * d))⟩)) = 1 := by
        change hahnNorm (η ⟨_, Xg.algebraMap_mem (b ^ (k₀ * d))⟩) = 1
        rw [heq, map_pow, norm_pow_eq, hz1', one_pow]
      rw [h2]
      exact hahnNorm_le_one _

  have hnorm : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (y : HahnArc k κ (adjoinInverse Xg x) (algebraMap A (adjoinInverse Xg x) s₀)),
        supNorm y (boundedValuationIdeal S Ach J d (adjoinInverse Xg x) : Set (adjoinInverse Xg x)) ≤
          supNorm y ((boundedValuationIdeal S Ach J d Xg).map ι₀ : Set (adjoinInverse Xg x)) := by
    intro κ _ _ hκ y
    obtain ⟨φ, hφ0, _⟩ := y
    unfold supNorm
    have hbdd : BddAbove ((fun a => hahnNorm (φ a)) '' ((boundedValuationIdeal S Ach J d Xg).map ι₀ : Set (adjoinInverse Xg x))) :=
      ⟨1, by rintro _ ⟨a, _, rfl⟩; exact hahnNorm_le_one _⟩
    refine csSup_le ⟨hahnNorm (φ 0), 0, (boundedValuationIdeal S Ach J d (adjoinInverse Xg x)).zero_mem, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw, hle'⟩ := hkey κ hκ φ hφ0 a ha
    exact le_csSup_of_le hbdd ⟨w, hw, rfl⟩ hle'
  have hVC := valuative_criterion_integralClosure.{u}
  unfold ValuativeCriterionIntegralClosure at hVC
  have hsub := (hVC k (adjoinInverse Xg x) (algebraMap A (adjoinInverse Xg x) s₀)
    (boundedValuationIdeal S Ach J d (adjoinInverse Xg x)) ((boundedValuationIdeal S Ach J d Xg).map ι₀)
    inferInstance hIC hFT hT ⟨1, by rw [pow_one]; exact hTB'⟩ ⟨1, by rw [pow_one]; exact hTbb⟩).mp hnorm
  have hfic := hsub hfB
  unfold integralClosureOfIdeal at hfic
  obtain ⟨n, c, hn, hc, heq⟩ := hfic

  have hden : ∀ i, ∃ M : ℕ, ∃ hM : x ^ M * ((c i : adjoinInverse Xg x) : K) ∈ Xg,
      (⟨_, hM⟩ : Xg) ∈ boundedValuationIdeal S Ach J d Xg ^ i := by
    intro i
    have hci : c i ∈ (boundedValuationIdeal S Ach J d Xg ^ i).map ι₀ := by
      rw [Ideal.map_pow]; exact hc i
    exact bsl_clear_denominators hx hxu _ hci
  choose M hM hMB using hden
  obtain ⟨N0, hN0⟩ := exists_pow_mul_mem_of_mem_localization hx hxu hfR
  set N := max N0 ((Finset.range (n + 1)).sup M) with hN
  have hNi : ∀ i, 1 ≤ i → i ≤ n → M i ≤ N * i := by
    intro i h1 h2
    have h3 : M i ≤ (Finset.range (n + 1)).sup M := Finset.le_sup (Finset.mem_range.mpr (by omega))
    calc M i ≤ N := h3.trans (le_max_right _ _)
      _ ≤ N * i := Nat.le_mul_of_pos_right N h1
  have hgX : x ^ N * f ∈ Xg := by
    have h4 : x ^ N * f = x ^ (N - N0) * (x ^ N0 * f) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
    rw [h4]
    exact Xg.mul_mem (Xg.pow_mem hx _) hN0
  let c' : ℕ → Xg := fun i => ⟨x ^ (N * i - M i), Xg.pow_mem hx _⟩ * ⟨_, hM i⟩
  have hc' : ∀ i, c' i ∈ boundedValuationIdeal S Ach J d Xg ^ i := fun i => Ideal.mul_mem_left _ _ (hMB i)
  have hfK : f ^ n + ∑ j ∈ Finset.range n, ((c (n - j) : adjoinInverse Xg x) : K) * f ^ j = 0 := by
    have h5 := congrArg (fun w : adjoinInverse Xg x => (w : K)) heq
    simpa using h5
  have hterm : ∀ j ∈ Finset.range n, ((c' (n - j) : Xg) : K) * (x ^ N * f) ^ j =
      x ^ (N * n) * (((c (n - j) : adjoinInverse Xg x) : K) * f ^ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hMi := hNi (n - j) (by omega) (by omega)
    show x ^ (N * (n - j) - M (n - j)) * (x ^ M (n - j) * ((c (n - j) : adjoinInverse Xg x) : K)) * (x ^ N * f) ^ j = _
    calc x ^ (N * (n - j) - M (n - j)) * (x ^ M (n - j) * ((c (n - j) : adjoinInverse Xg x) : K)) * (x ^ N * f) ^ j
        = x ^ (N * (n - j) - M (n - j) + M (n - j)) * x ^ (N * j) * (((c (n - j) : adjoinInverse Xg x) : K) * f ^ j) := by
          rw [pow_add, mul_pow, ← pow_mul]; ring
      _ = x ^ (N * n) * (((c (n - j) : adjoinInverse Xg x) : K) * f ^ j) := by
          rw [Nat.sub_add_cancel hMi, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj.le]
  have hg : (⟨_, hgX⟩ : Xg) ∈ integralClosureOfIdeal (boundedValuationIdeal S Ach J d Xg) := by
    refine ⟨n, c', hn, hc', ?_⟩
    apply Subtype.ext
    have h6 : (x ^ N * f) ^ n + ∑ j ∈ Finset.range n, ((c' (n - j) : Xg) : K) * (x ^ N * f) ^ j = 0 := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, ← pow_mul, ← mul_add, hfK, mul_zero]
    simpa using h6
  rw [integralClosure_valuativeIdeal_eq S Ach J d Xg] at hg
  have hgV : x ^ N * f ∈ valuationBoundedSet S Ach J d Xg := ⟨hgX, hg⟩
  have hinv : Ring.inverse x ^ N ∈ adjoinInverse Xg x :=
    (adjoinInverse Xg x).pow_mem (inverse_mem_localization Xg x) N
  have hf_eq : f = (⟨Ring.inverse x ^ N, hinv⟩ : adjoinInverse Xg x) • (x ^ N * f) := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    show f = Ring.inverse x ^ N * (x ^ N * f)
    rw [← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel x hxu, one_pow, one_mul]
  rw [hf_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hgV)

end Desingularization.FunctorialResolution.BlowupChartFiniteness
