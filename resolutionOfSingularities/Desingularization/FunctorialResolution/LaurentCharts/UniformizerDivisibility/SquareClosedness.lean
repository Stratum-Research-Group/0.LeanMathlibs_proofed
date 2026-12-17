import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.RootChain
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.RegularQuotient
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.RadicalCuts
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.SquareRootClosedness
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.SquareClosedness
universe u

section

open AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

section

private theorem dvd_of_sq_dvd_sq_mul_prod {L : Type u} [CommRing L] [IsDomain L] [IsIntegrallyClosed L] {ι : Type} [DecidableEq ι]
    (f : ι → L) (E : Finset ι) : (∀ D ∈ E, f D ≠ 0) → (∀ D ∈ E, ¬ IsUnit (f D) → (Ideal.span {f D}).IsPrime) →
    (∀ D ∈ E, ∀ D' ∈ E, D ≠ D' → ¬ IsUnit (f D) → f D' ∉ Ideal.span {f D}) →
    ∀ p q : L, q ≠ 0 → q ^ 2 ∣ p ^ 2 * ∏ D ∈ E, f D → q ∣ p := by
  induction E using Finset.induction_on with
  | empty =>
    intro _ _ _ p q _ h
    rw [Finset.prod_empty, mul_one] at h
    exact (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).mp h
  | insert D E hD ih =>
    intro hne hpr hdist p q hq h
    rw [Finset.prod_insert hD] at h
    have hne' : ∀ D ∈ E, f D ≠ 0 := fun D' h' => hne D' (Finset.mem_insert_of_mem h')
    have hpr' : ∀ D ∈ E, ¬ IsUnit (f D) → (Ideal.span {f D}).IsPrime :=
      fun D' h' => hpr D' (Finset.mem_insert_of_mem h')
    have hdist' : ∀ D₁ ∈ E, ∀ D₂ ∈ E, D₁ ≠ D₂ → ¬ IsUnit (f D₁) → f D₂ ∉ Ideal.span {f D₁} :=
      fun D₁ h₁ D₂ h₂ => hdist D₁ (Finset.mem_insert_of_mem h₁) D₂ (Finset.mem_insert_of_mem h₂)
    by_cases hu : IsUnit (f D)
    · apply ih hne' hpr' hdist' p q hq
      obtain ⟨v, hv⟩ := hu
      have e : p ^ 2 * ∏ D ∈ E, f D = p ^ 2 * (f D * ∏ D ∈ E, f D) * ↑v⁻¹ := by
        rw [← hv]
        calc p ^ 2 * ∏ D ∈ E, f D = p ^ 2 * (∏ D ∈ E, f D) * (↑v * ↑v⁻¹) := by rw [Units.mul_inv, mul_one]
          _ = _ := by ring
      rw [e]
      exact Dvd.dvd.mul_right h _
    · have h1 : q ^ 2 ∣ (p * f D) ^ 2 * ∏ D ∈ E, f D := by
        have e : (p * f D) ^ 2 * ∏ D ∈ E, f D = f D * (p ^ 2 * (f D * ∏ D ∈ E, f D)) := by ring
        rw [e]
        exact Dvd.dvd.mul_left h _
      obtain ⟨w, hw⟩ := ih hne' hpr' hdist' (p * f D) q hq h1
      obtain ⟨c, hc⟩ := h
      have hw2 : w ^ 2 * ∏ D ∈ E, f D = f D * c := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hq)
        calc q ^ 2 * (w ^ 2 * ∏ D ∈ E, f D) = (q * w) ^ 2 * ∏ D ∈ E, f D := by ring
          _ = (p * f D) ^ 2 * ∏ D ∈ E, f D := by rw [hw]
          _ = f D * (p ^ 2 * (f D * ∏ D ∈ E, f D)) := by ring
          _ = f D * (q ^ 2 * c) := by rw [hc]
          _ = q ^ 2 * (f D * c) := by ring
      have hP := hpr D (Finset.mem_insert_self D E) hu
      have hmem : w ^ 2 * ∏ D ∈ E, f D ∈ Ideal.span {f D} := by
        rw [hw2]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      have hwmem : w ∈ Ideal.span {f D} := by
        rcases hP.mem_or_mem hmem with h2 | h2
        · exact hP.mem_of_pow_mem 2 h2
        · exfalso
          obtain ⟨D', hD', hD'm⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).mp h2
          exact hdist D (Finset.mem_insert_self D E) D' (Finset.mem_insert_of_mem hD')
            (fun e => hD (e ▸ hD')) hu hD'm
      obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton.mp hwmem
      refine ⟨w', ?_⟩
      apply mul_right_cancel₀ (hne D (Finset.mem_insert_self D E))
      rw [hw, hw']; ring

private theorem regular_parameter_not_mem_span_others {L : Type u} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] {m : ℕ} (z : Fin m → L)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal L) (hd : ringKrullDim L = m) (j : Fin m)
    (hj : z j ∈ Ideal.span (z '' {x | x ≠ j})) : False := by
  have hsp : Ideal.span (z '' {x | x ≠ j}) = IsLocalRing.maximalIdeal L := by
    rw [← hz]
    apply le_antisymm
    · exact Ideal.span_mono (Set.image_subset_range _ _)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i = j
      · subst h; exact hj
      · exact Ideal.subset_span ⟨i, h, rfl⟩
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal L
  rw [hd, ← hsp] at h1
  have h2 : (Ideal.span (z '' {x | x ≠ j})).spanFinrank ≤ (z '' {x | x ≠ j}).ncard :=
    Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
  have hset : ({x | x ≠ j} : Set (Fin m)) = ↑(Finset.univ.erase j) := by ext x; simp
  have h3 : (z '' {x | x ≠ j}).ncard ≤ m - 1 := by
    calc (z '' {x | x ≠ j}).ncard ≤ ({x | x ≠ j} : Set (Fin m)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = m - 1 := by
        rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
  have h4 : m ≤ (Ideal.span (z '' {x | x ≠ j})).spanFinrank := by exact_mod_cast h1
  have := j.2
  omega

private theorem not_mem_span_singleton_of_regular_parameters {L : Type u} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] {m : ℕ} (z : Fin m → L)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal L) (hd : ringKrullDim L = m) {i j : Fin m} (hij : i ≠ j) :
    z j ∉ Ideal.span {z i} := fun h =>
  regular_parameter_not_mem_span_others z hz hd j (Ideal.span_mono (Set.singleton_subset_iff.mpr
    (Set.mem_image_of_mem z (show i ∈ {x | x ≠ j} from hij))) h)

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

private theorem exists_mul_eq_mul_of_sq_mul_prod {O : Subalgebra k K} (l : Fin r → O) (hl0 : ∀ D, l D ≠ 0)
    (P : Ideal O) [P.IsPrime] (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (hrsp : ∃ (m : ℕ) (z : Fin m → Localization.AtPrime P),
        Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
        ringKrullDim (Localization.AtPrime P) = m ∧
        ∃ σ : {D : Fin r // ¬ IsUnit (algebraMap O (Localization.AtPrime P) (l D))} → Fin m,
          Function.Injective σ ∧ ∀ D, algebraMap O (Localization.AtPrime P) (l D.1) = z (σ D))
    (E : Finset (Fin r)) {p q c o : O} (hq : q ≠ 0) (hc : c ∉ P)
    (he : o * q ^ 2 = c * (p ^ 2 * ∏ D ∈ E, l D)) :
    ∃ s : O, s ∉ P ∧ ∃ w : O, p * s = q * w := by
  classical
  obtain ⟨m, z, hz, hd, σ, hσ, hσz⟩ := hrsp
  have : IsDomain (Localization.AtPrime P) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isDomain_of_isRegularLocalRing m _ hd
  have : IsIntegrallyClosed (Localization.AtPrime P) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hinj : Function.Injective (algebraMap O (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P) (Ideal.primeCompl_le_nonZeroDivisors P)
  have hne : ∀ D ∈ E, algebraMap O (Localization.AtPrime P) (l D) ≠ 0 := fun D _ h =>
    hl0 D (hinj (h.trans (map_zero _).symm))
  have hpr : ∀ D ∈ E, ¬ IsUnit (algebraMap O (Localization.AtPrime P) (l D)) →
      (Ideal.span {algebraMap O (Localization.AtPrime P) (l D)}).IsPrime := fun D _ hu => by
    rw [hσz ⟨D, hu⟩]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.span_parameter_isPrime z hz hd _
  have hdist : ∀ D ∈ E, ∀ D' ∈ E, D ≠ D' → ¬ IsUnit (algebraMap O (Localization.AtPrime P) (l D)) →
      algebraMap O (Localization.AtPrime P) (l D') ∉ Ideal.span {algebraMap O (Localization.AtPrime P) (l D)} := by
    intro D _ D' _ hDD' hu hmem
    by_cases hu' : IsUnit (algebraMap O (Localization.AtPrime P) (l D'))
    · exact hu (Ideal.span_singleton_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ hmem hu'))
    · rw [hσz ⟨D, hu⟩, hσz ⟨D', hu'⟩] at hmem
      exact not_mem_span_singleton_of_regular_parameters z hz hd (fun e => hDD' (congrArg Subtype.val (hσ e))) hmem
  have hcu : IsUnit (algebraMap O (Localization.AtPrime P) c) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P c).mpr hc
  have hq' : algebraMap O (Localization.AtPrime P) q ≠ 0 := fun h => hq (hinj (h.trans (map_zero _).symm))
  have hdvd : algebraMap O (Localization.AtPrime P) q ^ 2 ∣
      algebraMap O (Localization.AtPrime P) p ^ 2 * ∏ D ∈ E, algebraMap O (Localization.AtPrime P) (l D) := by
    obtain ⟨v, hv⟩ := hcu
    refine ⟨↑v⁻¹ * algebraMap O (Localization.AtPrime P) o, ?_⟩
    have e := congrArg (algebraMap O (Localization.AtPrime P)) he
    simp only [map_mul, map_pow, map_prod] at e
    rw [← hv] at e
    calc algebraMap O (Localization.AtPrime P) p ^ 2 * ∏ D ∈ E, algebraMap O (Localization.AtPrime P) (l D)
        = ↑v⁻¹ * (↑v * (algebraMap O (Localization.AtPrime P) p ^ 2 *
            ∏ D ∈ E, algebraMap O (Localization.AtPrime P) (l D))) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑v⁻¹ * (algebraMap O (Localization.AtPrime P) o * algebraMap O (Localization.AtPrime P) q ^ 2) := by
          rw [e]
      _ = _ := by ring
  obtain ⟨w, hw⟩ := dvd_of_sq_dvd_sq_mul_prod (fun D => algebraMap O (Localization.AtPrime P) (l D)) E hne hpr hdist _ _ hq' hdvd
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl w
  refine ⟨s, s.2, a, hinj ?_⟩
  have h1 := IsLocalization.mk'_spec (Localization.AtPrime P) a s
  rw [map_mul, map_mul, hw, ← hs, mul_assoc, h1]

private theorem exists_mul_mem_of_sq_mul_prod_mem {O : Subalgebra k K} (hFr : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O) {l : Fin r → K} (hlO : ∀ D, l D ∈ O)
    (hl0 : ∀ D, l D ≠ 0) (P : Ideal O) [P.IsPrime] (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (hrsp : ∃ (m : ℕ) (z : Fin m → Localization.AtPrime P),
        Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
        ringKrullDim (Localization.AtPrime P) = m ∧
        ∃ σ : {D : Fin r // ¬ IsUnit (algebraMap O (Localization.AtPrime P) ⟨l D, hlO D⟩)} → Fin m,
          Function.Injective σ ∧ ∀ D, algebraMap O (Localization.AtPrime P) ⟨l D.1, hlO D.1⟩ = z (σ D))
    (E : Finset (Fin r)) {b c0 : K} (hc0 : c0 ∈ O) (hc0P : (⟨c0, hc0⟩ : O) ∉ P) (M : ℕ)
    (hx : b ^ 2 * (∏ D ∈ E, l D) * c0 ^ M ∈ O) :
    ∃ s : O, s ∉ P ∧ (s : K) * b ∈ O := by
  obtain ⟨p, hp, q, hq, hq0, hbq⟩ := hFr b
  have he : (⟨_, hx⟩ : O) * ⟨q, hq⟩ ^ 2 =
      ⟨c0, hc0⟩ ^ M * (⟨p, hp⟩ ^ 2 * ∏ D ∈ E, (fun D => (⟨l D, hlO D⟩ : O)) D) := by
    apply Subtype.ext
    push_cast
    rw [← hbq]; ring
  have hq' : (⟨q, hq⟩ : O) ≠ 0 := fun h => hq0 (congrArg Subtype.val h)
  have hcP : (⟨c0, hc0⟩ : O) ^ M ∉ P := fun h => hc0P (‹P.IsPrime›.mem_of_pow_mem M h)
  obtain ⟨s, hs, w, hw⟩ := exists_mul_eq_mul_of_sq_mul_prod (fun D => (⟨l D, hlO D⟩ : O))
    (fun D h => hl0 D (congrArg Subtype.val h)) P hreg hrsp E hq' hcP he
  refine ⟨s, hs, ?_⟩
  have hw' : p * (s : K) = q * w := congrArg Subtype.val hw
  have e : (s : K) * b = w := by
    apply mul_left_cancel₀ hq0
    calc q * ((s : K) * b) = s * (b * q) := by ring
      _ = s * p := by rw [hbq]
      _ = q * w := by rw [mul_comm]; exact hw'
  rw [e]; exact w.2

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ} {A : Type u} [CommRing A] [Algebra A K]

private theorem coeff_zero_mul_mem_span {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {O : Subalgebra k K} (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra Y)
    (hz0 : ∀ x : K, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y → x ∈ O) (Sj : Ideal A) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hy : y ∈ Submodule.span Y ((fun s => (single 0 (algebraMap A K s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (Sj : Set A))) :
    ∀ z ∈ Y, (z * y).coeff 0 ∈ Submodule.span O (algebraMap A K '' (Sj : Set A)) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    intro z hzR
    obtain ⟨s, hs, rfl⟩ := hx
    rw [coeff_mul_single_apply, zero_add, neg_zero]
    exact Submodule.smul_mem _ (⟨_, hz0 _ (hgr z hzR 0)⟩ : O) (Submodule.subset_span ⟨s, hs, rfl⟩)
  | zero => intro z _; simp
  | add x w _ _ hx hw =>
    intro z hzR
    rw [mul_add, coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hx z hzR) (hw z hzR)
  | smul c x _ hx =>
    intro z hzR
    have e : z * (c • x) = (z * (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * x := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    rw [e]
    exact hx _ (Y.mul_mem hzR c.2)

private theorem mem_prime_of_mem_span {O : Subalgebra k K} {Sj : Ideal A} (hS : ∀ a ∈ Sj, algebraMap A K a ∈ O)
    (P : Ideal O) (hP : ∀ a (ha : a ∈ Sj), (⟨_, hS a ha⟩ : O) ∈ P) {x : K}
    (hx : x ∈ Submodule.span O (algebraMap A K '' (Sj : Set A))) : ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ P := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨hS s hs, hP s hs⟩
  | zero => exact ⟨O.zero_mem, P.zero_mem⟩
  | add x w _ _ hx hw =>
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hw
    exact ⟨O.add_mem h1 h3, P.add_mem h2 h4⟩
  | smul c x _ hx =>
    obtain ⟨h1, h2⟩ := hx
    exact ⟨O.mul_mem c.2 h1, P.mul_mem_left c h2⟩

private theorem single_mul_single_mul_single_eq {τ : Fin r → K} (cπ : K) (nπ : Fin r → ℤ) :
    (single nπ cπ * single nπ cπ * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      single 0 (cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D))) := by
  rw [single_mul_single, single_mul_single]
  congr 1
  · funext D; simp; ring
  · simp only [Pi.neg_apply]; ring

private theorem mem_prime_of_uniformizer_square {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {O : Subalgebra k K} {τ : Fin r → K} {Sj : Ideal A}
    (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra Y) (hz0 : ∀ x : K, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y → x ∈ O)
    (tpow : ∀ w : Fin r → ℤ, (single (2 • w) (∏ D, τ D ^ (w D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y)
    {cπ : K} {nπ : Fin r → ℤ} (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y) (hrad : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical Y Sj cπ nπ)
    (hS : ∀ a ∈ Sj, algebraMap A K a ∈ O) (P : Ideal O) [P.IsPrime]
    (hP : ∀ a (ha : a ∈ Sj), (⟨_, hS a ha⟩ : O) ∈ P) (hc : cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D)) ∈ O) :
    (⟨_, hc⟩ : O) ∈ P := by
  obtain ⟨N, hN⟩ := hrad.2
  have hzR : (single nπ cπ ^ N * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D)) ^ N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y :=
    Y.mul_mem (Y.pow_mem hπ N) (Y.pow_mem (tpow (-nπ)) N)
  have hc' := coeff_zero_mul_mem_span hgr hz0 Sj hN _ hzR
  have e : (single nπ cπ ^ N * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D)) ^ N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single nπ cπ ^ N =
      single 0 ((cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D))) ^ N) := by
    calc (single nπ cπ ^ N * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D)) ^ N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single nπ cπ ^ N
        = (single nπ cπ * single nπ cπ * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N := by ring
      _ = _ := by rw [single_mul_single_mul_single_eq, single_pow, smul_zero]
  rw [e, coeff_single, Finsupp.single_eq_same] at hc'
  obtain ⟨h1, h2⟩ := mem_prime_of_mem_span hS P hP hc'
  have h3 : (⟨_, hc⟩ : O) ^ N ∈ P := by
    convert h2 using 1
  exact ‹P.IsPrime›.mem_of_pow_mem N h3

private theorem exists_pow_mul_mem_of_mem_localization {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {O : Subalgebra k K} {τ : Fin r → K}
    (hz0 : ∀ x : K, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y → x ∈ O)
    (tpow : ∀ w : Fin r → ℤ, (single (2 • w) (∏ D, τ D ^ (w D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y)
    {cπ : K} {nπ : Fin r → ℤ} (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y)
    {x : K} (hx : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted Y cπ nπ) :
    ∃ M : ℕ, x * (cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D))) ^ M ∈ O := by
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_pow_mul_mem_of_mem_awayFromMonomial hc hπ _ hx
  refine ⟨M, hz0 _ ?_⟩
  have e : (single nπ cπ ^ M * single 0 x *
      (single nπ cπ * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D))) ^ M : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      single 0 (x * (cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D))) ^ M) := by
    calc (single nπ cπ ^ M * single 0 x * (single nπ cπ * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D))) ^ M : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
        = single 0 x * (single nπ cπ * single nπ cπ * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D))) ^ M := by ring
      _ = _ := by rw [single_mul_single_mul_single_eq, single_pow, smul_zero, single_mul_single, zero_add]
  rw [← e]
  exact Y.mul_mem hM (Y.pow_mem (Y.mul_mem hπ (tpow _)) M)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.squareClosedOff_of_regularOffCenter {O : Subalgebra k K} {l : Fin r → K} (hl : ∀ D, l D ≠ 0) (hFr : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O)
    {Sj : Ideal A} (hGO : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter O l Sj) {cπ : K} {nπ : Fin r → ℤ} (hc : cπ ≠ 0)
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (hrad : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Sj cπ nπ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsSquareRootClosedAwayFromMonomial O l cπ nπ := by
  obtain ⟨hIC, hS, hlO, hloc⟩ := hGO
  have hspec := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_properties k K r O l hl hlO
  have hICin : IsIntegrallyClosedIn O K :=
    isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, hIC x hx⟩, rfl⟩⟩
  have hz0 : ∀ x : K, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ↔ x ∈ O := hspec.2.2 hICin
  have hτ' : ∀ D ∈ (Finset.univ : Finset (Fin r)),
      (single (2 • Pi.single D (1 : ℤ)) ((fun D => (l D)⁻¹) D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
      (single (-(2 • Pi.single D (1 : ℤ))) ((fun D => (l D)⁻¹) D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := fun D _ =>
    ⟨(hspec.2.1 D).2.1, by simp only [inv_inv]; exact (hspec.2.1 D).2.2⟩
  have tpow : ∀ w : Fin r → ℤ, (single (2 • w) (∏ D, (fun D => (l D)⁻¹) D ^ (w D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
    fun w => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_prod_weightTwo_mem hτ' w (fun D hD => absurd (Finset.mem_univ D) hD)
  have hc0O : cπ ^ 2 * ∏ D : Fin r, (fun D => (l D)⁻¹) D ^ (-(nπ D)) ∈ O := by
    apply (hz0 _).mp
    rw [← single_mul_single_mul_single_eq]
    exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).mul_mem ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).mul_mem hπ hπ) (tpow _)
  intro b E hx
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_of_mem_localization (fun x h => (hz0 x).mp h) tpow hc hπ hx
  let I : Ideal O :=
    { carrier := {a | (a : K) * b ∈ O}
      add_mem' := fun {a a'} ha ha' => by
        simp only [Set.mem_setOf_eq, Subalgebra.coe_add, add_mul] at ha ha' ⊢
        exact O.add_mem ha ha'
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at ha ⊢
        exact O.mul_mem c.2 ha }
  have hrad' : (⟨_, hc0O⟩ : O) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hIJ, hJ⟩
    by_contra hcJ
    have hex : ∃ a, ∃ ha : a ∈ Sj, (⟨_, hS a ha⟩ : O) ∉ J := by
      by_contra hall
      push_neg at hall
      exact hcJ (mem_prime_of_uniformizer_square hspec.1 (fun x h => (hz0 x).mp h) tpow hπ hrad hS J hall hc0O)
    have hl2 := hloc J hex
    obtain ⟨s, hs, hsb⟩ := exists_mul_mem_of_sq_mul_prod_mem hFr hlO hl J hl2.1 hl2.2 E hc0O hcJ M hM
    exact hs (hIJ hsb)
  obtain ⟨n, hn⟩ := hrad'
  have hn' : (cπ ^ 2 * ∏ D : Fin r, (fun D => (l D)⁻¹) D ^ (-(nπ D))) ^ n * b ∈ O := hn
  apply _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.mem_awayFromMonomial_of_pow_mul_mem hc (2 * n)
  have hprod : (∏ D : Fin r, (fun D => (l D)⁻¹) D ^ (-(nπ D))) * ∏ D : Fin r, (fun D => (l D)⁻¹) D ^ (nπ D) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun D _ => ?_
    rw [← zpow_add₀ (inv_ne_zero (hl D)), neg_add_cancel, zpow_zero]
  have e : (single nπ cπ ^ (2 * n) * single 0 b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      single 0 ((cπ ^ 2 * ∏ D : Fin r, (fun D => (l D)⁻¹) D ^ (-(nπ D))) ^ n * b) *
        single (2 • nπ) (∏ D, (fun D => (l D)⁻¹) D ^ (nπ D)) ^ n := by
    rw [pow_mul, single_pow, single_pow, single_pow, single_mul_single, single_mul_single]
    rw [add_zero, zero_add]
    congr 1
    calc (cπ ^ 2) ^ n * b = (cπ ^ 2) ^ n * b * ((∏ D : Fin r, (fun D => (l D)⁻¹) D ^ (-(nπ D))) *
          ∏ D : Fin r, (fun D => (l D)⁻¹) D ^ (nπ D)) ^ n := by rw [hprod, one_pow, mul_one]
      _ = _ := by ring
  rw [e]
  exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).mul_mem ((hz0 _).mpr hn') ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).pow_mem (tpow nπ) n)

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.SquareClosedness
