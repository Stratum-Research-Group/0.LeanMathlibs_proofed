import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.DegreeZeroLocalization
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.HomogeneousCentreIdeals
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.HomogeneousSubidealPrime
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.HomogeneousIdeals
universe u

section

open AddMonoidAlgebra

section

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ} {A : Type u} [CommRing A] [Algebra A K]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Sj : Ideal A) : Ideal R :=
  Ideal.span {x : R | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (algebraMap A K a)}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.inclusion_mem_extendedIdeal {R L : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRL : R ≤ L) (Sj : Ideal A) {z : R} (hz : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal R Sj) :
    Subalgebra.inclusion hRL z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal L Sj := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    exact Ideal.subset_span ⟨a, ha, hxa⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.single_zero_mul_single_zero_inv {c : K} (hc : c ≠ 0) : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 c⁻¹ = 1 := by
  rw [single_mul_single, add_zero, mul_inv_cancel₀ hc]; rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.exists_pow_mul_mem_extendedIdeal {R L : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (Sj : Ideal A) (hAR : ∀ a : A, single 0 (algebraMap A K a) ∈ R)
    {c : K} (hc : c ≠ 0) (hcR : single 0 c ∈ R)
    (hrep : ∀ y ∈ L, ∃ x ∈ R, ∃ N : ℕ, y = x * single 0 c⁻¹ ^ N) {z : L} (hz : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal L Sj) :
    ∃ M : ℕ, ∃ z' : R, z' ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal R Sj ∧ (z' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 c ^ M := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    exact ⟨0, ⟨_, hAR a⟩, Ideal.subset_span ⟨a, ha, rfl⟩, by rw [pow_zero, mul_one, hxa]⟩
  | zero => exact ⟨0, 0, Ideal.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Mx, x', hx', ex⟩ := hx
    obtain ⟨My, y', hy', ey⟩ := hy
    refine ⟨Mx + My, x' * ⟨_, R.pow_mem hcR My⟩ + y' * ⟨_, R.pow_mem hcR Mx⟩,
      Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx') (Ideal.mul_mem_right _ _ hy'), ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, ex, ey, pow_add]
    ring
  | smul l x _ hx =>
    obtain ⟨Mx, x', hx', ex⟩ := hx
    obtain ⟨l0, hl0, N, hl⟩ := hrep l l.2
    refine ⟨Mx + N, ⟨l0, hl0⟩ * x', Ideal.mul_mem_left _ _ hx', ?_⟩
    have hcc : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 c⁻¹ = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.single_zero_mul_single_zero_inv hc
    have key : (single 0 c⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * single 0 c ^ N = 1 := by
      rw [← mul_pow, mul_comm, hcc, one_pow]
    have e1 : ((⟨l0, hl0⟩ * x' : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = l0 * (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := rfl
    have e2 : ((l • x : L) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (l : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := rfl
    rw [e1, e2, ex, hl, pow_add]
    linear_combination (-(l0 * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 c ^ Mx)) * key

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal_localization {R L : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (Sj : Ideal A) (hAR : ∀ a : A, single 0 (algebraMap A K a) ∈ R)
    {c : K} (hc : c ≠ 0) (hcR : single 0 c ∈ R) (hRL : R ≤ L) (hcinv : (single 0 c⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ L)
    (hrep : ∀ y ∈ L, ∃ x ∈ R, ∃ N : ℕ, y = x * single 0 c⁻¹ ^ N) {π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hπR : π ∈ R)
    (hπQ : (⟨π, hπR⟩ : R) ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal R Sj).radical)
    (hQ : ∀ t ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal R Sj).radical, ∃ ℓ ∈ L, (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = π * ℓ) :
    Ideal.span {(⟨π, hRL hπR⟩ : L)} = (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal L Sj).radical := by
  have hcc : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 c⁻¹ = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.single_zero_mul_single_zero_inv hc
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    obtain ⟨n, hn⟩ := hπQ
    refine ⟨n, ?_⟩
    have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.inclusion_mem_extendedIdeal hRL Sj hn
    rw [map_pow] at h1
    exact h1
  · intro z hz
    obtain ⟨n, hn⟩ := hz
    have hn' : z ^ (n + 1) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal L Sj := by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hn
    obtain ⟨M, z', hz'J, hz'eq⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.exists_pow_mul_mem_extendedIdeal Sj hAR hc hcR hrep hn'
    obtain ⟨x0, hx0, N0, hz0⟩ := hrep z z.2
    have hx0' : x0 = (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 c ^ N0 := by
      rw [hz0]
      have key : (single 0 c⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N0 * single 0 c ^ N0 = 1 := by
        rw [← mul_pow, mul_comm, hcc, one_pow]
      linear_combination (-x0) * key
    let X : R := ⟨x0, hx0⟩ * ⟨_, R.pow_mem hcR M⟩
    have hXc : (X : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = x0 * single 0 c ^ M := rfl
    have hXQ : X ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal R Sj).radical := by
      refine ⟨n + 1, ?_⟩
      have e : X ^ (n + 1) = z' * ⟨_, R.pow_mem hcR (N0 * (n + 1) + M * n)⟩ := by
        apply Subtype.ext
        have e1 : ((X ^ (n + 1) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x0 * single 0 c ^ M) ^ (n + 1) := by
          rw [SubmonoidClass.coe_pow, hXc]
        have e2 : ((z' * ⟨_, R.pow_mem hcR (N0 * (n + 1) + M * n)⟩ : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
            (z' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 c ^ (N0 * (n + 1) + M * n) := rfl
        rw [e1, e2, hz'eq, hx0', SubmonoidClass.coe_pow]
        ring
      rw [e]; exact Ideal.mul_mem_right _ _ hz'J
    obtain ⟨ℓ, hℓ, hXℓ⟩ := hQ X hXQ
    rw [hXc] at hXℓ
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨ℓ * single 0 c⁻¹ ^ (M + N0), L.mul_mem hℓ (L.pow_mem hcinv _)⟩, ?_⟩
    apply Subtype.ext
    show ℓ * single 0 c⁻¹ ^ (M + N0) * π = (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    have keyM : ((single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 c⁻¹) ^ M = 1 := by rw [hcc, one_pow]
    linear_combination (-(single 0 c⁻¹ ^ (M + N0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * hXℓ + (x0 * single 0 c⁻¹ ^ N0) * keyM - hz0

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.exists_finset_homogeneous_generators (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra W) [hN : IsNoetherianRing W] (Q : Ideal W)
    (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal W Q) :
    ∃ T : Finset W, (∀ t ∈ T, t ∈ Q ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ Ideal.span (T : Set W) = Q := by
  classical
  have hsp : Q = Ideal.span {x : W | x ∈ Q ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous W hW Q hQ
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian Q : Q.FG)
  have hmem : ∀ g ∈ G, ∃ T : Finset W, (T : Set W) ⊆ {x : W | x ∈ Q ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} ∧
      g ∈ Ideal.span (T : Set W) := fun g hg => by
    have h1 : g ∈ Q := by rw [← hG]; exact Submodule.subset_span hg
    rw [hsp] at h1
    exact Submodule.mem_span_finite_of_mem_span h1
  choose! Tg hTgS hTg using hmem
  refine ⟨G.biUnion Tg, fun t ht => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨g, hg, ht'⟩ := Finset.mem_biUnion.1 ht
    exact hTgS g hg ht'
  · rw [Ideal.span_le]
    intro t ht
    obtain ⟨g, hg, ht'⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ht)
    exact (hTgS g hg ht').1
  · rw [← hG]
    refine Submodule.span_le.2 fun g hg => ?_
    exact Ideal.span_mono (fun t ht => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨g, hg, ht⟩)) (hTg g hg)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.exists_coeff_zero_eq (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra W) (C4 : Subalgebra A K)
    (hC4 : (fun x => single 0 x) '' (C4 : Set K) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (w : W) :
    ∃ z : C4, (z : K) = (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0 := by
  have h1 : (single 0 ((w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W :=
    Algebra.mem_inf.2 ⟨hW w w.2 0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
  rw [← SetLike.mem_coe, ← hC4] at h1
  obtain ⟨z, hz, hze⟩ := h1
  exact ⟨⟨z, hz⟩, single_right_inj.mp hze⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.exists_prime_over (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra W) (C4 : Subalgebra A K)
    (hC4 : (fun x => single 0 x) '' (C4 : Set K) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (q : Ideal C4) [hq : q.IsPrime] :
    ∃ P : Ideal W, P.IsPrime ∧ ∀ y ∈ q, ∀ (hy : (single 0 (y : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W), (⟨_, hy⟩ : W) ∈ P := by
  classical
  set I : Ideal W := Ideal.span {x : W | ∃ y ∈ q, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (y : K)} with hI
  have hIt : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : W) ∈ I := by rw [htop]; exact Submodule.mem_top
    obtain ⟨f, t, hts, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 h1
    have hy : ∀ a ∈ t, ∃ y ∈ q, (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (y : K) := fun a ha => hts ha
    choose! y hyq hya using hy
    choose z hz using fun a : W => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.exists_coeff_zero_eq W hW C4 hC4 a
    have hsumC : (∑ a ∈ t, z (f a) * y a : C4) = 1 := by
      apply Subtype.ext
      have e1 : ((∑ a ∈ t, f a • a : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 1 := by rw [hsum]; rfl
      have e2 : ((∑ a ∈ t, f a • a : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0 = (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0 := by rw [e1]
      rw [coeff_one_zero, AddSubmonoidClass.coe_finsetSum, coeff_sum, Finsupp.finsetSum_apply] at e2
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e2]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Subalgebra.coe_mul, hz, smul_eq_mul, Subalgebra.coe_mul, hya a ha, coeff_mul_single_zero]
    exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (hsumC ▸ Ideal.sum_mem _ fun a ha =>
      Ideal.mul_mem_left _ _ (hyq a ha)))
  obtain ⟨P, hPm, hIP⟩ := Ideal.exists_le_maximal I hIt
  exact ⟨P, hPm.isPrime, fun y hy hyW => hIP (Ideal.subset_span ⟨y, hy, rfl⟩)⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.isHomogeneous_radical_extendedIdeal (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra W) (Sj : Ideal A) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal W (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal W Sj).radical := by
  have hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal W (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal W Sj) := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span W hW _ fun x hx => by
    obtain ⟨a, -, ha⟩ := hx
    exact ⟨0, by rw [ha]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single 0 _⟩
  rw [← _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.sInf_homogeneousPrimes_eq_radical W hW hJ]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_sInf W _ fun P hP => hP.2.1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.isHomogeneous_prod (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {ι : Type*} (s : Finset ι) (e : ι → W)
    (he : ∀ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (e i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous ((∏ i ∈ s, e i : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  refine Finset.prod_induction e (fun x : W => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (fun a b ha hb => ?_) ?_ he
  · rw [Subalgebra.coe_mul]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_mul ha hb
  · exact ⟨0, by rw [OneMemClass.coe_one]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single 0 1⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.local_generator (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra W) [IsNoetherianRing W]
    (τ : Fin r → K) (hτ : ∀ D, τ D ≠ 0)
    (hτW : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ W ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ W)
    (Sj : Ideal A) (hAW : ∀ a : A, single 0 (algebraMap A K a) ∈ W)
    (hQ0 : ∃ x ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal W Sj).radical, x ≠ 0) (P : Ideal W) [hP : P.IsPrime]
    (hloc : ∃ y ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal W Sj).radical, ∀ q ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal W Sj).radical, ∃ s : W, s ∉ P ∧ s * q ∈ Ideal.span {y}) :
    ∃ (hK : K) (hKW : (single 0 hK : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W), (⟨_, hKW⟩ : W) ∉ P ∧ hK ≠ 0 ∧
      ∃ (cπ : K) (nπ : Fin r → ℤ) (hπW : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W), cπ ≠ 0 ∧
        Ideal.span {(⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hπW⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W hK 0)} = (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W hK 0) Sj).radical := by
  classical
  set Q := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal W Sj).radical with hQdef
  obtain ⟨T, hT, hTsp⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.exists_finset_homogeneous_generators W hW Q (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.isHomogeneous_radical_extendedIdeal W hW Sj)
  obtain ⟨y, hyQ, hy⟩ := hloc
  have hsb : ∀ t ∈ T, ∃ s b : W, s ∉ P ∧ s * t = b * y := fun t ht => by
    obtain ⟨s, hsP, hs⟩ := hy t (hT t ht).1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hs
    exact ⟨s, b, hsP, hb.symm⟩
  choose! s b hsP hsb using hsb
  have hs0 : ∀ t ∈ T, s t ≠ 0 := fun t ht h0 => hsP t ht (h0 ▸ P.zero_mem)
  have hy0 : y ≠ 0 := by
    intro hy0
    obtain ⟨x, hxQ, hx0⟩ := hQ0
    apply hx0
    have hT0 : ∀ t ∈ T, t = 0 := fun t ht => by
      have h1 := hsb t ht
      rw [hy0, mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hs0 t ht)
    have hx : x ∈ Ideal.span (T : Set W) := hTsp ▸ hxQ
    have hle : Ideal.span (T : Set W) ≤ ⊥ := Ideal.span_le.2 fun t ht => by
      rw [hT0 t (Finset.mem_coe.1 ht)]; exact Submodule.zero_mem _
    exact (Submodule.mem_bot W).1 (hle hx)
  have hex : ∃ t0 ∈ T, b t0 ∉ P := by
    by_contra hall
    push Not at hall
    have hyT : y ∈ Ideal.span (T : Set W) := hTsp.symm ▸ hyQ
    obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.1 hyT
    have key : (∏ t ∈ T, s t) * y = (∑ t ∈ T, a t * (∏ t' ∈ T.erase t, s t') * b t) * y := by
      conv_lhs => rw [← ha]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [smul_eq_mul, ← Finset.mul_prod_erase T s ht]
      calc (s t * ∏ t' ∈ T.erase t, s t') * (a t * t) = a t * (∏ t' ∈ T.erase t, s t') * (s t * t) := by ring
        _ = a t * (∏ t' ∈ T.erase t, s t') * b t * y := by rw [hsb t ht]; ring
    have hσ := mul_right_cancel₀ hy0 key
    have hmem : (∏ t ∈ T, s t) ∈ P := hσ ▸ Ideal.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ (hall t ht)
    obtain ⟨t, ht, htP⟩ := (Ideal.IsPrime.prod_mem_iff).1 hmem
    exact hsP t ht htP
  obtain ⟨t0, ht0, hb0⟩ := hex
  obtain ⟨m0, hm0⟩ := (hT t0 ht0).2
  have ht00 : t0 ≠ 0 := by
    intro h0
    have h2 : b t0 * y = 0 := by rw [← hsb t0 ht0, h0, mul_zero]
    exact mul_ne_zero (fun hb => hb0 (by rw [hb]; exact P.zero_mem)) hy0 h2
  have hrel : ∀ t ∈ T, (s t * b t0) * t = (s t0 * b t) * t0 := fun t ht => by
    calc (s t * b t0) * t = b t0 * (s t * t) := by ring
      _ = b t0 * (b t * y) := by rw [hsb t ht]
      _ = b t * (b t0 * y) := by ring
      _ = b t * (s t0 * t0) := by rw [hsb t0 ht0]
      _ = (s t0 * b t) * t0 := by ring
  have heP : ∀ t ∈ T, s t * b t0 ∉ P := fun t ht h =>
    (hP.mem_or_mem h).elim (hsP t ht) hb0
  have hcomp : ∀ t ∈ T, ∃ n, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((s t * b t0 : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n,
      hW _ (s t * b t0).2 n⟩ : W) ∉ P := fun t ht =>
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.exists_component_not_mem W hW P (heP t ht)
  choose! nn hnn using hcomp
  have hmt : ∀ t ∈ T, ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := fun t ht => (hT t ht).2
  choose! mt hmt using hmt
  let e' : W → W := fun t => ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((s t * b t0 : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (nn t), hW _ (s t * b t0).2 _⟩
  let f' : W → W := fun t =>
    ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((s t0 * b t : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (nn t + mt t - m0), hW _ (s t0 * b t).2 _⟩
  have hef : ∀ t ∈ T, ((e' t : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t = (f' t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t0 := fun t ht => by
    have h1 := congrArg (fun x : W => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (nn t + mt t)) (hrel t ht)
    simp only [Subalgebra.coe_mul] at h1
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ _ (hmt t ht), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ _ hm0,
      add_sub_cancel_right] at h1
    exact h1
  set h0 : W := ∏ t ∈ T, e' t with hh0
  have hh0P : h0 ∉ P := fun h => by
    obtain ⟨t, ht, htP⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
    exact hnn t ht htP
  obtain ⟨w0, hw0⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.isHomogeneous_prod W T e' fun t _ => ⟨nn t, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ _⟩
  set c0 : K := (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff w0 with hc0
  set hK : K := c0 * c0 * ∏ D : Fin r, τ D ^ (-(w0 D)) with hhK
  have htpW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w0 ∈ W := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem hτ W hτW w0
  have hLP : (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w0 = single 0 hK := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) w0 hw0]
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, single_mul_single]
    congr 1
    rw [two_nsmul]; abel
  have hKW : (single 0 hK : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W := hLP ▸ W.mul_mem (W.mul_mem h0.2 h0.2) htpW
  have hKP : (⟨_, hKW⟩ : W) ∉ P := by
    intro hmem
    apply hh0P
    have e1 : h0 * h0 = ⟨_, hKW⟩ * ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem hτ W hτW (-w0)⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul]
      rw [← hLP, mul_assoc, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add hτ, add_neg_cancel, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_zero, mul_one]
    exact (hP.mem_or_mem (e1 ▸ Ideal.mul_mem_right _ _ hmem : h0 * h0 ∈ P)).elim id id
  have hK0 : hK ≠ 0 := by
    intro h
    apply hKP
    have : (⟨_, hKW⟩ : W) = 0 := Subtype.ext (by simp [h])
    rw [this]; exact P.zero_mem
  set cπ : K := (t0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m0 with hcπ
  have ht0e : (t0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single m0 cπ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ m0 hm0
  have hcπ0 : cπ ≠ 0 := fun h => ht00 (Subtype.ext (by rw [ht0e, h, single_zero]; rfl))
  have hπW : (single m0 cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W := ht0e ▸ t0.2
  refine ⟨hK, hKW, hKP, hK0, cπ, m0, hπW, hcπ0, ?_⟩
  have hcinv : (single 0 hK⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W hK 0 := by
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted (R := W) (cπ := hK) (nπ := 0)
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero] at h1
  have hrep : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W hK 0, ∃ x ∈ W, ∃ N : ℕ, z = x * single 0 hK⁻¹ ^ N := fun z hz => by
    obtain ⟨x, hx, N, rfl⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hK0 hKW).1 hz
    refine ⟨x, hx, N, ?_⟩
    congr 1
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, single_pow, smul_zero, smul_zero, zpow_neg, zpow_natCast, inv_pow]
  have hπQ : (⟨single m0 cπ, hπW⟩ : W) ∈ Q := by
    have e : (⟨single m0 cπ, hπW⟩ : W) = t0 := Subtype.ext ht0e.symm
    rw [e]; exact (hT t0 ht0).1
  have hprod : ((h0 : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∏ t ∈ T, ((e' t : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    rw [hh0, SubmonoidClass.coe_finsetProd]
  have hQ : ∀ t ∈ Q, ∃ ℓ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W hK 0, (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single m0 cπ * ℓ := by
    intro t htQ
    rw [← hTsp] at htQ
    induction htQ using Submodule.span_induction with
    | mem x hx =>
      have hxT : x ∈ T := hx
      refine ⟨(f' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (∏ t' ∈ T.erase x, ((e' t' : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) *
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w0 * single 0 hK⁻¹, ?_, ?_⟩
      · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted (f' x).2) (Subalgebra.prod_mem _ fun t' _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted (e' t').2))
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted h0.2)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted htpW)) hcinv
      · have h1 := hef x hxT
        have h2 : ((e' x : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ∏ t' ∈ T.erase x, ((e' t' : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
          rw [hprod, Finset.mul_prod_erase T (fun t => ((e' t : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) hxT]
        have h3 : (single 0 hK : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 hK⁻¹ = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.single_zero_mul_single_zero_inv hK0
        rw [← ht0e]
        calc (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ((single 0 hK : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 hK⁻¹) := by rw [h3, mul_one]
          _ = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ((h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w0 * single 0 hK⁻¹) := by rw [← hLP]
          _ = (((e' x : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * (∏ t' ∈ T.erase x, ((e' t' : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) *
                _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w0 * single 0 hK⁻¹ := by rw [← h2]; ring
          _ = (t0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ((f' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (∏ t' ∈ T.erase x, ((e' t' : W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * (h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) *
                _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w0 * single 0 hK⁻¹) := by rw [h1]; ring
    | zero => exact ⟨0, Subalgebra.zero_mem _, by rw [ZeroMemClass.coe_zero, mul_zero]⟩
    | add x z _ _ hx hz =>
      obtain ⟨ℓ1, h1, e1⟩ := hx
      obtain ⟨ℓ2, h2, e2⟩ := hz
      exact ⟨ℓ1 + ℓ2, Subalgebra.add_mem _ h1 h2, by rw [Subalgebra.coe_add, e1, e2, mul_add]⟩
    | smul a x _ hx =>
      obtain ⟨ℓ, hℓ, e1⟩ := hx
      refine ⟨a * ℓ, Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted a.2) hℓ, ?_⟩
      rw [smul_eq_mul, Subalgebra.coe_mul, e1]; ring
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.extendedIdeal_localization Sj hAW hK0 hKW _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hcinv hrep hπW hπQ hQ

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousIdeals.HomogeneousIdeals
