import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncLocusOfRegularParameters
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization

universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_away_isSncAt_of_radicalIn_eq_spanIn (hRs : RegularSystemOfParametersOpen k) {J : IdealSheaf k K} {A R : Subalgebra k K} {U : Set K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hRA : R ∈ spec A) (hUf : U.Finite) (hUA : U ⊆ A)
    (hJU : ∀ R' ∈ spec A, radicalIn R' (J R') = radicalIn R' (spanIn R' U)) (hs : IsSncAt J R) :
    ∃ s ∈ A, IsUnitIn R s ∧ ∀ R' ∈ spec (away A s), IsSncAt J R' := by
  classical
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨C, hQ⟩ := hs
  let x : Fin C.r → K := fun i => (C.e i : K)
  have hxR : ∀ i, x i ∈ R := fun i => MonomialDegreeIdeal.boundaryEquation_mem C hQ i
  have hx0 : ∀ i, x i ≠ 0 := fun i => Units.ne_zero _
  have hQe : C.Q = LogRegularLocus.nonnegOrthant C.r := by ext a; exact hQ a
  have he : C.e = LogRegularLocus.unitsOfNeZero x hx0 := by funext i; ext; rfl
  have hmax : nonUnitsIn R = spanIn R (Set.range x ∪ Set.range C.y) := by
    have hm := C.maxl
    rw [hQe, he, LogRegularLocus.spanIn_nonzero_monomials_union_eq x C.y hxR hx0] at hm
    exact hm
  obtain ⟨s₁, hs₁A, hu₁, hxA, hall⟩ := hRs K A R C.r C.c x C.y hA hRA hxR hx0 C.yR hmax C.dim
  set P : K := ∏ i, x i
  have hPR : P ∈ R := Subalgebra.prod_mem _ fun i _ => hxR i
  have hradR : radicalIn R (J R) = radicalIn R {P} := by
    obtain ⟨a₀, ha₀, hord, hrad0⟩ := C.bdry
    rw [hrad0, hQe] at *
    rw [he, LogRegularLocus.coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 a₀ ha₀]
    set b₀ : Fin C.r → ℕ := fun i => (a₀ i).toNat
    have hb1 : ∀ i, 1 ≤ b₀ i := by
      intro i
      obtain ⟨n, hn⟩ := hord _ (LogRegularLocus.single_mem_nonnegOrthant i)
      have h1 := hn i
      have h2 := ha₀ i
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at h1
      simp only [b₀]
      by_contra hlt
      have : a₀ i = 0 := by omega
      rw [this, mul_zero] at h1; omega
    have hm0R : LogRegularLocus.monomial x b₀ ∈ R := LogRegularLocus.monomial_mem hxR b₀
    have hrs : radicalIn R {LogRegularLocus.monomial x b₀} = radicalIn R (spanIn R {LogRegularLocus.monomial x b₀}) := by
      unfold radicalIn; rw [LogRegularLocus.spanIn_spanIn]
    rw [hrs]
    apply LogRegularLocus.radicalIn_spanIn_eq_of_pow_mem hPR
    · rintro _ rfl
      refine ⟨hm0R, 1, ?_⟩
      have e : LogRegularLocus.monomial x b₀ = LogRegularLocus.monomial x (b₀ - 1) * P := by
        rw [show P = LogRegularLocus.monomial x 1 by simp [P, LogRegularLocus.monomial], ← LogRegularLocus.monomial_add]
        congr 1; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]; have := hb1 i; omega
      rw [pow_one, e]
      unfold spanIn
      have : LogRegularLocus.monomial x (b₀ - 1) * P = (⟨_, LogRegularLocus.monomial_mem hxR (b₀ - 1)⟩ : R) • P := by
        rw [Subalgebra.smul_def, smul_eq_mul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · refine ⟨∑ i, b₀ i, ?_⟩
      have hle : ∀ i, b₀ i ≤ ∑ j, b₀ j := fun i =>
        Finset.single_le_sum (f := b₀) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      have e : P ^ (∑ i, b₀ i) = LogRegularLocus.monomial x (fun _ => ∑ i, b₀ i) := by
        simp [P, LogRegularLocus.monomial, Finset.prod_pow]
      have e2 : LogRegularLocus.monomial x (fun _ => ∑ i, b₀ i) =
          LogRegularLocus.monomial x ((fun _ => ∑ i, b₀ i) - b₀) * LogRegularLocus.monomial x b₀ := by
        rw [← LogRegularLocus.monomial_add]; congr 1; funext i; simp only [Pi.add_apply, Pi.sub_apply]; have := hle i; omega
      rw [e, e2]
      unfold spanIn
      have : LogRegularLocus.monomial x ((fun _ => ∑ i, b₀ i) - b₀) * LogRegularLocus.monomial x b₀ =
          (⟨_, LogRegularLocus.monomial_mem hxR ((fun _ => ∑ i, b₀ i) - b₀)⟩ : R) • LogRegularLocus.monomial x b₀ := by
        rw [Subalgebra.smul_def, smul_eq_mul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hAR : A ≤ R := (NormalAffineChart.mem_spec_iff.1 hRA).2.1
  have hB1c := hB.away_chart hA hs₁A hu₁.2.1
  have hRA₁ : R ∈ spec (away A s₁) := by rw [hB1c.2]; exact ⟨hRA, hu₁⟩
  have hUR : radicalIn R (spanIn R U) = radicalIn R {P} := by rw [← hJU R hRA, hradR]
  have hσ : ∀ σ ∈ U, ∃ n : ℕ, σ ^ n ∈ spanIn R {P} := by
    intro σ hσS
    have : σ ∈ radicalIn R (spanIn R U) :=
      ⟨hAR (hUA hσS), 1, by rw [pow_one, LogRegularLocus.spanIn_spanIn]; exact Submodule.subset_span hσS⟩
    rw [hUR] at this; exact this.2
  have hP : ∃ n : ℕ, P ^ n ∈ spanIn R U := by
    have : P ∈ radicalIn R {P} := ⟨hPR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    rw [← hUR] at this
    obtain ⟨-, n, hn⟩ := this
    rw [LogRegularLocus.spanIn_spanIn] at hn
    exact ⟨n, hn⟩
  choose! nσ hnσ using hσ
  obtain ⟨nP, hnP⟩ := hP
  obtain ⟨f, hfA₁, hfu, hf⟩ := LogRegularLocus.exists_away_forall_of_finset hB hB1c.1 (R := R) (insert none (hUf.toFinset.image some))
    (fun o R'' => o.elim (P ^ nP ∈ spanIn R'' U) (fun σ => σ ^ nσ σ ∈ spanIn R'' {P}))
    (by
      intro o ho
      rcases Finset.mem_insert.1 ho with rfl | ho
      · exact LogRegularLocus.exists_away_forall_mem_spanIn hB hRA₁ hnP
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 ho
        exact LogRegularLocus.exists_away_forall_mem_spanIn hB hRA₁ (hnσ σ ((Set.Finite.mem_toFinset hUf).1 hσ)))
  have hB2c := hB.away_chart hB1c.1 hfA₁ hfu.2.1
  have hRB₂ : R ∈ spec (away (away A s₁) f) := by rw [hB2c.2]; exact ⟨hRA₁, hfu⟩
  obtain ⟨f', hf'A, g', hg'B, hf'u, hg'u, heq⟩ := hB.refine hA hB2c.1 hRA hRB₂
  have hB3c := hB.away_chart hB2c.1 hg'B hg'u.2.1
  refine ⟨f', hf'A, hf'u, fun R' hR'0 => ?_⟩
  have hR' := hR'0
  rw [heq, hB3c.2] at hR'
  have hR'B₂ := hR'.1
  have hR'₂ := hR'B₂
  rw [hB2c.2] at hR'₂
  have hR'A₁ := hR'₂.1
  have hR'₁ := hR'A₁
  rw [hB1c.2] at hR'₁
  have hR'A := hR'₁.1
  have hA₁R' : away A s₁ ≤ R' := (NormalAffineChart.mem_spec_iff.1 hR'A₁).2.1
  have hAR' : A ≤ R' := (NormalAffineChart.mem_spec_iff.1 hR'A).2.1
  have hPR' : P ∈ R' := Subalgebra.prod_mem _ fun i _ => hA₁R' (hxA i)
  obtain ⟨c, y, hyR, hmax', hdim'⟩ := hall R' hR'A₁
  have hrad' : radicalIn R' (J R') = radicalIn R' {∏ i, x i} := by
    rw [hJU R' hR'A]
    apply LogRegularLocus.radicalIn_spanIn_eq_of_pow_mem hPR'
    · intro σ hσS
      have h := hf R' hR'B₂ (some σ) (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨σ, (Set.Finite.mem_toFinset hUf).2 hσS, rfl⟩))
      exact ⟨hAR' (hUA hσS), nσ σ, h⟩
    · exact ⟨nP, hf R' hR'B₂ none (Finset.mem_insert_self _ _)⟩
  have hpt : IsChartPoint R' := ⟨_, hB1c.1, hR'A₁⟩
  exact LogRegularLocus.isSncAt_of_boundaryEquations hpt x (fun i => hA₁R' (hxA i)) hx0 hrad' y hyR hmax' hdim'

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization
