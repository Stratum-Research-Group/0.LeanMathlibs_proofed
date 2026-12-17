import Foliation.Curves.GlobalStep.ValuationRingAsLocalisedNormalisation

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section

section chase
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]
variable {μ : AddValuation L (WithTop ℤ)} {ν : AddValuation K (WithTop ℤ)} {n : ℕ}
  (hres : ∀ x : K, μ (algebraMap K L x) = n • ν x)
  {ξ : Subalgebra k L} (hO : ∀ y ∈ ξ, 0 ≤ μ y) (hU : ∀ y ∈ ξ, μ y = 0 → y⁻¹ ∈ ξ)

include hres hU in

theorem map_mem_of_mem_spec_of_map_mem {A R' : Subalgebra k K} (hA : ∀ a ∈ A, algebraMap K L a ∈ ξ) (hR' : R' ∈ spec A)
    (hν : ∀ y ∈ R', 0 ≤ ν y) : ∀ y ∈ R', algebraMap K L y ∈ ξ := by
  obtain ⟨q, hq, rfl⟩ := hR'
  have key : localizationAt A q ≤ ξ.comap (IsScalarTower.toAlgHom k K L) := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hA z hz
    · show algebraMap K L (b : K)⁻¹ ∈ ξ
      have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_not_mem_prime hb
      have h1 : 0 ≤ ν ((b : K)⁻¹) := hν _ (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))
      have h2 : 0 ≤ ν (b : K) := hν _ (le_localizationAt A q b.2)
      have h0 : ν (b : K) = 0 := by
        obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero ν hb0
        rw [AddValuation.map_inv, hc, ← WithTop.LinearOrderedAddCommGroup.coe_neg] at h1
        rw [hc] at h2 ⊢
        have : (0 : ℤ) ≤ -c := by exact_mod_cast h1
        have : (0 : ℤ) ≤ c := by exact_mod_cast h2
        exact_mod_cast (show c = 0 by omega)
      rw [map_inv₀]
      exact hU _ (hA _ b.2) (by rw [hres, h0, nsmul_zero])
  intro y hy
  exact key hy

theorem map_mem_normalize_adjoin_of_normal (hN : IsNormal ξ) {S : Set K} (hS : ∀ y ∈ S, algebraMap K L y ∈ ξ) :
    ∀ y ∈ normalization (Algebra.adjoin k S), algebraMap K L y ∈ ξ := by
  have hadj : ∀ y ∈ Algebra.adjoin k S, algebraMap K L y ∈ ξ := by
    have hle : Algebra.adjoin k S ≤ ξ.comap (IsScalarTower.toAlgHom k K L) := Algebra.adjoin_le hS
    exact fun y hy => hle hy
  intro y hy
  have hint := mem_normalize_iff_isIntegral.1 hy
  let adj := Algebra.adjoin k S
  let φ : adj →+* ξ := RingHom.codRestrict ((algebraMap K L).comp adj.val.toRingHom) ξ (fun a => hadj a a.2)
  have h2 : IsIntegral ξ (algebraMap K L y) :=
    IsIntegral.map_of_comp_eq φ (algebraMap K L) (RingHom.ext (fun r => rfl)) hint
  exact hN _ h2

include hres hU in

theorem map_mem_nbl_chart_of_normal (hN : IsNormal ξ) {R₂ R' : Subalgebra k K} {J : Set K} {j : K}
    (hR₂ : ∀ y ∈ R₂, algebraMap K L y ∈ ξ) (hJ : ∀ x ∈ J, algebraMap K L x / algebraMap K L j ∈ ξ)
    (hR' : R' ∈ spec (normalization (Algebra.adjoin k ((R₂ : Set K) ∪ (fun f => f / j) '' J))))
    (hν : ∀ y ∈ R', 0 ≤ ν y) : ∀ y ∈ R', algebraMap K L y ∈ ξ := by
  refine map_mem_of_mem_spec_of_map_mem hres hU (map_mem_normalize_adjoin_of_normal hN ?_) hR' hν
  rintro y (hy | ⟨x, hx, rfl⟩)
  · exact hR₂ y hy
  · rw [map_div₀]; exact hJ x hx

include hres hO hU in

theorem chart_ratio_mem_of_valuation_le {J : Set K} {j : K} (hj0 : j ≠ 0) (hjJ : j ∈ J) (hJν : ∀ x ∈ J, 0 ≤ ν (x / j)) {ε : L}
    (hε0 : ε ≠ 0) (hε : ∀ x ∈ J, algebraMap K L x / ε ∈ ξ) {x₀ : K} (hx₀ : x₀ ∈ J)
    (hx₀ε : μ (algebraMap K L x₀) ≤ μ ε) : ∀ x ∈ J, algebraMap K L x / algebraMap K L j ∈ ξ := by
  have hj' : algebraMap K L j ≠ 0 := (map_ne_zero _).2 hj0
  have h1 := hε j hjJ
  have hx0j : μ (algebraMap K L j) ≤ μ (algebraMap K L x₀) := by
    have e1 : algebraMap K L x₀ = algebraMap K L (x₀ / j) * algebraMap K L j := by
      rw [← map_mul, div_mul_cancel₀ _ hj0]
    rw [e1, AddValuation.map_mul]
    exact le_add_of_nonneg_left (by rw [hres]; exact nsmul_nonneg (hJν x₀ hx₀) n)
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ (div_ne_zero hj' hε0)
  obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero μ hε0
  have e2 : algebraMap K L j / ε * ε = algebraMap K L j := div_mul_cancel₀ _ hε0
  have h3 := congrArg μ e2
  rw [AddValuation.map_mul, ha, hc] at h3
  have h4 : μ (algebraMap K L j) ≤ μ ε := le_trans hx0j hx₀ε
  rw [← h3, hc, ← WithTop.coe_add, WithTop.coe_le_coe] at h4
  have h5 := hO _ h1
  rw [ha] at h5
  have h6 : (0 : ℤ) ≤ a := by exact_mod_cast h5
  have ha0 : a = 0 := by omega
  have hinv := hU _ h1 (by rw [ha, ha0]; rfl)
  rw [inv_div] at hinv
  intro x hx
  have e3 : algebraMap K L x / algebraMap K L j = (algebraMap K L x / ε) * (ε / algebraMap K L j) := by
    field_simp
  rw [e3]
  exact Subalgebra.mul_mem _ (hε x hx) hinv

theorem div_mem_of_mem_spanIn {R₁ : Subalgebra k K} (hR₁ : ∀ y ∈ R₁, algebraMap K L y ∈ ξ) {S : Set K} {ε : L}
    (hS : ∀ s ∈ S, algebraMap K L s / ε ∈ ξ) : ∀ x ∈ spanIn R₁ S, algebraMap K L x / ε ∈ ξ := by
  intro x hx
  unfold spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => rw [map_zero, zero_div]; exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => rw [map_add, add_div]; exact Subalgebra.add_mem _ ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_div_assoc]
    exact Subalgebra.mul_mem _ (hR₁ _ r.2) ha

include hO hU in

theorem valuation_eq_zero_and_inv_mem_of_nonpos {y : L} (hy : y ∈ ξ) (hle : μ y ≤ 0) : μ y = 0 ∧ y⁻¹ ∈ ξ := by
  have h := le_antisymm hle (hO y hy)
  exact ⟨h, hU y hy h⟩

end chase

section icl
variable {k L : Type u} [Field k] [Field L] [Algebra k L] [Desingularization.PerfectBaseField k]

theorem isIntegral_div_of_mem_icl {A' Bq : Subalgebra k L} (hA'Bq : A' ≤ Bq) {I : Set L} {e : L} (hI : ∀ y ∈ I, y / e ∈ Bq) :
    ∀ x ∈ Desingularization.LogRegularModels.integralClosureIdeal A' I, IsIntegral Bq (x / e) := by
  intro x hx
  refine (Localizations.isIntegral_iff_forall_isValuationSubalgebra k).2 (fun O' hO' hBO' => ?_)
  have hA'O' : A' ≤ O' := le_trans hA'Bq hBO'
  have hx' := ((ChartProperties.integralClosureAxioms k).val).1 hx O' hO' hA'O'
  clear hx
  unfold spanIn at hx'
  rw [SetLike.mem_coe] at hx'
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hBO' (hI y hy)
  | zero => simp
  | add a b _ _ ha hb => rw [add_div]; exact O'.add_mem ha hb
  | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact O'.mul_mem r.2 hy

end icl

section sub
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem le_valuation_of_mem_span' (μ : AddValuation L (WithTop ℤ)) {A' : Subalgebra k L} (hA' : ∀ a ∈ A', 0 ≤ μ a) {S : Set L}
    {c : WithTop ℤ} (hS : ∀ s ∈ S, c ≤ μ s) : ∀ x ∈ Submodule.span A' S, c ≤ μ x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => rw [AddValuation.map_zero]; exact le_top
  | add a b _ _ ha hb => exact le_trans (le_min ha hb) (AddValuation.map_add μ _ _)
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, AddValuation.map_mul]
    exact le_add_of_nonneg_of_le (hA' _ r.2) ha

theorem idealCarrier_span_pow (A' : Subalgebra k L) (Gs : Set L) (hGs : Gs ⊆ A') (m : ℕ) :
    idealCarrier ((Ideal.span {x : A' | (x : L) ∈ Gs}) ^ m) = ((Submodule.span A' Gs ^ m : Submodule A' L) : Set L) := by
  let ψ : A' →ₐ[A'] L := Algebra.ofId A' L
  have h1 : ∀ I : Ideal A', idealCarrier I = ((Submodule.map ψ.toLinearMap I : Submodule A' L) : Set L) := by
    intro I; ext x; simp [idealCarrier, ψ]
  have h2 : Submodule.map ψ.toLinearMap (Ideal.span {x : A' | (x : L) ∈ Gs}) = Submodule.span A' Gs := by
    rw [Ideal.span, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨⟨y, hGs hy⟩, hy, rfl⟩
  rw [h1, Submodule.map_pow, h2]

theorem submodule_fg_of_le_one {A' : Subalgebra k L} [IsNoetherianRing A'] {I : Submodule A' L} (h : I ≤ 1) : I.FG := by
  have hr : I ≤ LinearMap.range (Algebra.linearMap A' L) := by rw [← Submodule.one_eq_range]; exact h
  rw [← Submodule.map_comap_eq_of_le hr]
  exact Submodule.FG.map _ (IsNoetherian.noetherian _)

theorem adjoin_ratioAlgebraGenerators_fg {A' : Subalgebra k L} [IsNoetherianRing A'] (hA'fg : A'.FG) {I1 I2 : Submodule A' L} (h1 : I1 ≤ 1)
    (h2 : I2 ≤ 1) (e e' ρ : L) : (Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ)).FG := by
  obtain ⟨t, ht⟩ := hA'fg
  obtain ⟨T1, hT1⟩ := submodule_fg_of_le_one h1
  obtain ⟨T2, hT2⟩ := submodule_fg_of_le_one h2
  set Gs : Set L := (t : Set L) ∪ (fun x => x / e) '' (T1 : Set L) ∪ (fun x => x / e') '' (T2 : Set L) ∪ {ρ}
  have hGfin : Gs.Finite :=
    (((Finset.finite_toSet t).union ((Finset.finite_toSet T1).image _)).union
      ((Finset.finite_toSet T2).image _)).union (Set.finite_singleton ρ)
  have hA'G : ∀ a ∈ A', a ∈ Algebra.adjoin k Gs := by
    intro a ha
    have : a ∈ Algebra.adjoin k (t : Set L) := by rw [ht]; exact ha
    exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl (Or.inl hy))) this
  have hdiv : ∀ (T : Finset L) (I : Submodule A' L) (c : L), Submodule.span A' (T : Set L) = I →
      (∀ z ∈ T, z / c ∈ Algebra.adjoin k Gs) → ∀ x ∈ I, x / c ∈ Algebra.adjoin k Gs := by
    intro T I c hT hz x hx
    rw [← hT] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hz y hy
    | zero => simp
    | add a b _ _ ha hb => rw [add_div]; exact Subalgebra.add_mem _ ha hb
    | smul r a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact Subalgebra.mul_mem _ (hA'G _ r.2) ha
  have heq : Algebra.adjoin k (ratioAlgebraGenerators (A' : Set L) I1 I2 e e' ρ) = Algebra.adjoin k Gs := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro y (((hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | hy)
      · exact hA'G y hy
      · exact hdiv T1 I1 e hT1 (fun z hz => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨z, hz, rfl⟩)))) x hx
      · exact hdiv T2 I2 e' hT2 (fun z hz => Algebra.subset_adjoin (Or.inl (Or.inr ⟨z, hz, rfl⟩))) x hx
      · rw [Set.mem_singleton_iff.1 hy]; exact Algebra.subset_adjoin (Or.inr rfl)
    · refine Algebra.adjoin_le ?_
      rintro y (((hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | hy)
      · have : y ∈ Algebra.adjoin k (t : Set L) := Algebra.subset_adjoin hy
        rw [ht] at this
        exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl this)))
      · have hxI : x ∈ I1 := by rw [← hT1]; exact Submodule.subset_span hx
        exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨x, hxI, rfl⟩)))
      · have hxI : x ∈ I2 := by rw [← hT2]; exact Submodule.subset_span hx
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, hxI, rfl⟩))
      · rw [Set.mem_singleton_iff.1 hy]; exact Algebra.subset_adjoin (Or.inr rfl)
  exact ⟨hGfin.toFinset, by rw [hGfin.coe_toFinset, heq]⟩

theorem valuation_nonneg_on_adjoin_ratioAlgebraGenerators (μ : AddValuation L (WithTop ℤ)) {A' : Set L} (hA' : ∀ a ∈ A', 0 ≤ μ a)
    (hk : ∀ c : k, 0 ≤ μ (algebraMap k L c)) {I1 I2 : Set L} {e e' ρ : L} (he : e ≠ 0) (he' : e' ≠ 0)
    (h1 : ∀ x ∈ I1, μ e ≤ μ x) (h2 : ∀ x ∈ I2, μ e' ≤ μ x) (hρ : 0 ≤ μ ρ) :
    ∀ y ∈ Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' ρ), 0 ≤ μ y := by
  have hdiv : ∀ c x : L, c ≠ 0 → μ c ≤ μ x → 0 ≤ μ (x / c) := by
    intro c x hc hcx
    by_cases hx : x = 0
    · rw [hx, zero_div, AddValuation.map_zero]; exact le_top
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ (div_ne_zero hx hc)
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero μ hc
    have e1 : x / c * c = x := div_mul_cancel₀ _ hc
    have h3 := congrArg μ e1
    rw [AddValuation.map_mul, ha, hb] at h3
    rw [← h3, hb, ← WithTop.coe_add, WithTop.coe_le_coe] at hcx
    rw [ha]; exact_mod_cast (show (0 : ℤ) ≤ a by omega)
  have hle : Algebra.adjoin k (ratioAlgebraGenerators A' I1 I2 e e' ρ) ≤ valuationSubalgebraOfNonnegOnScalars μ hk := by
    refine Algebra.adjoin_le ?_
    rintro y (((hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | hy)
    · exact hA' y hy
    · exact hdiv e x he (h1 x hx)
    · exact hdiv e' x he' (h2 x hx)
    · rw [Set.mem_singleton_iff.1 hy]; exact hρ
  exact fun y hy => hle hy

end sub

end

end Foliation.Curves.GlobalStep
