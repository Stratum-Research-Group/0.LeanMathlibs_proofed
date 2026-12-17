import Foliation.Curves.GlobalStep.ChartsAndPositiveParts

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def colonIdeal (I₁ I₂ : IdealSheaf k K) : IdealSheaf k K := fun R => {x | ∀ y ∈ I₂ R, x * y ∈ I₁ R}

theorem mem_spanIn_singleton {R : Subalgebra k K} {x g : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem colonIdeal_eq_spanIn_div {I₁ I₂ : IdealSheaf k K} {R : Subalgebra k K} {t s : K} (hs : s ≠ 0)
    (h1 : I₁ R = spanIn R {t}) (h2 : I₂ R = spanIn R {s}) : colonIdeal I₁ I₂ R = spanIn R {t / s} := by
  ext x
  constructor
  · intro hx
    have := hx s (h2 ▸ mem_spanIn_singleton_self R s)
    rw [h1, mem_spanIn_singleton] at this
    obtain ⟨r, hr, hxr⟩ := this
    rw [mem_spanIn_singleton]
    refine ⟨r, hr, ?_⟩
    field_simp
    exact hxr
  · intro hx y hy
    rw [h2] at hy
    rw [mem_spanIn_singleton] at hx hy
    obtain ⟨r, hr, rfl⟩ := hx
    obtain ⟨r', hr', rfl⟩ := hy
    rw [h1, mem_spanIn_singleton]
    refine ⟨r * r', R.mul_mem hr hr', ?_⟩
    field_simp

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact R.pow_mem hx.2.2 n⟩

theorem isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {x y : K} (hy : y ≠ 0) (h : spanIn R {x} = spanIn R {y}) :
    IsUnitIn R (x / y) := by
  have hx : x ∈ spanIn R {y} := h ▸ mem_spanIn_singleton_self R x
  have hy' : y ∈ spanIn R {x} := h ▸ mem_spanIn_singleton_self R y
  rw [mem_spanIn_singleton] at hx hy'
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨r', hr', hr'e⟩ := hy'
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_mul, mul_zero] at hr'e; exact hy hr'e
  refine ⟨by rw [mul_div_assoc, div_self hy, mul_one]; exact hr, by rw [mul_div_assoc, div_self hy, mul_one]; exact hr0,
    ?_⟩
  rw [mul_div_assoc, div_self hy, mul_one]
  have : r⁻¹ = r' := by
    have h1 : r' * r = 1 := by
      have : (r' * r) * y = 1 * y := by rw [one_mul, mul_assoc]; exact hr'e.symm
      exact mul_right_cancel₀ hy this
    exact inv_eq_of_mul_eq_one_left h1
  rw [this]; exact hr'

end

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem spec_away_subset {A : Subalgebra k K} (hA : IsAffineChart A) {f : K} (hf : f ∈ A) (hf0 : f ≠ 0) :
    spec (away A f) ⊆ spec A := by
  rw [((ChartProperties.subalgebraSpectrumProperties k).away_chart hA hf hf0).2]
  exact fun R hR => hR.1

theorem exists_away_generator {J : IdealSheaf k K} {A : Subalgebra k K} (hA : IsAffineChart A) {S : Set K} (hS : S.Finite)
    (hJS : ∀ R ∈ spec A, J R = spanIn R S) {R : Subalgebra k K} (hR : R ∈ spec A) {g : K} (hgR : g ∈ R)
    (hg : J R = spanIn R {g}) :
    ∃ f ∈ A, IsUnitIn R f ∧ IsAffineChart (away A f) ∧ R ∈ spec (away A f) ∧ spec (away A f) ⊆ spec A ∧
      g ∈ away A f ∧ ∀ R' ∈ spec (away A f), J R' = spanIn R' {g} := by
  have hσ : ∀ σ ∈ S, ∃ r ∈ R, σ = r * g := by
    intro σ hσS
    have : σ ∈ J R := by rw [hJS R hR]; exact Submodule.subset_span hσS
    rw [hg, mem_spanIn_singleton] at this
    exact this
  choose! r hrR hr using hσ
  have hgS : g ∈ spanIn R S := by rw [← hJS R hR, hg]; exact mem_spanIn_singleton_self R g
  unfold spanIn at hgS
  rw [SetLike.mem_coe, ← hS.coe_toFinset, Submodule.mem_span_finset] at hgS
  obtain ⟨c, -, hc⟩ := hgS
  set T : Set K := {g} ∪ r '' S ∪ (fun σ => ((c σ : R) : K)) '' S with hT
  have hTf : T.Finite := ((Set.finite_singleton g).union (hS.image _)).union (hS.image _)
  have hTR : T ⊆ R := by
    rintro x ((rfl | ⟨σ, hσ, rfl⟩) | ⟨σ, -, rfl⟩)
    · exact hgR
    · exact hrR σ hσ
    · exact (c σ).2
  obtain ⟨f, hfA, hfU, hTf'⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hR hTf hTR
  have hf0 : f ≠ 0 := hfU.2.1
  have hch := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA hfA hf0
  have hsub := GluingBlowupData.spec_away_subset hA hfA hf0
  refine ⟨f, hfA, hfU, hch.1, by rw [hch.2]; exact ⟨hR, hfU⟩, hsub, hTf' (Or.inl (Or.inl rfl)), ?_⟩
  intro R' hR'
  have hle : away A f ≤ R' := GluingBlowupData.le_of_mem_spec hR'
  rw [hJS R' (hsub hR')]
  apply le_antisymm
  · unfold spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro σ hσS
    rw [hr σ hσS]
    have hrR' : r σ ∈ R' := hle (hTf' (Or.inl (Or.inr ⟨σ, hσS, rfl⟩)))
    have := mem_spanIn_singleton (R := R') (x := r σ * g) (g := g)
    exact this.2 ⟨r σ, hrR', rfl⟩
  · unfold spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro y hy
    rw [Set.mem_singleton_iff.1 hy, SetLike.mem_coe, ← hc]
    refine Submodule.sum_mem _ (fun σ hσ => ?_)
    have hσS : σ ∈ S := hS.mem_toFinset.1 hσ
    have hcR' : ((c σ : R) : K) ∈ R' := hle (hTf' (Or.inr ⟨σ, hσS, rfl⟩))
    have := Submodule.smul_mem (Submodule.span R' S) (⟨(c σ : K), hcR'⟩ : R') (Submodule.subset_span hσS)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact this

theorem isCoherentIdeal_colonIdeal {V : Model k K} (hV : IsNormalVariety V) {I₁ I₂ : IdealSheaf k K} (h1 : IsCoherentIdeal V I₁) (h2 : IsCoherentIdeal V I₂)
    (hpt : ∀ R ∈ V, ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ I₁ R = spanIn R {t} ∧ I₂ R = spanIn R {s} ∧ t / s ∈ R) :
    IsCoherentIdeal V (colonIdeal I₁ I₂) := by
  apply (ChartProperties.idealSheafAxioms k).loc
  intro R hR
  obtain ⟨t, s, ht, hs, hI1, hI2, hts⟩ := hpt R hR
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := (ChartProperties.normalVarietyProperties k).pt hV hR
  obtain ⟨S₁, hS₁f, -, -, hS₁⟩ := h1 A₀ hA₀ hA₀V
  have htR : t ∈ R := isCoherentIdeal_subset hV h1 hR (hI1 ▸ mem_spanIn_singleton_self R t)
  have hsR : s ∈ R := isCoherentIdeal_subset hV h2 hR (hI2 ▸ mem_spanIn_singleton_self R s)
  obtain ⟨f₁, -, -, hA₁, hRA₁, hA₁A₀, -, hg₁⟩ := exists_away_generator hA₀ hS₁f hS₁ hRA₀ htR hI1
  obtain ⟨S₂, hS₂f, -, -, hS₂⟩ := h2 _ hA₁ (hA₁A₀.trans hA₀V)
  obtain ⟨f₂, -, -, hA₂, hRA₂, hA₂A₁, -, hg₂⟩ := exists_away_generator hA₁ hS₂f hS₂ hRA₁ hsR hI2
  refine ⟨_, {t / s}, hA₂, hRA₂, ⟨?_, fun R' hR' => ?_⟩, t / s, rfl, div_ne_zero ht hs⟩
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, (ChartProperties.subalgebraSpectrumProperties k).mem_local]
    intro R' hR'
    have hR'V : R' ∈ V := hA₀V (hA₁A₀ (hA₂A₁ hR'))
    obtain ⟨t', s', ht', hs', hI1', hI2', hts'⟩ := hpt R' hR'V
    have u1 : IsUnitIn R' (t / t') := isUnitIn_div_of_spanIn_eq ht' (by rw [← hg₁ R' (hA₂A₁ hR'), hI1'])
    have u2 : IsUnitIn R' (s' / s) := isUnitIn_div_of_spanIn_eq hs (by rw [← hI2', hg₂ R' hR'])
    have : t / s = t' / s' * (t / t') * (s' / s) := by field_simp
    rw [this]
    exact R'.mul_mem (R'.mul_mem hts' u1.1) u2.1
  · exact colonIdeal_eq_spanIn_div hs (hg₁ R' (hA₂A₁ hR')) (hg₂ R' hR')

end

end Foliation.Curves.GlobalStep.GluingBlowupData
