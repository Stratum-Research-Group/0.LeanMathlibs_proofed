import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialPointIdealNorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

structure IsNonarchimedeanNormOn (R : Subalgebra k K) (N : K → ℝ) : Prop where
  zero : N 0 = 0
  one : N 1 = 1
  nonneg : ∀ f, 0 ≤ N f
  le_one : ∀ f ∈ R, N f ≤ 1
  pos : ∀ f ∈ R, f ≠ 0 → 0 < N f
  mul : ∀ f ∈ R, ∀ g ∈ R, N (f * g) = N f * N g
  add : ∀ f ∈ R, ∀ g ∈ R, N (f + g) ≤ max (N f) (N g)

variable {R : Subalgebra k K} {N : K → ℝ}

theorem IsNonarchimedeanNormOn.eq_one_of_isUnitIn (hN : IsNonarchimedeanNormOn R N) {u : K} (hu : IsUnitIn R u) : N u = 1 := by
  have h := hN.mul u hu.1 u⁻¹ hu.2.2
  rw [mul_inv_cancel₀ hu.2.1, hN.one] at h
  have h1 := hN.le_one u hu.1
  have h2 := hN.le_one _ hu.2.2
  have h3 := hN.nonneg u
  have h4 := hN.nonneg u⁻¹
  nlinarith

noncomputable def normOnFractionField (R : Subalgebra k K) (N : K → ℝ) (hF : IsFractionField R) (y : K) : ℝ :=
  N (hF y).choose / N (hF y).choose_spec.2.choose

theorem normOnFractionField_div (hN : IsNonarchimedeanNormOn R N) (hF : IsFractionField R) {a b : K} (ha : a ∈ R) (hb : b ∈ R)
    (hb0 : b ≠ 0) : normOnFractionField R N hF (a / b) = N a / N b := by
  have h := (hF (a / b)).choose_spec
  set a' := (hF (a / b)).choose
  obtain ⟨ha', h2⟩ := h
  have h3 := h2.choose_spec
  set b' := h2.choose
  obtain ⟨hb', hb'0, he⟩ := h3
  show N a' / N b' = _
  have hcross : a' * b = a * b' := by
    rw [div_eq_div_iff hb0 hb'0] at he; exact he.symm
  have hv := congrArg N hcross
  rw [hN.mul _ ha' _ hb, hN.mul _ ha _ hb'] at hv
  rw [div_eq_div_iff (hN.pos _ hb' hb'0).ne' (hN.pos _ hb hb0).ne', hv]

theorem normOnFractionField_of_mem (hN : IsNonarchimedeanNormOn R N) (hF : IsFractionField R) {a : K} (ha : a ∈ R) : normOnFractionField R N hF a = N a := by
  have := normOnFractionField_div hN hF ha R.one_mem one_ne_zero
  rw [div_one, hN.one, div_one] at this; exact this

noncomputable def pointOfNorm (hN : IsNonarchimedeanNormOn R N) (hF : IsFractionField R) : LocalSeminorm k K where
  R := ⊤
  v := normOnFractionField R N hF
  junk := fun _ hy => absurd Algebra.mem_top hy
  nonneg := fun _ => div_nonneg (hN.nonneg _) (hN.nonneg _)
  one := by rw [normOnFractionField_of_mem hN hF R.one_mem, hN.one]
  mul := fun y _ z _ => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF y
    obtain ⟨c, hc, d, hd, hd0, rfl⟩ := hF z
    rw [div_mul_div_comm, normOnFractionField_div hN hF (R.mul_mem ha hc) (R.mul_mem hb hd) (mul_ne_zero hb0 hd0),
      normOnFractionField_div hN hF ha hb hb0, normOnFractionField_div hN hF hc hd hd0, hN.mul _ ha _ hc, hN.mul _ hb _ hd]
    ring
  add := fun y _ z _ => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF y
    obtain ⟨c, hc, d, hd, hd0, rfl⟩ := hF z
    rw [div_add_div _ _ hb0 hd0, normOnFractionField_div hN hF (R.add_mem (R.mul_mem ha hd) (R.mul_mem hb hc)) (R.mul_mem hb hd)
      (mul_ne_zero hb0 hd0), normOnFractionField_div hN hF ha hb hb0, normOnFractionField_div hN hF hc hd hd0, hN.mul _ hb _ hd]
    have hb' := hN.pos _ hb hb0
    have hd' := hN.pos _ hd hd0
    have key := hN.add _ (R.mul_mem ha hd) _ (R.mul_mem hb hc)
    rw [hN.mul _ ha _ hd, hN.mul _ hb _ hc] at key
    rw [div_le_iff₀ (mul_pos hb' hd'), max_mul_of_nonneg _ _ (mul_pos hb' hd').le]
    have e1 : N a / N b * (N b * N d) = N a * N d := by field_simp
    have e2 : N c / N d * (N b * N d) = N b * N c := by field_simp
    rw [e1, e2]; exact key
  triv := fun c => by
    rw [normOnFractionField_of_mem hN hF (R.algebraMap_mem c)]; exact hN.le_one _ (R.algebraMap_mem c)
  supp := fun y _ => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF y
    rw [normOnFractionField_div hN hF ha hb hb0, div_eq_zero_iff]
    have hbne := (hN.pos _ hb hb0).ne'
    constructor
    · rintro (h | h)
      · rintro ⟨-, hne, -⟩
        rcases eq_or_ne a 0 with rfl | ha0
        · exact hne (zero_div _)
        · exact (hN.pos _ ha ha0).ne' h
      · exact absurd h hbne
    · intro hU
      rcases eq_or_ne a 0 with rfl | ha0
      · left; exact hN.zero
      · exact absurd ⟨Algebra.mem_top, div_ne_zero ha0 hb0, Algebra.mem_top⟩ hU

theorem pointOfNorm_toFun_of_mem (hN : IsNonarchimedeanNormOn R N) (hF : IsFractionField R) {a : K} (ha : a ∈ R) : (pointOfNorm hN hF).v a = N a :=
  normOnFractionField_of_mem hN hF ha

def normLtOneIdeal (hN : IsNonarchimedeanNormOn R N) {A : Subalgebra k K} (hAR : A ≤ R) : Ideal A where
  carrier := {a | N a < 1}
  add_mem' := fun {a b} ha hb => by
    show N ((a : K) + b) < 1
    exact lt_of_le_of_lt (hN.add _ (hAR a.2) _ (hAR b.2)) (max_lt ha hb)
  zero_mem' := by show N 0 < 1; rw [hN.zero]; exact zero_lt_one
  smul_mem' := fun c {a} ha => by
    show N ((c : K) * a) < 1
    rw [hN.mul _ (hAR c.2) _ (hAR a.2)]
    have h1 := hN.le_one _ (hAR c.2)
    have h2 := hN.nonneg (c : K)
    have h3 : N a < 1 := ha
    nlinarith [hN.nonneg (a : K)]

theorem normLtOneIdeal_isPrime (hN : IsNonarchimedeanNormOn R N) {A : Subalgebra k K} (hAR : A ≤ R) : (normLtOneIdeal hN hAR).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : A) ∈ normLtOneIdeal hN hAR := by rw [h]; trivial
    have : N 1 < 1 := h1
    rw [hN.one] at this; exact lt_irrefl _ this
  · have h : N ((a : K) * b) < 1 := hab
    rw [hN.mul _ (hAR a.2) _ (hAR b.2)] at h
    by_contra hn
    have ha : ¬ N (a : K) < 1 := fun h' => hn (Or.inl h')
    have hb : ¬ N (b : K) < 1 := fun h' => hn (Or.inr h')
    have ha' := le_antisymm (hN.le_one _ (hAR a.2)) (not_lt.1 ha)
    have hb' := le_antisymm (hN.le_one _ (hAR b.2)) (not_lt.1 hb)
    rw [ha', hb', one_mul] at h
    exact lt_irrefl _ h

noncomputable def localizationAtNormLtOne (hN : IsNonarchimedeanNormOn R N) (A : Subalgebra k K) (hAR : A ≤ R) : Subalgebra k K :=
  localizationAt A (normLtOneIdeal hN hAR)

theorem localizationAtNormLtOne_mem_spec (hN : IsNonarchimedeanNormOn R N) {A : Subalgebra k K} (hAR : A ≤ R) : localizationAtNormLtOne hN A hAR ∈ spec A :=
  ⟨_, normLtOneIdeal_isPrime hN hAR, rfl⟩

theorem le_localizationAtNormLtOne (hN : IsNonarchimedeanNormOn R N) {A : Subalgebra k K} (hRA : R ∈ spec A) (hAR : A ≤ R) :
    R ≤ localizationAtNormLtOne hN A hAR := by
  obtain ⟨q, hq, hRq⟩ := hRA
  have hle : normLtOneIdeal hN hAR ≤ q := by
    intro b hb
    by_contra hbq
    have hU' : IsUnitIn (localizationAt A q) (b : K) :=
      ⟨Algebra.subset_adjoin (Or.inl b.2), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.coe_ne_zero_of_not_mem hbq, Algebra.subset_adjoin (Or.inr ⟨b, hbq, rfl⟩)⟩
    have hU : IsUnitIn R (b : K) := hRq ▸ hU'
    have h1 : N (b : K) < 1 := hb
    rw [hN.eq_one_of_isUnitIn hU] at h1
    exact lt_irrefl _ h1
  exact (le_of_eq hRq).trans (localizationAt_le_of_le hle)

theorem pointOfNorm_isCentredAt (hN : IsNonarchimedeanNormOn R N) (hF : IsFractionField R) {A : Subalgebra k K} (hAR : A ≤ R) :
    (pointOfNorm hN hF).IsCentredAt (localizationAtNormLtOne hN A hAR) := by
  have hp := normLtOneIdeal_isPrime hN hAR
  refine ⟨le_top, fun f hf => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hf
  have hb0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.coe_ne_zero_of_not_mem hb
  have haR : (a : K) ∈ R := hAR a.2
  have hbR : (b : K) ∈ R := hAR b.2
  have hvb : N b = 1 := le_antisymm (hN.le_one _ hbR) (not_lt.1 hb)
  show normOnFractionField R N hF (a / b) ≤ 1 ∧ (normOnFractionField R N hF (a / b) < 1 ↔ _)
  rw [normOnFractionField_div hN hF haR hbR hb0, hvb, div_one]
  refine ⟨hN.le_one _ haR, ⟨fun ha hU => ?_, fun hnU => ?_⟩⟩
  · have hbU : IsUnitIn (localizationAtNormLtOne hN A hAR) (b : K) :=
      ⟨Algebra.subset_adjoin (Or.inl b.2), hb0, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
    have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization.isUnitIn_mul hU hbU
    rw [div_mul_cancel₀ _ hb0] at this
    exact not_isUnitIn_localizationAt_of_mem hp (show a ∈ normLtOneIdeal hN hAR from ha) this
  · by_contra ha
    have ha' : a ∉ normLtOneIdeal hN hAR := ha
    have ha0 : (a : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.coe_ne_zero_of_not_mem ha'
    apply hnU
    refine ⟨hf, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div]
    exact (mem_localizationAt_iff hp).2 ⟨b, a, ha', rfl⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
