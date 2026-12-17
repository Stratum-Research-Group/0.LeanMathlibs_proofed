import Foliation.Curves.GaloisCharts.DivisorialValuationRestriction
import Foliation.Curves.GaloisCharts.GoodnessSaturationCoarseModel

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels Desingularization.LogRegularModels Compat.Torification Compat.Algebra

universe u

theorem withTopInt_nsmul_nonneg_iff {e : ℕ} (he : 0 < e) (a : WithTop ℤ) : 0 ≤ e • a ↔ 0 ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => simp [withTopInt_nsmul_top he]
  | coe a =>
    rw [← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe, nsmul_eq_mul]
    constructor
    · intro h; by_contra h'; push Not at h'
      have : (e : ℤ) * a < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast he) h'
      omega
    · intro h; exact mul_nonneg (by positivity) h

theorem withTopInt_nsmul_pos_iff {e : ℕ} (he : 0 < e) (a : WithTop ℤ) : 0 < e • a ↔ 0 < a := by
  induction a using WithTop.recTopCoe with
  | top => simp [withTopInt_nsmul_top he]
  | coe a =>
    rw [← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_lt_coe, WithTop.coe_lt_coe, nsmul_eq_mul]
    constructor
    · intro h; by_contra h'; push Not at h'
      have : (e : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h'
      omega
    · intro h; exact mul_pos (by exact_mod_cast he) h

section Centre

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def valuationCentreIdeal (A : Subalgebra k K) (ν : AddValuation K (WithTop ℤ)) (hA : ∀ a ∈ A, 0 ≤ ν a) : Ideal A where
  carrier := {a | 0 < ν (a : K)}
  add_mem' := by
    intro a b ha hb
    exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add ν _ _)
  zero_mem' := by show 0 < ν ((0 : A) : K); simp
  smul_mem' := by
    intro c a ha
    show 0 < ν ((c * a : A) : K)
    rw [Subalgebra.coe_mul, AddValuation.map_mul]
    exact lt_of_lt_of_le ha (le_add_of_nonneg_left (hA c c.2))

theorem mem_valuationCentreIdeal (A : Subalgebra k K) (ν : AddValuation K (WithTop ℤ)) (hA : ∀ a ∈ A, 0 ≤ ν a) (a : A) :
    a ∈ valuationCentreIdeal A ν hA ↔ 0 < ν (a : K) := Iff.rfl

theorem valuationCentreIdeal_isPrime (A : Subalgebra k K) (ν : AddValuation K (WithTop ℤ)) (hA : ∀ a ∈ A, 0 ≤ ν a) :
    (valuationCentreIdeal A ν hA).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_valuationCentreIdeal]
    simp
  · intro a b hab
    rw [mem_valuationCentreIdeal] at hab ⊢
    rw [mem_valuationCentreIdeal]
    rw [Subalgebra.coe_mul, AddValuation.map_mul] at hab
    by_contra h
    push Not at h
    have ha := le_antisymm h.1 (hA a a.2)
    have hb := le_antisymm h.2 (hA b b.2)
    rw [ha, hb, add_zero] at hab
    exact lt_irrefl _ hab

theorem valuationDominates_valuationCentreIdeal (A : Subalgebra k K) (ν : AddValuation K (WithTop ℤ)) (hA : ∀ a ∈ A, 0 ≤ ν a) :
    ValuationDominates ν (localizationSet k A (valuationCentreIdeal A ν hA)) := by
  have hb0 : ∀ b : A, b ∉ valuationCentreIdeal A ν hA → ν (b : K) = 0 := by
    intro b hb
    rw [mem_valuationCentreIdeal, not_lt] at hb
    exact le_antisymm hb (hA b b.2)
  have hval : ∀ a b : A, b ∉ valuationCentreIdeal A ν hA → ν ((a : K) / (b : K)) = ν (a : K) := by
    intro a b hb
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hb0 b hb]
    simp
  have hnonneg : ∀ x ∈ localizationSet k A (valuationCentreIdeal A ν hA), 0 ≤ ν x := by
    rintro x ⟨a, b, hb, rfl⟩
    rw [hval a b hb]; exact hA a a.2
  intro x hx
  refine ⟨hnonneg x hx, ?_⟩
  constructor
  · intro hpos
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    intro hinv
    have h1 := hnonneg _ hinv
    rw [AddValuation.map_inv] at h1
    have hne : ν x ≠ ⊤ := (AddValuation.ne_top_iff ν).2 hx0
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hz] at h1 hpos
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at h1
    have : (0 : ℤ) < z := by exact_mod_cast hpos
    have : (0 : ℤ) ≤ -z := by exact_mod_cast h1
    omega
  · rintro (h0 | hinv)
    · rw [h0]; simp
    · obtain ⟨a, b, hb, rfl⟩ := hx
      rw [hval a b hb]
      by_contra hle
      have ha : a ∉ valuationCentreIdeal A ν hA := hle
      apply hinv
      have hb' : (b : K) ≠ 0 := by
        intro h; have := hb0 b hb; rw [h, AddValuation.map_zero] at this; exact WithTop.top_ne_coe this
      have ha' : (a : K) ≠ 0 := by
        intro h; have := hb0 a ha; rw [h, AddValuation.map_zero] at this; exact WithTop.top_ne_coe this
      exact ⟨b, a, ha, by rw [inv_div]⟩

end Centre

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels Desingularization.LogRegularModels Compat.Torification Compat.Algebra GaloisCharts

universe u

theorem chartDerivationNotIncreasingOverNonLcLocus : ChartDerivationNotIncreasingOverNonLcLocus.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ D _ sX AX sW AW m hW hm A G l hpiece g hg δ hchart μ hμ hAμ hnot
  obtain ⟨hAfg, hAfrac, -, hAW, hAG, -, hAgen⟩ := hpiece
  obtain ⟨-, -, -, -, hdom, -, -, hLc⟩ := hW

  have hKfg : (⊤ : IntermediateField k K).FG := by
    obtain ⟨T, hT⟩ := hAfg
    refine ⟨T, eq_top_iff.2 (fun x _ => ?_)⟩
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hAfrac x
    have hle := IntermediateField.algebra_adjoin_le_adjoin k (T : Set K)
    rw [hT] at hle
    exact div_mem (hle ha) (hle hb)
  obtain ⟨e, he, ν₀, hdiv, hspec⟩ := exists_divisorial_restrict_eq_nsmul hKfg μ hμ
  have hA0 : ∀ a ∈ A, 0 ≤ ν₀ a := fun a ha => (withTopInt_nsmul_nonneg_iff he _).1 (by rw [← hspec]; exact hAμ a ha)

  set P := valuationCentreIdeal A ν₀ hA0 with hPdef
  have hP : P.IsPrime := valuationCentreIdeal_isPrime A ν₀ hA0
  haveI := hP
  have hAPset : ((localizationAt A P : Subalgebra k K) : Set K) = localizationSet k A P := (GlobalStep.localizationSet_eq_localizationAt hP).symm
  have hAPloc : IsLocalRingOfPiece k A (localizationAt A P) := ⟨P, hP, hAPset⟩
  have hVAP : ValuationDominates ν₀ ((localizationAt A P : Subalgebra k K) : Set K) := by
    rw [hAPset]; exact valuationDominates_valuationCentreIdeal A ν₀ hA0
  obtain ⟨OX, hOX, hRD⟩ := hdom (localizationAt A P) (hAW _ hAPloc)
  have hVX : ValuationDominates ν₀ (OX : Set K) := by
    intro x hx
    have h1 := hVAP x (hRD.1 hx)
    exact ⟨h1.1, h1.2.trans (hRD.2 x hx).symm⟩
  have hVX' : ValuationDominates (μ.comap (algebraMap K L)) (OX : Set K) := by
    intro x hx
    have h1 := hVX x hx
    show 0 ≤ μ (algebraMap K L x) ∧ (0 < μ (algebraMap K L x) ↔ _)
    rw [hspec, withTopInt_nsmul_nonneg_iff he, withTopInt_nsmul_pos_iff he]
    exact h1
  have hnlc := hnot OX hOX hVX'
  have hgen := hAgen _ hAPloc OX hOX hRD
  have hGeq := hAG _ hAPloc
  have hG0 : G ≠ 0 := hGeq.1
  obtain ⟨f, hf0, hineq⟩ := hLc ν₀ hdiv OX hOX hVX hnlc l hgen (localizationAt A P) (hAW _ hAPloc) hVAP G hGeq
  beta_reduce at hineq

  refine ⟨algebraMap K L f, (map_ne_zero_iff _ (algebraMap K L).injective).2 hf0, ?_⟩
  rw [hchart f, one_nsmul, one_nsmul, add_zero, AddValuation.map_mul, AddValuation.map_inv, hspec, hspec]
  have hgm : m • μ g = e • ν₀ G := by rw [← AddValuation.map_pow, hg, hspec]
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne', eq_comm, map_eq_zero_iff _ (algebraMap K L).injective] at hg
    exact hG0 hg
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν₀).2 hf0)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν₀).2 hG0)
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff μ).2 hg0)
  rw [← hb, ← hc] at hineq
  rw [← hγ, ← hc] at hgm
  rw [← hγ, ← hb]
  by_cases hlD : l * D f = 0
  · rw [hlD, AddValuation.map_zero, withTopInt_nsmul_top hm] at hineq
    exact absurd hineq (by rw [← WithTop.coe_nsmul, ← WithTop.coe_add]; exact not_le.2 (WithTop.coe_lt_top _))
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν₀).2 hlD)
  rw [← ha] at hineq ⊢
  rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul,
    nsmul_eq_mul] at hineq
  rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul, nsmul_eq_mul] at hgm
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  nlinarith

end Foliation.Curves.GaloisCharts
