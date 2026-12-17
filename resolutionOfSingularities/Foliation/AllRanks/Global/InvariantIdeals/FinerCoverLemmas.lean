import Foliation.AllRanks.Global.InvariantIdeals.EtaleLogDerivationFreeness
import Foliation.AllRanks.Global.InvariantIdeals.LatticeUnderFiniteExtension
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuationsOfStableIdeals
import Foliation.Curves.GlobalStep.KrullDomainOfNormal
import Foliation.Curves.GaloisCharts.DivisorialValuationRestriction
import Foliation.Curves.GlobalStep.IntegralClosureOfChart
import Foliation.Curves.GlobalStep.NormalisedValuationOfDVR
import Foliation.Curves.GlobalStep.VeryGoodLocusOverLcLocus
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

universe u

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.CompleteModels

section Gen

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_heightOne_prime_not_mem_localizationAt' [Desingularization.PerfectBaseField k] {A : Subalgebra k K} (hA : IsAffineChart A) {x : K} (hx : x ∉ A) :
    ∃ (P : Ideal A) (_ : P.IsPrime), P.height = 1 ∧ IsDiscreteValuationRing (localizationAt A P) ∧ x ∉ localizationAt A P := by
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have h1 : ∃ R ∈ spec A, x ∉ R := by
    by_contra h
    push Not at h
    exact hx (hb.mem_local.2 h)
  obtain ⟨R, hR, hxR⟩ := h1
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := ⟨A, hA, hR⟩
  have h2 : ∃ ξ ∈ spec R, IsDiscreteValuationRing ξ ∧ x ∉ ξ := by
    by_contra h
    push Not at h
    exact hxR (((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.krullProperty k).mem hpt).2 h)
  obtain ⟨ξ, hξ, hdvr, hxξ⟩ := h2
  have hξA := hb.trans hR hξ
  have hAξ : A ≤ ξ := ((hb.spec_iff.1 hξA).2).1
  obtain ⟨P, hP, -, hEq, hloc⟩ := hb.atPrime hAξ hξA
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · letI := (Subalgebra.inclusion hAξ).toRingHom.toAlgebra
    haveI := hloc
    have h3 := IsLocalization.AtPrime.ringKrullDim_eq_height P ξ
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h3
    exact_mod_cast h3.symm
  · rw [← hEq]; exact hdvr
  · rw [← hEq]; exact hxξ

theorem valuation_div_nonneg_of_le' (μ : AddValuation K (WithTop ℤ)) {g y : K} (hg : g ≠ 0) (h : μ g ≤ μ y) :
    0 ≤ μ (y / g) := by
  obtain ⟨m, hm⟩ := exists_val_eq_coe μ hg
  rw [AddValuation.map_div, hm]
  rw [hm] at h
  cases hy : μ y with
  | top => simp
  | coe n =>
    rw [hy] at h
    have hmn : m ≤ n := by exact_mod_cast h
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
    exact_mod_cast (by omega : (0 : ℤ) ≤ n - m)

theorem nsmul_nonneg_iff_withTop {e : ℕ} (he : 0 < e) (v : WithTop ℤ) : 0 ≤ e • v ↔ 0 ≤ v := by
  induction v using WithTop.recTopCoe with
  | top =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [succ_nsmul, WithTop.add_top]
  | coe n =>
    rw [← WithTop.coe_nsmul, WithTop.coe_nonneg, WithTop.coe_nonneg, nsmul_eq_mul]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have : (e : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast he) hn
      omega
    · intro h
      exact mul_nonneg (by exact_mod_cast he.le) h

theorem nsmul_pos_iff_withTop {e : ℕ} (he : 0 < e) (v : WithTop ℤ) : 0 < e • v ↔ 0 < v := by
  induction v using WithTop.recTopCoe with
  | top =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [succ_nsmul, WithTop.add_top]
  | coe n =>
    rw [← WithTop.coe_nsmul, WithTop.coe_pos, WithTop.coe_pos, nsmul_eq_mul]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have : (e : ℤ) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast he.le) hn
      omega
    · intro h
      exact mul_pos (by exact_mod_cast he) h

end Gen

section Chart

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem awayIn_mono {C D : Subalgebra k E} (h : C ≤ D) (f : E) : awayIn C f ≤ awayIn D f :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ (fun _ hx => h hx))

theorem isEtaleOver_cancel {R A B : Subalgebra k E} (h1 : IsEtaleOver R A) (h2 : IsEtaleOver R B) (hAB : A ≤ B) :
    IsEtaleOver A B := by
  obtain ⟨hRA, e1⟩ := h1
  obtain ⟨hRB, e2⟩ := h2
  refine ⟨hAB, ?_⟩
  letI iRA : Algebra R A := (Subalgebra.inclusion hRA).toRingHom.toAlgebra
  letI iAB : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI iRB : Algebra R B := (Subalgebra.inclusion hRB).toRingHom.toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale R A := e1
  haveI : Algebra.Etale R B := e2
  exact Algebra.Etale.of_restrictScalars R A B

theorem le_of_isAdmissibleCover_of_fractionFieldIn_le {A A₁ A₂ : Subalgebra k E} {P : Set E} (h₁ : IsAdmissibleCover A A₁ P)
    (h₂ : IsAdmissibleCover A A₂ P) (hfr : fractionFieldIn A₁ ≤ fractionFieldIn A₂) : A₁ ≤ A₂ := by
  obtain ⟨-, L₁, hL₁, -, rfl, -⟩ := h₁
  obtain ⟨-, L₂, hL₂, -, rfl, -⟩ := h₂
  intro x hx
  refine Algebra.mem_inf.2 ⟨isIntegral_of_mem_normalizationIn hx, ?_⟩
  exact fractionFieldIn_normalizationIn_le A L₂ (hfr (mem_fractionFieldIn_of_mem _ hx))

theorem isAdmissibleCover_base_le {A A₁ : Subalgebra k E} {P : Set E} (h₁ : IsAdmissibleCover A A₁ P) : A ≤ A₁ := by
  obtain ⟨-, L₁, hL₁, -, rfl, -⟩ := h₁
  exact le_normalizationIn A L₁ hL₁

theorem isIntegral_of_mem_isAdmissibleCover {A A₁ : Subalgebra k E} {P : Set E} (h₁ : IsAdmissibleCover A A₁ P) :
    ∀ x ∈ A₁, IsIntegral A x := by
  obtain ⟨-, L₁, hL₁, -, rfl, -⟩ := h₁
  exact fun x hx => isIntegral_of_mem_normalizationIn hx

theorem isIntegrallyClosed_of_forall_isIntegral (C : Subalgebra k E) (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) : IsIntegrallyClosed C := by
  letI := algebraOfLe (fractionFieldIn C) C (fun a ha => mem_fractionFieldIn_of_mem C ha)
  haveI := algebraOfLe_isFractionRing (fractionFieldIn C) C (fun a ha => mem_fractionFieldIn_of_mem C ha) exists_div_ne_zero_of_mem_fractionFieldIn
  rw [isIntegrallyClosed_iff (fractionFieldIn C)]
  intro x hx
  have hx' : IsIntegral C (x : E) :=
    IsIntegral.map_of_comp_eq (RingHom.id C) (fractionFieldIn C).val.toRingHom (RingHom.ext fun _ => rfl) hx
  exact ⟨⟨x, hnorm x x.2 hx'⟩, rfl⟩

theorem top_fg_fractionFieldIn' (C : Subalgebra k E) (hfg : C.FG) (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) :
    (⊤ : IntermediateField k (fractionFieldIn C)).FG := by
  have hch := isChart_chartInFraction C hfg hnorm
  obtain ⟨t, ht⟩ := hch.1
  refine ⟨t, eq_top_iff.2 (fun x _ => ?_)⟩
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hch.2.1 x
  have hle : chartInFraction C ≤ (IntermediateField.adjoin k (t : Set (fractionFieldIn C))).toSubalgebra := by
    rw [← ht]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
  exact (IntermediateField.adjoin k (t : Set (fractionFieldIn C))).div_mem (hle ha) (hle hb)

theorem nonneg_iff_mem_localizationAt (C : Subalgebra k E) (Q : Ideal C) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ))
    (hO : valuationRingIn (fractionFieldIn C) μ = (localizationAt C Q : Set E)) (x : fractionFieldIn C) : 0 ≤ μ x ↔ (x : E) ∈ localizationAt C Q := by
  constructor
  · intro h
    have h' : (x : E) ∈ valuationRingIn (fractionFieldIn C) μ := ⟨x.2, h⟩
    rw [hO] at h'
    exact h'
  · intro h
    have h' : (x : E) ∈ (localizationAt C Q : Set E) := h
    rw [← hO] at h'
    obtain ⟨h'', hv⟩ := h'
    exact hv

theorem pos_of_mem_prime (C : Subalgebra k E) (Q : Ideal C) (hQ : Q.IsPrime) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ))
    (hO : valuationRingIn (fractionFieldIn C) μ = (localizationAt C Q : Set E)) (a : C) (haQ : a ∈ Q) :
    0 < μ ⟨(a : E), mem_fractionFieldIn_of_mem C a.2⟩ := by
  have memO := nonneg_iff_mem_localizationAt C Q μ hO
  set aK : fractionFieldIn C := ⟨(a : E), mem_fractionFieldIn_of_mem C a.2⟩ with haK
  have haO : 0 ≤ μ aK := (memO aK).2 (self_le_localizationAt C Q a.2)
  rcases lt_or_eq_of_le haO with h | h
  · exact h
  · exfalso
    have ha0 : (a : E) ≠ 0 := by
      intro h0
      have : aK = 0 := Subtype.ext h0
      rw [this, AddValuation.map_zero] at h
      exact WithTop.top_ne_zero h.symm
    have hinv : 0 ≤ μ aK⁻¹ := by rw [AddValuation.map_inv, ← h, neg_zero]
    rw [memO] at hinv
    obtain ⟨c, b, hb, hcb⟩ := (mem_localizationAt_iff_div hQ).1 hinv
    apply hb
    have hb0 := coe_ne_zero_of_not_mem hb
    have e : (b : E) = a * c := by
      have : (a : E)⁻¹ = (c : E) / b := hcb
      field_simp at this
      linear_combination this
    have : b = a * c := Subtype.ext (by rw [e]; rfl)
    rw [this]
    exact Q.mul_mem_right c haQ

theorem exists_heightOne_divisorial_not_mem' [IsAlgClosed k] (C : Subalgebra k E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) {x : E} (hxF : x ∈ fractionFieldIn C) (hx : x ∉ C) :
    ∃ Q : Ideal C, Q.IsPrime ∧ Q.height = 1 ∧ ∃ ν : AddValuation (fractionFieldIn C) (WithTop ℤ), IsDivisorial k ν ∧
      valuationRingIn (fractionFieldIn C) ν = (localizationAt C Q : Set E) ∧ x ∉ localizationAt C Q := by
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hAch := isChart_chartInFraction C hfg hnorm
  set A := chartInFraction C with hAdef
  set xK : fractionFieldIn C := ⟨x, hxF⟩ with hxK
  have hxA : xK ∉ A := fun h => hx h
  obtain ⟨P, hP, hPh, hdvr, hxP⟩ := exists_heightOne_prime_not_mem_localizationAt' hAch hxA
  haveI := hdvr
  have hfracL : ∀ z : fractionFieldIn C, ∃ p ∈ localizationAt A P, ∃ q ∈ localizationAt A P, q ≠ 0 ∧ z = p / q := by
    intro z
    obtain ⟨p, hp, q, hq, hq0, hz⟩ := hAch.2.1 z
    exact ⟨p, self_le_localizationAt A P hp, q, self_le_localizationAt A P hq, hq0, hz⟩
  obtain ⟨ν, hν⟩ := Curves.GlobalStep.exists_isNormalizedValuationOf_of_isDVR (localizationAt A P) hfracL
  have hAc := hb.chart hAch
  have hdiv : IsDivisorial k ν := ⟨Curves.GlobalStep.val_algebraMap_eq_zero_of_isNormalizedValuationOf hν, hν.2, A, hAch.1, hAc.2.2.1, hAch.2.1, P, hP, hPh,
    by rw [hν.1, Curves.GlobalStep.localizationSet_eq_localizationAt hP]⟩
  let e : A ≃+* C :=
    { toFun := fun z => ⟨((z : fractionFieldIn C) : E), z.2⟩
      invFun := fun w => ⟨⟨w, mem_fractionFieldIn_of_mem C w.2⟩, w.2⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  set Q : Ideal C := P.comap e.symm with hQ
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQh : Q.height = 1 := by rw [hQ, RingEquiv.height_comap]; exact hPh
  have hO : valuationRingIn (fractionFieldIn C) ν = (localizationAt C Q : Set E) := by
    ext z
    constructor
    · rintro ⟨hz, hv⟩
      have h1 : (⟨z, hz⟩ : fractionFieldIn C) ∈ localizationAt A P := by
        have : (⟨z, hz⟩ : fractionFieldIn C) ∈ {f : fractionFieldIn C | 0 ≤ ν f} := hv
        rw [hν.1] at this; exact this
      obtain ⟨p, q, hq, hpq⟩ := (mem_localizationAt_iff_div hP).1 h1
      rw [SetLike.mem_coe, mem_localizationAt_iff_div hQp]
      refine ⟨e p, e q, ?_, ?_⟩
      · intro h
        rw [hQ, Ideal.mem_comap, RingEquiv.symm_apply_apply] at h
        exact hq h
      · have := congrArg Subtype.val hpq
        show z = ((p : fractionFieldIn C) : E) / ((q : fractionFieldIn C) : E)
        simpa using this
    · intro hz
      rw [SetLike.mem_coe, mem_localizationAt_iff_div hQp] at hz
      obtain ⟨p, q, hq, rfl⟩ := hz
      have hzF : ((p : E) / q) ∈ fractionFieldIn C := div_mem (mem_fractionFieldIn_of_mem C p.2) (mem_fractionFieldIn_of_mem C q.2)
      refine ⟨hzF, ?_⟩
      have h1 : (⟨(p : E) / q, hzF⟩ : fractionFieldIn C) ∈ localizationAt A P := by
        rw [mem_localizationAt_iff_div hP]
        refine ⟨e.symm p, e.symm q, ?_, ?_⟩
        · intro h; exact hq (by rw [hQ, Ideal.mem_comap]; exact h)
        · apply Subtype.ext
          simp [e]
      have : (⟨(p : E) / q, hzF⟩ : fractionFieldIn C) ∈ {f : fractionFieldIn C | 0 ≤ ν f} := by rw [hν.1]; exact h1
      exact this
  refine ⟨Q, hQp, hQh, ν, hdiv, hO, fun h => hxP ?_⟩
  have h' : x ∈ valuationRingIn (fractionFieldIn C) ν := by rw [hO]; exact h
  obtain ⟨_, hv⟩ := h'
  have : xK ∈ {f : fractionFieldIn C | 0 ≤ ν f} := hv
  rw [hν.1] at this; exact this

theorem foliationLogDerivationExtensions_subset_valuationLogDerivations [CharZero k] (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    (hfg : C.FG) (P : Set E) (hPC : P ⊆ C) (hP0 : ∃ f ∈ P, f ≠ 0) (Q : Ideal C) (hQ : Q.IsPrime)
    (hPQ : ∀ f (hf : f ∈ C), f ∈ P → (⟨f, hf⟩ : C) ∈ Q) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ))
    (hdiv : IsDivisorial k μ) (hO : valuationRingIn (fractionFieldIn C) μ = (localizationAt C Q : Set E)) :
    foliationLogDerivationExtensions K F C P ⊆ valuationLogDerivations (fractionFieldIn C) μ := by
  classical
  intro θ hθ
  obtain ⟨-, hθC, hθP⟩ := (mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ
  have hθO := derivation_mem_localizationAt hQ θ hθC
  have hDP : θ ∈ derivationsPreserving (fractionFieldIn C) := fun x hx => der_mem_fractionFieldIn C θ hθC hx
  have memO := nonneg_iff_mem_localizationAt C Q μ hO
  set D := restrictDerivationFun (fractionFieldIn C) θ hDP with hDdef
  have hmulD : ∀ x y, D (x * y) = x * D y + y * D x := restrictDerivationFun_mul (fractionFieldIn C) θ hDP
  have hOD : ∀ x, 0 ≤ μ x → 0 ≤ μ (D x) := by
    intro x hx
    rw [memO] at hx ⊢
    exact hθO _ hx
  have hnat : ∀ n : ℕ, 0 < n → μ (n : fractionFieldIn C) = 0 := by
    intro n hn
    have := hdiv.1 (n : k) (by exact_mod_cast hn.ne')
    simpa using this
  obtain ⟨s, hs⟩ := hdiv.2.1 1

  obtain ⟨t, htP, htspan⟩ := exists_finset_generators_spanIn C hfg P hPC
  have htC : (t : Set E) ⊆ C := fun z hz => hPC (htP hz)
  let g : E → WithTop ℤ := fun z => if h : z ∈ fractionFieldIn C then μ ⟨z, h⟩ else ⊤
  have htne : (t.filter (fun z => z ≠ 0)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨f, hfP, hf0⟩ := hP0
    apply hf0
    have hf := htspan f hfP
    have hz : ∀ z ∈ (t : Set E), z = 0 := by
      intro z hz
      by_contra h
      have : z ∈ t.filter (fun z => z ≠ 0) := Finset.mem_filter.2 ⟨hz, h⟩
      rw [hne] at this
      exact absurd this (Finset.notMem_empty z)
    have h0 : spanIn C (t : Set E) = {0} := by
      unfold spanIn
      rw [Submodule.span_eq_bot.2 hz]
      simp
    rw [h0] at hf
    exact hf
  obtain ⟨a, hat, hamin⟩ := Finset.exists_min_image _ g htne
  obtain ⟨hatt, ha0⟩ := Finset.mem_filter.1 hat
  have haP : a ∈ P := htP hatt
  have haC : a ∈ C := hPC haP
  have haF : a ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C haC
  set aK : fractionFieldIn C := ⟨a, haF⟩ with haKdef
  have haK0 : aK ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hga : g a = μ aK := by simp [g, haF, haKdef]
  have hspan : ∀ z ∈ spanIn C (t : Set E), ∀ hz : z ∈ fractionFieldIn C, μ aK ≤ μ ⟨z, hz⟩ := by
    intro z hz
    change z ∈ Submodule.span C (t : Set E) at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro hzF
      by_cases hz0 : z = 0
      · have : (⟨z, hzF⟩ : fractionFieldIn C) = 0 := Subtype.ext hz0
        rw [this, AddValuation.map_zero]
        exact le_top
      · have h1 := hamin z (Finset.mem_filter.2 ⟨hz, hz0⟩)
        rw [hga] at h1
        have h2 : g z = μ ⟨z, hzF⟩ := by simp [g, hzF]
        rw [h2] at h1
        exact h1
    | zero =>
      intro hzF
      have : (⟨0, hzF⟩ : fractionFieldIn C) = 0 := rfl
      rw [this, AddValuation.map_zero]
      exact le_top
    | add x y hx hy ihx ihy =>
      intro hzF
      have hxF : x ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C (spanIn_sub C htC hx)
      have hyF : y ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C (spanIn_sub C htC hy)
      have e : (⟨x + y, hzF⟩ : fractionFieldIn C) = ⟨x, hxF⟩ + ⟨y, hyF⟩ := rfl
      rw [e]
      exact le_trans (le_min (ihx hxF) (ihy hyF)) (AddValuation.map_add μ _ _)
    | smul c z hz ih =>
      intro hzF
      have hz' : z ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C (spanIn_sub C htC hz)
      have hcF : (c : E) ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C c.2
      have e : (⟨c • z, hzF⟩ : fractionFieldIn C) = ⟨(c : E), hcF⟩ * ⟨z, hz'⟩ := rfl
      rw [e, AddValuation.map_mul]
      have hc0 : 0 ≤ μ ⟨(c : E), hcF⟩ := (memO _).2 (self_le_localizationAt C Q c.2)
      exact le_trans (ih hz') (le_add_of_nonneg_left hc0)
  have hapos : 0 < μ aK := pos_of_mem_prime C Q hQ μ hO ⟨a, haC⟩ (hPQ a haC haP)
  have hθa : θ a ∈ spanIn C (t : Set E) := by
    have h1 : θ a ∈ spanIn C P := hθP a haC (Submodule.subset_span haP)
    have hle : Submodule.span C P ≤ Submodule.span C (t : Set E) :=
      Submodule.span_le.2 (fun p hp => htspan p hp)
    exact hle h1
  have hθaF : θ a ∈ fractionFieldIn C := hDP a haF
  have hDa : 0 ≤ μ (D aK / aK) := by
    have h := hspan (θ a) hθa hθaF
    have e : D aK = ⟨θ a, hθaF⟩ := rfl
    rw [e]
    exact valuation_div_nonneg_of_le' μ haK0 h
  have hDs := dlog_uniformizer_nonneg μ D hmulD hOD hnat s hs aK haK0 hapos hDa
  have hm := map_maximalIdeal_of_dlog_uniformizer μ D hmulD hOD s hs hDs
  refine ⟨hDP, ?_, ?_⟩
  · rintro x ⟨hx, hv⟩
    refine ⟨hDP x hx, ?_⟩
    have := hOD ⟨x, hx⟩ hv
    simpa [hDdef, restrictDerivationFun] using this
  · rintro x ⟨hx, hv⟩
    refine ⟨hDP x hx, ?_⟩
    have := hm ⟨x, hx⟩ hv
    simpa [hDdef, restrictDerivationFun] using this

theorem foliationLogDerivationExtensions_subset_awayIn (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    (P : Set E) {f : E} (hfP : f ∈ P) (hfC : f ∈ C) (hf0 : f ≠ 0) (θ : Derivation k E E)
    (hθ : θ ∈ foliationLogDerivationExtensions K F C P) : θ ∈ foliationLogDerivationExtensions K F (awayIn C f) P := by
  obtain ⟨hFE, hθC, -⟩ := (mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ
  have hfi : f⁻¹ ∈ awayIn C f := Algebra.subset_adjoin (Or.inr rfl)
  have hCA : ∀ c ∈ C, c ∈ awayIn C f := fun c hc => Algebra.subset_adjoin (Or.inl hc)
  have hθA : ∀ c ∈ awayIn C f, θ c ∈ awayIn C f := by
    intro c hc
    unfold awayIn at hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hCA _ (hθC x hx)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have h1 : θ (f * f⁻¹) = 0 := by rw [mul_inv_cancel₀ hf0, Derivation.map_one_eq_zero]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
        have h2 : f * θ f⁻¹ = -(f⁻¹ * θ f) := by linear_combination h1
        have e : θ f⁻¹ = -(f⁻¹ * f⁻¹ * θ f) := by
          calc θ f⁻¹ = f⁻¹ * (f * θ f⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
            _ = -(f⁻¹ * f⁻¹ * θ f) := by rw [h2]; ring
        rw [e]
        exact neg_mem (mul_mem (mul_mem hfi hfi) (hCA _ (hθC f hfC)))
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  refine (mem_foliationLogDerivationExtensions_iff K F (awayIn C f) P θ).2 ⟨hFE, hθA, fun x hx _ => ?_⟩
  have hθx := hθA x hx
  have e : ((⟨θ x * f⁻¹, mul_mem hθx hfi⟩ : awayIn C f) • f : E) = θ x := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact inv_mul_cancel_right₀ hf0 (θ x)
  rw [← e]
  exact Submodule.smul_mem (Submodule.span (awayIn C f) P) _ (Submodule.subset_span hfP)

end Chart

end Foliation.AllRanks.Global.InvariantIdeals
